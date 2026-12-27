#!/usr/bin/env node
// Steam live-games scanner -> RSS feed.
//
// Runs the same rules as the "Live Qualifying Games" web page, but as a scheduled job:
//   * finds Steam playtests / demos / betas (and, unless --no-released, newly released multiplayer games),
//   * keeps only those with a release or new build in the last 30 days, a multiplayer feature,
//     more than 1,000 players right now, and (for released games) a free way to play,
//   * appends each NEW match to feed.xml. A game that was ever written to the feed is remembered in
//     state.json and is never written again.
//
// No browser, so no CORS proxy and no API key are needed. Requires Node.js 18+ and nothing else.
//
// Usage:
//   node steam-playtest-feed.mjs                  normal run
//   node steam-playtest-feed.mjs --no-released    playtests/demos/betas only
//   node steam-playtest-feed.mjs --out <folder>   where feed.xml, state.json, run.log live (default: next to this script)
//   node steam-playtest-feed.mjs --feed-url <url> public URL of feed.xml (adds a "self" link; optional)
//   node steam-playtest-feed.mjs --dry-run        scan and print matches, but change no files
//   node steam-playtest-feed.mjs --limit <n>      only check the first n candidates (for testing)
//   node steam-playtest-feed.mjs --backup         save a timestamped copy of state.json into backups/
//   node steam-playtest-feed.mjs --restore <file> restore state.json from a backup and rebuild feed.xml

import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

// ---------------------------------------------------------------- settings
const TERMS = ['playtest', 'beta', 'demo', 'trial', 'public test', 'test server'];
const THRESHOLD = 1000;
const RECENT_DAYS = 30;
const DAY_MS = 24 * 60 * 60 * 1000;
const PAGE_SIZE = 50;
const STORE_PAGES = 4;
const RELEASED_PAGES = 40;
const FEATURES = new Map([[1, 'Multi-player'], [36, 'Online PvP'], [20, 'MMO'], [38, 'Online Co-op']]);
const WORKERS = 6;
const WORKER_DELAY_MS = 100;
const MAX_CONSECUTIVE_FAILURES = 25;
const SKIP_TTL_MS = DAY_MS;            // "too old" / "no multiplayer" verdicts are not re-checked for 24 h
const FEED_MAX_ITEMS = 100;
const SMALL_LIMIT = 2 * 1024 * 1024;
const META_LIMIT = 4 * 1024 * 1024;
const LOCK_STALE_MS = 3 * 60 * 60 * 1000;
const USER_AGENT = 'steam-playtest-feed/1.0';

// ---------------------------------------------------------------- command line
const argv = process.argv.slice(2);
const hasFlag = name => argv.includes(name);
const optValue = name => { const i = argv.indexOf(name); return i >= 0 && i + 1 < argv.length ? argv[i + 1] : undefined; };
const SCRIPT_DIR = path.dirname(fileURLToPath(import.meta.url));
const OUT_DIR = path.resolve(optValue('--out') || SCRIPT_DIR);
const DRY_RUN = hasFlag('--dry-run');
const INCLUDE_RELEASED = !hasFlag('--no-released');
const LIMIT = optValue('--limit') ? Math.max(1, parseInt(optValue('--limit'), 10) || 0) : 0;
const FEED_URL = (() => {
  const v = optValue('--feed-url');
  if (!v) return '';
  try { const u = new URL(v); return u.protocol === 'https:' || u.protocol === 'http:' ? u.href : ''; } catch (_) { return ''; }
})();
const FEED_PATH = path.join(OUT_DIR, 'feed.xml');
const STATE_PATH = path.join(OUT_DIR, 'state.json');
const LOG_PATH = path.join(OUT_DIR, 'run.log');
const LOCK_PATH = path.join(OUT_DIR, 'run.lock');
const BACKUP_DIR = path.join(OUT_DIR, 'backups');

// ---------------------------------------------------------------- logging
// Only fixed text and aggregate numbers are logged: no response bodies.
function log(message) {
  const line = new Date().toISOString() + '  ' + message;
  console.log(line);
  if (!DRY_RUN) {
    try { fs.appendFileSync(LOG_PATH, line + '\n'); } catch (_) { /* log is best-effort */ }
  }
}
function trimLogFile() {
  try {
    if (fs.statSync(LOG_PATH).size > 512 * 1024) {
      const lines = fs.readFileSync(LOG_PATH, 'utf8').split('\n');
      fs.writeFileSync(LOG_PATH, lines.slice(-2000).join('\n'));
    }
  } catch (_) { /* no log yet */ }
}

// ---------------------------------------------------------------- small helpers
const errorKinds = Object.create(null);
const sleep = ms => new Promise(resolve => setTimeout(resolve, ms));
const isObject = v => v !== null && typeof v === 'object' && !Array.isArray(v);
const numberText = n => n.toLocaleString('en-US');

function parseAppId(value) {
  if (typeof value === 'number') return Number.isSafeInteger(value) && value > 0 && value <= 4294967295 ? value : null;
  if (typeof value !== 'string' || !/^\d{1,10}$/.test(value)) return null;
  const n = Number(value);
  return Number.isSafeInteger(n) && n > 0 && n <= 4294967295 ? n : null;
}
function cleanName(value) {
  if (typeof value !== 'string') return null;
  const name = value.trim();
  if (!name || name.length > 512 || /[\u0000-\u001f\u007f]/.test(name)) return null;
  return name;
}
const isClosedBeta = title => /\bclosed\s+beta\b/i.test(title);
const passesTitleRules = title => typeof title === 'string' && !isClosedBeta(title) &&
  /\b(playtest|beta|demo|trial|public\s+test|test\s+server)\b/i.test(title);
const titleAccepted = (title, anyTitle) => anyTitle ? typeof title === 'string' && !isClosedBeta(title) : passesTitleRules(title);
function makeGame(idValue, nameValue, anyTitle) {
  const id = parseAppId(idValue);
  const name = cleanName(nameValue);
  return id !== null && name && titleAccepted(name, anyTitle) ? { id, name } : null;
}
function parsePlayerResponse(data) {
  if (!isObject(data) || !isObject(data.response)) return null;
  const r = data.response;
  if (r.result !== undefined && r.result !== 1) return null;
  const c = r.player_count;
  return Number.isSafeInteger(c) && c >= 0 && c <= 1000000000 ? c : null;
}
const qualifies = count => Number.isSafeInteger(count) && count > THRESHOLD;
function unixSeconds(value) {
  const n = typeof value === 'number' ? value : (typeof value === 'string' && /^\d{9,11}$/.test(value) ? Number(value) : NaN);
  return Number.isSafeInteger(n) && n > 946684800 && n < 4102444800 ? n * 1000 : null;
}
// "Dec 18, 2026" or "18 Dec, 2026" -> end of that day (UTC) in ms; null for "Coming soon" etc.
function parseStoreDate(text) {
  if (typeof text !== 'string' || text.length > 40) return null;
  const months = ['jan', 'feb', 'mar', 'apr', 'may', 'jun', 'jul', 'aug', 'sep', 'oct', 'nov', 'dec'];
  let m = /^\s*(\d{1,2})\s+([A-Za-z]{3})[A-Za-z]*,?\s+(\d{4})\s*$/.exec(text);
  let day, mon, year;
  if (m) { day = Number(m[1]); mon = m[2]; year = Number(m[3]); }
  else {
    m = /^\s*([A-Za-z]{3})[A-Za-z]*\s+(\d{1,2}),?\s+(\d{4})\s*$/.exec(text);
    if (!m) return null;
    mon = m[1]; day = Number(m[2]); year = Number(m[3]);
  }
  const month = months.indexOf(mon.toLowerCase());
  if (month < 0 || day < 1 || day > 31 || year < 2000 || year > 2100) return null;
  const time = Date.UTC(year, month, day, 23, 59, 59);
  return new Date(time).getUTCDate() === day ? time : null;
}
// 'recent' = a dated event within the last RECENT_DAYS; 'old' = dates known, none recent; 'unknown' = no usable date.
function judgeRecency(events, now) {
  const oldest = now - RECENT_DAYS * DAY_MS;
  let newest = null, known = 0;
  for (const e of events) {
    if (!e || !Number.isFinite(e.ts) || e.ts > now + DAY_MS) continue;
    known++;
    if (e.ts >= oldest && (!newest || e.ts > newest.ts)) newest = e;
  }
  if (newest) return { status: 'recent', kind: newest.kind, ts: Math.min(newest.ts, now), dayOnly: newest.dayOnly === true };
  return { status: known ? 'old' : 'unknown' };
}
function categoryIds(value) {
  const ids = new Set();
  if (Array.isArray(value)) {
    for (const item of value) if (isObject(item) && Number.isSafeInteger(item.id)) ids.add(item.id);
    return ids;
  }
  if (!isObject(value)) return null;
  for (const key of Object.keys(value)) {
    const m = /^category_(\d{1,5})$/.exec(key);
    if (m && String(value[key]) === '1') ids.add(Number(m[1]));
  }
  return ids;
}
function matchedFeatures(ids) {
  if (!(ids instanceof Set)) return null;
  const found = [];
  for (const [id, label] of FEATURES) if (ids.has(id)) found.push(label);
  return found;
}
function featureVerdict(ids) {
  const found = matchedFeatures(ids);
  return found === null ? 'unknown' : found.length ? 'yes' : 'no';
}

// ---------------------------------------------------------------- HTTP (direct; a script has no CORS limits)
// Steam's store rate-limits quickly, so requests to it are spaced out. This job is not in a hurry.
const HOST_GAP_MS = { 'store.steampowered.com': 1500, 'api.steamcmd.net': 200 };
const nextSlot = new Map();
async function throttle(url) {
  const host = new URL(url).hostname;
  const gap = HOST_GAP_MS[host];
  if (!gap) return;
  const now = Date.now();
  const at = Math.max(now, nextSlot.get(host) || 0);
  nextSlot.set(host, at + gap);
  if (at > now) await sleep(at - now);
}
async function httpJson(url, { timeout = 15000, limit = SMALL_LIMIT, retries = 4, validate } = {}) {
  let lastError = new Error('request-failed');
  for (let attempt = 0; attempt <= retries; attempt++) {
    try {
      await throttle(url);
      const res = await fetch(url, {
        headers: { 'User-Agent': USER_AGENT, 'Accept': 'application/json' },
        signal: AbortSignal.timeout(timeout), redirect: 'follow'
      });
      if (res.status === 429 || res.status >= 500) {
        const retryAfter = Number(res.headers.get('retry-after'));
        const error = new Error('http-' + res.status);
        error.wait = Number.isFinite(retryAfter) && retryAfter > 0 ? Math.min(retryAfter, 60) * 1000 : Math.min(5000 * 2 ** attempt, 60000);
        throw error;
      }
      if (!res.ok) { const error = new Error('http-' + res.status); error.fatal = true; throw error; }
      const stated = Number(res.headers.get('content-length'));
      if (Number.isFinite(stated) && stated > limit) { const error = new Error('too-large'); error.fatal = true; throw error; }
      const chunks = [];
      let size = 0;
      for await (const chunk of res.body) {
        size += chunk.byteLength;
        if (size > limit) { const error = new Error('too-large'); error.fatal = true; throw error; }
        chunks.push(chunk);
      }
      const data = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(Buffer.concat(chunks)));
      if (validate && !validate(data)) { const error = new Error('unexpected-data'); error.fatal = true; throw error; }
      return data;
    } catch (error) {
      lastError = error;
      if (!error.fatal) { const kind = new URL(url).hostname.replace(/^(api|store)\./, '') + ' ' + (error.name === 'TimeoutError' ? 'timeout' : String(error.message || 'error').slice(0, 20)); errorKinds[kind] = (errorKinds[kind] || 0) + 1; }
      if (error.fatal || attempt === retries) break;
      await sleep(error.wait || 1000 * (attempt + 1));
    }
  }
  throw lastError;
}

// ---------------------------------------------------------------- Steam store search
function decodeEntities(text) {
  return text.replace(/&(#x[0-9a-f]+|#\d+|amp|lt|gt|quot|apos|nbsp);/gi, (match, entity) => {
    const e = entity.toLowerCase();
    if (e === 'amp') return '&';
    if (e === 'lt') return '<';
    if (e === 'gt') return '>';
    if (e === 'quot') return '"';
    if (e === 'apos') return "'";
    if (e === 'nbsp') return ' ';
    const code = e[1] === 'x' ? parseInt(e.slice(2), 16) : parseInt(e.slice(1), 10);
    return Number.isInteger(code) && code > 0 && code <= 0x10ffff ? String.fromCodePoint(code) : '';
  });
}
const htmlText = html => decodeEntities(html.replace(/<[^>]*>/g, '')).trim();

// The store search returns HTML inside JSON. We only pull out validated IDs and plain text; nothing is executed.
function parseStoreRows(html, anyTitle) {
  const cutoff = Date.now() - RECENT_DAYS * DAY_MS;
  let rows = 0, sawOld = false;
  const games = [];
  for (const match of html.matchAll(/<a\b([^>]*)>([\s\S]*?)<\/a>/gi)) {
    const attrs = match[1];
    if (!/class="[^"]*\bsearch_result_row\b/.test(attrs)) continue;
    rows++;
    let rawId = (/data-ds-appid="([^"]*)"/.exec(attrs) || [])[1] || '';
    if (!/^\d{1,10}$/.test(rawId)) {
      const href = (/href="([^"]*)"/.exec(attrs) || [])[1] || '';
      const m = /^https:\/\/store\.steampowered\.com\/app\/(\d{1,10})(?:[\/?#]|$)/i.exec(href);
      rawId = m ? m[1] : '';
    }
    const releasedHtml = (/<div[^>]*class="[^"]*\bsearch_released\b[^"]*"[^>]*>([\s\S]*?)<\/div>/.exec(match[2]) || [])[1];
    const releasedAt = releasedHtml !== undefined ? parseStoreDate(htmlText(releasedHtml)) : null;
    if (releasedAt !== null && releasedAt < cutoff) sawOld = true;
    const titleHtml = (/<span[^>]*class="[^"]*\btitle\b[^"]*"[^>]*>([\s\S]*?)<\/span>/.exec(match[2]) || [])[1];
    const game = makeGame(rawId, titleHtml !== undefined ? htmlText(titleHtml) : null, anyTitle);
    if (game) { game.releasedAt = releasedAt; games.push(game); }
  }
  return { games, rows, sawOld };
}
function storeUrl(term, start, newestFirst, category) {
  const params = new URLSearchParams({ query: '', start: String(start), count: String(PAGE_SIZE), infinite: '1', l: 'english', cc: 'US' });
  if (term) params.set('term', term);
  if (newestFirst) params.set('sort_by', 'Released_DESC');
  if (category) { params.set('category1', '998'); params.set('category3', String(category)); }
  return 'https://store.steampowered.com/search/results/?' + params.toString();
}
async function fallbackStore(term, anyTitle) {
  const params = new URLSearchParams({ term, l: 'english', cc: 'US' });
  const data = await httpJson('https://store.steampowered.com/api/storesearch/?' + params.toString(), {
    validate: v => isObject(v) && Array.isArray(v.items) && v.items.length <= 1000
  });
  const games = [];
  for (const item of data.items) {
    if (!isObject(item)) continue;
    const game = makeGame(item.id, item.name, anyTitle);
    if (game) games.push(game);
  }
  return games;
}
async function runStorePass(term, newestFirst, maxPages, anyTitle, category) {
  let reached = false, limited = false;
  const games = [];
  for (let page = 0; page < maxPages; page++) {
    try {
      const data = await httpJson(storeUrl(term, page * PAGE_SIZE, newestFirst, category), {
        validate: v => isObject(v) && typeof v.results_html === 'string' && v.results_html.length <= SMALL_LIMIT
      });
      const parsed = parseStoreRows(data.results_html, anyTitle);
      const total = Number(data.total_count);
      if (parsed.rows === 0 && Number.isFinite(total) && total > page * PAGE_SIZE) throw new Error('unrecognized-markup');
      reached = true;
      games.push(...parsed.games);
      if (newestFirst && parsed.sawOld) break;          // newest-first: later pages are older still
      if (parsed.rows === 0 || parsed.rows < PAGE_SIZE || (Number.isFinite(total) && total <= (page + 1) * PAGE_SIZE)) break;
      if (page === maxPages - 1) limited = true;
    } catch (_) {
      limited = true;
      if (page === 0 && !newestFirst) {
        try { games.push(...await fallbackStore(term, anyTitle)); reached = true; } catch (_) { /* give up */ }
      }
      break;
    }
  }
  return { games, reached, limited };
}
async function searchStoreTerm(term) {
  const recent = await runStorePass(term, true, STORE_PAGES, false);
  const usual = await runStorePass(term, false, 1, false);
  return { games: recent.games.concat(usual.games), reached: recent.reached || usual.reached, limited: recent.limited || usual.limited };
}
async function discoverStore() {
  const groups = [];
  groups.push(await searchStoreTerm(TERMS[0]));       // probe once so an unreachable store fails fast
  if (!groups[0].reached) { log('Steam store search unavailable.'); return { games: [], successes: 0 }; }
  for (const term of TERMS.slice(1)) groups.push(await searchStoreTerm(term));
  const games = [];
  const longest = Math.max(0, ...groups.map(g => g.games.length));
  for (let i = 0; i < longest; i++) for (const g of groups) if (i < g.games.length) games.push(g.games[i]);
  const successes = groups.filter(g => g.reached).length;
  log('Steam store search finished: ' + successes + ' of ' + groups.length + ' source searches reached.');
  return { games, successes };
}
async function discoverReleased() {
  const pass = await runStorePass('', true, RELEASED_PAGES, true, 1);
  log('Released-games search ' + (pass.reached ? 'reached; ' + pass.games.length + ' titles listed' + (pass.limited ? ' (list may be incomplete).' : '.') : 'unavailable.'));
  return pass;
}
async function loadChart() {
  try {
    const data = await httpJson('https://api.steampowered.com/ISteamChartsService/GetMostPlayedGames/v1/', {
      validate: v => isObject(v) && isObject(v.response) && Array.isArray(v.response.ranks) && v.response.ranks.length <= 10000
    });
    const ranks = new Map();
    for (const row of data.response.ranks) {
      if (!isObject(row)) continue;
      const id = parseAppId(row.appid);
      if (id !== null && !ranks.has(id)) ranks.set(id, ranks.size);
    }
    log('Weekly Steam chart reached; used only to order the checks.');
    return ranks;
  } catch (_) {
    log('Weekly Steam chart unavailable; using search order instead.');
    return new Map();
  }
}
function combineCandidates(storeGames, releasedGames, ranks) {
  const byId = new Map();
  const cutoff = Date.now() - RECENT_DAYS * DAY_MS;
  const skipped = new Set();
  for (const game of storeGames.concat(releasedGames)) {
    if (Number.isFinite(game.releasedAt) && game.releasedAt < cutoff) skipped.add(game.id);
    else if (!byId.has(game.id)) byId.set(game.id, game);
  }
  const candidates = Array.from(byId.values());
  candidates.dateSkipped = skipped.size;
  if (ranks.size) {
    const rank = g => ranks.has(g.id) ? ranks.get(g.id) : Number.MAX_SAFE_INTEGER;
    candidates.sort((a, b) => rank(a) - rank(b));
  }
  return candidates;
}

// ---------------------------------------------------------------- per-game checks
const infoCache = new Map();
let steamcmdFailRun = 0;
let steamcmdBroken = false;

async function getPlayerCount(id) {
  const data = await httpJson('https://api.steampowered.com/ISteamUserStats/GetNumberOfCurrentPlayers/v1/?appid=' + id + '&t=' + Date.now(), {
    timeout: 8000, validate: v => isObject(v) && isObject(v.response)
  });
  return parsePlayerResponse(data);
}
async function getSteamcmdInfo(id) {
  if (infoCache.has(id)) return infoCache.get(id);
  const data = await httpJson('https://api.steamcmd.net/v1/info/' + id, {
    timeout: 10000, limit: META_LIMIT, validate: v => isObject(v) && isObject(v.data)
  });
  const entry = data.data[String(id)];
  if (!isObject(entry)) throw Object.assign(new Error('no-data'), { fatal: true });
  const common = isObject(entry.common) ? entry.common : {};
  const branches = isObject(entry.depots) && isObject(entry.depots.branches) ? entry.depots.branches : {};
  const pub = isObject(branches.public) ? branches.public : {};
  const info = {
    name: cleanName(common.name),
    parent: parseAppId(common.parent),
    categories: categoryIds(common.category),
    events: [
      { kind: 'release', ts: unixSeconds(common.steam_release_date) },
      { kind: 'release', ts: unixSeconds(common.original_release_date) },
      { kind: 'build', ts: unixSeconds(pub.timeupdated) },
      { kind: 'build', ts: unixSeconds(pub.timebuildupdated) }
    ]
  };
  if (infoCache.size > 5000) infoCache.clear();
  infoCache.set(id, info);
  return info;
}
async function fetchStoreDetails(id) {
  const data = await httpJson('https://store.steampowered.com/api/appdetails?appids=' + id + '&l=english&filters=release_date,categories', {
    timeout: 10000, limit: META_LIMIT, validate: v => isObject(v) && isObject(v[String(id)])
  });
  const entry = data[String(id)];
  if (!entry.success || !isObject(entry.data)) throw new Error('no-data');
  const date = isObject(entry.data.release_date) ? parseStoreDate(entry.data.release_date.date) : null;
  return { events: [{ kind: 'release', ts: date, dayOnly: true }], categories: categoryIds(entry.data.categories) };
}
// Free pre-screen from the SteamCMD directory: 'old' / 'nofeature' skip the player count; 'pass' needs only the count.
async function judgeInfo(info) {
  const recency = judgeRecency(info.events, Date.now());
  if (recency.status === 'old') return { status: 'old' };
  let categories = info.categories;
  let feature = featureVerdict(categories);
  if (feature === 'no' && info.parent) {
    // Demos and playtests may carry the main game's features instead of their own.
    try {
      const parent = await getSteamcmdInfo(info.parent);
      categories = new Set([...categories, ...(parent.categories || [])]);
      feature = featureVerdict(categories);
    } catch (_) { feature = 'unknown'; }
  }
  if (feature === 'no') return { status: 'nofeature' };
  if (recency.status === 'recent' && feature === 'yes') {
    return { status: 'pass', verdict: { status: 'recent', kind: recency.kind, ts: recency.ts, dayOnly: recency.dayOnly, features: matchedFeatures(categories) } };
  }
  return { status: 'unknown', info };
}
async function gateCandidate(id) {
  if (steamcmdBroken) return { status: 'unknown' };
  let info;
  try {
    info = await getSteamcmdInfo(id);
    steamcmdFailRun = 0;
  } catch (error) {
    if (!(error && error.message === 'no-data') && ++steamcmdFailRun >= 5 && !steamcmdBroken) {
      steamcmdBroken = true;
      log('SteamCMD directory is not reachable; free pre-screening is off for this run.');
    }
    return { status: 'unknown' };
  }
  return judgeInfo(info);
}
// For a busy title the pre-screen could not settle: use the store page as a second opinion.
async function verifyFully(id, gate) {
  let info = gate && gate.info ? gate.info : null;
  if (!info) { try { info = await getSteamcmdInfo(id); } catch (_) { /* fall through */ } }
  const events = info ? info.events.slice() : [];
  let categories = info ? info.categories : null;
  let verdict = judgeRecency(events, Date.now());
  let feature = featureVerdict(categories);
  if (verdict.status !== 'old' && feature === 'no' && info && info.parent) {
    try {
      const parent = await getSteamcmdInfo(info.parent);
      categories = new Set([...categories, ...(parent.categories || [])]);
      feature = featureVerdict(categories);
    } catch (_) { feature = 'unknown'; }
  }
  if (verdict.status !== 'old' && feature !== 'no' && !(verdict.status === 'recent' && feature === 'yes')) {
    try {
      const store = await fetchStoreDetails(id);
      events.push(...store.events);
      if (store.categories) categories = new Set([...(categories || []), ...store.categories]);
    } catch (_) { /* keep what we have */ }
    verdict = judgeRecency(events, Date.now());
    feature = featureVerdict(categories);
  }
  if (verdict.status === 'old') return { status: 'old' };
  if (feature === 'no') return { status: 'nofeature' };
  if (verdict.status === 'recent' && feature === 'yes') return { status: 'recent', kind: verdict.kind, ts: verdict.ts, dayOnly: verdict.dayOnly, features: matchedFeatures(categories) };
  return { status: 'unknown' };
}
async function finalVerdict(id, gate) {
  if (gate.status === 'pass') return gate.verdict;
  if (gate.status === 'old' || gate.status === 'nofeature') return { status: gate.status };
  return verifyFully(id, gate);
}
// Released games (names that are not playtest/demo/beta) need a free way to play now: free-to-play, or a free demo/playtest already out.
const freeCache = new Map();
function isFreeTrialOf(item, game) {
  return item.id !== game.id && passesTitleRules(item.name) && item.name.toLowerCase().includes(game.name.toLowerCase()) &&
    Number.isFinite(item.releasedAt) && item.releasedAt - DAY_MS <= Date.now();
}
async function hasFreeVersion(game) {
  if (freeCache.has(game.id)) return freeCache.get(game.id);
  let free = false;
  try {
    const data = await httpJson('https://store.steampowered.com/api/appdetails?appids=' + game.id + '&l=english&filters=basic', {
      timeout: 10000, limit: META_LIMIT, validate: v => isObject(v) && isObject(v[String(game.id)])
    });
    const entry = data[String(game.id)];
    free = !!(entry.success && isObject(entry.data) && entry.data.is_free === true);
  } catch (_) { /* treated as not free this time */ }
  if (!free) {
    const search = await runStorePass(game.name, false, 1, true);
    free = search.games.some(item => isFreeTrialOf(item, game));
  }
  freeCache.set(game.id, free);
  return free;
}
async function freeRule(game, verdict) {
  if (passesTitleRules(game.name)) return verdict;
  return (await hasFreeVersion(game)) ? verdict : { status: 'nofree' };
}

// ---------------------------------------------------------------- state (what was already written to the feed)
function emptyState() { return { version: 1, items: [], skip: {} }; }
function validateState(data) {
  if (!isObject(data) || !Array.isArray(data.items)) return null;
  const items = [];
  const seen = new Set();
  for (const raw of data.items) {
    if (!isObject(raw)) return null;
    const id = parseAppId(raw.id);
    const name = cleanName(raw.name);
    const addedAt = Number(raw.addedAt);
    if (id === null || !name || !Number.isFinite(addedAt) || seen.has(id)) return null;
    seen.add(id);
    items.push({
      id, name, addedAt,
      players: Number.isSafeInteger(raw.players) ? raw.players : 0,
      features: Array.isArray(raw.features) ? raw.features.filter(f => typeof f === 'string' && f.length < 40).slice(0, 8) : [],
      activityKind: raw.activityKind === 'build' ? 'build' : 'release',
      activityTs: Number.isFinite(raw.activityTs) ? raw.activityTs : null,
      dayOnly: raw.dayOnly === true
    });
  }
  const skip = {};
  if (isObject(data.skip)) {
    for (const [k, v] of Object.entries(data.skip)) if (parseAppId(k) !== null && Number.isFinite(v)) skip[k] = v;
  }
  return { version: 1, items, skip };
}
function loadState() {
  if (!fs.existsSync(STATE_PATH)) return emptyState();
  let parsed;
  try { parsed = JSON.parse(fs.readFileSync(STATE_PATH, 'utf8')); } catch (_) { parsed = null; }
  const state = validateState(parsed);
  // Never carry on with a damaged state: that would re-publish every game. Restore from a backup instead.
  if (!state) throw new Error('state.json is damaged. Fix it or run with --restore <backup file>.');
  return state;
}
function writeFileAtomic(file, content) {
  const tmp = file + '.tmp';
  fs.writeFileSync(tmp, content);
  fs.renameSync(tmp, file);
}
function saveState(state) { writeFileAtomic(STATE_PATH, JSON.stringify(state)); }

// ---------------------------------------------------------------- RSS
function xmlEscape(value) {
  return String(value)
    .replace(/[^\x09\x0A\x0D\x20-\uD7FF\uE000-\uFFFD\u{10000}-\u{10FFFF}]/gu, '')
    .replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;').replace(/'/g, '&apos;');
}
function itemDescription(item) {
  const parts = [numberText(item.players) + ' players right now.'];
  if (item.features.length) parts.push('Multiplayer: ' + item.features.join(', ') + '.');
  if (Number.isFinite(item.activityTs)) {
    const day = new Date(item.activityTs).toISOString().slice(0, 10);
    parts.push((item.activityKind === 'build' ? 'New build on ' : 'Released on ') + day + '.');
  }
  return parts.join(' ');
}
function buildFeed(state) {
  const newest = state.items.slice().sort((a, b) => b.addedAt - a.addedAt).slice(0, FEED_MAX_ITEMS);
  const built = newest.length ? newest[0].addedAt : Date.now();
  const lines = [
    '<?xml version="1.0" encoding="UTF-8"?>',
    '<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom">',
    '<channel>',
    '<title>Steam games with 1,000+ players right now</title>',
    '<link>https://store.steampowered.com/</link>',
    '<description>Recent Steam playtests, demos, betas and new releases that are free to try, have multiplayer and more than 1,000 players. Each game appears once.</description>',
    '<language>en</language>',
    '<lastBuildDate>' + new Date(built).toUTCString() + '</lastBuildDate>',
    '<ttl>360</ttl>'
  ];
  if (FEED_URL) lines.push('<atom:link href="' + xmlEscape(FEED_URL) + '" rel="self" type="application/rss+xml"/>');
  // RSS dates have whole-second precision, and many readers treat items with the same date as duplicates.
  // So each item gets its own second, newest first (the feed is already sorted that way).
  let previous = Infinity;
  for (const item of newest) {
    const link = 'https://store.steampowered.com/app/' + item.id + '/';
    let when = Math.floor(item.addedAt / 1000) * 1000;
    if (when >= previous) when = previous - 1000;
    previous = when;
    lines.push('<item>',
      '<title>' + xmlEscape(item.name + ' \u2013 ' + numberText(item.players) + ' players') + '</title>',
      '<link>' + link + '</link>',
      '<guid isPermaLink="false">steam-app-' + item.id + '</guid>',
      '<pubDate>' + new Date(when).toUTCString() + '</pubDate>',
      '<description>' + xmlEscape(itemDescription(item)) + '</description>',
      '</item>');
  }
  lines.push('</channel>', '</rss>', '');
  return lines.join('\n');
}

// ---------------------------------------------------------------- backup / restore
function timestamp() { return new Date().toISOString().replace(/[:.]/g, '-'); }
function doBackup() {
  if (!fs.existsSync(STATE_PATH)) { log('Nothing to back up yet: state.json does not exist.'); return 1; }
  fs.mkdirSync(BACKUP_DIR, { recursive: true });
  const target = path.join(BACKUP_DIR, 'steam-feed-state-' + timestamp() + '.json');
  fs.copyFileSync(STATE_PATH, target);
  log('Backup written: ' + target);
  return 0;
}
function doRestore(file) {
  if (!file) { log('Usage: --restore <backup file>'); return 1; }
  let state = null;
  try {
    if (fs.statSync(file).size > 50 * 1024 * 1024) throw new Error('too-large');
    state = validateState(JSON.parse(fs.readFileSync(file, 'utf8')));
  } catch (_) { state = null; }
  if (!state) { log('Restore failed: that is not a valid backup file. Nothing was changed.'); return 1; }
  if (fs.existsSync(STATE_PATH)) doBackup();
  saveState(state);
  writeFileAtomic(FEED_PATH, buildFeed(state));
  log('Restored ' + state.items.length + ' remembered games and rebuilt feed.xml.');
  return 0;
}

// ---------------------------------------------------------------- lock (no two runs at once)
function acquireLock() {
  for (let tries = 0; tries < 2; tries++) {
    try {
      const fd = fs.openSync(LOCK_PATH, 'wx');
      fs.writeSync(fd, String(process.pid));
      fs.closeSync(fd);
      process.on('exit', () => { try { fs.unlinkSync(LOCK_PATH); } catch (_) { /* already gone */ } });
      return true;
    } catch (_) {
      try {
        if (Date.now() - fs.statSync(LOCK_PATH).mtimeMs > LOCK_STALE_MS) fs.unlinkSync(LOCK_PATH);
        else return false;
      } catch (_) { /* retry */ }
    }
  }
  return false;
}

// ---------------------------------------------------------------- main run
async function pool(items, size, fn) {
  let next = 0;
  await Promise.all(Array.from({ length: Math.min(size, items.length) }, async () => {
    while (next < items.length) await fn(items[next++]);
  }));
}

async function scan() {
  const state = loadState();
  const now = Date.now();
  for (const [k, v] of Object.entries(state.skip)) if (v <= now) delete state.skip[k];
  const savedIds = new Set(state.items.map(item => item.id));
  log('Run started' + (DRY_RUN ? ' (dry run)' : '') + (INCLUDE_RELEASED ? ', released games included' : ', playtests/demos/betas only') +
    '. ' + savedIds.size + ' games already in the feed.');

  const [store, ranks, released] = await Promise.all([
    discoverStore(), loadChart(),
    INCLUDE_RELEASED ? discoverReleased() : Promise.resolve({ games: [], reached: false, limited: false })
  ]);
  if (store.successes === 0 && !released.reached) {
    log('Discovery failed: no source was reachable. Nothing was changed.');
    return 1;
  }

  let candidates = combineCandidates(store.games, released.games, ranks);
  const total = candidates.length;
  const dateSkipped = candidates.dateSkipped;
  candidates = candidates.filter(game => !savedIds.has(game.id) && !(state.skip[game.id] > now));
  const alreadySaved = total - candidates.length;
  if (LIMIT) candidates = candidates.slice(0, LIMIT);
  log('Discovery finished: ' + total + ' candidates (' + dateSkipped + ' more skipped as older than ' + RECENT_DAYS + ' days); ' +
    alreadySaved + ' skipped as already saved or recently ruled out; checking ' + candidates.length + '.');

  const stats = { screened: 0, tooOld: 0, noFeature: 0, noFree: 0, unverified: 0, noCount: 0, errors: 0, checked: 0 };
  const found = [];
  let failuresInARow = 0;
  let halted = false;
  let lastProgress = Date.now();

  await pool(candidates, WORKERS, async game => {
    if (halted) return;
    try {
      const gate = await gateCandidate(game.id);
      if (gate.status === 'old' || gate.status === 'nofeature') {
        stats.screened++;
        if (gate.status === 'old') stats.tooOld++; else stats.noFeature++;
        state.skip[game.id] = Date.now() + SKIP_TTL_MS;
      } else {
        const count = await getPlayerCount(game.id);
        if (count === null) stats.noCount++;
        else if (qualifies(count)) {
          let verdict = await finalVerdict(game.id, gate);
          if (verdict.status === 'recent') verdict = await freeRule(game, verdict);
          if (verdict.status === 'recent') {
            found.push({
              id: game.id, name: game.name, players: count, features: verdict.features || [],
              activityKind: verdict.kind, activityTs: verdict.ts, dayOnly: verdict.dayOnly === true
            });
          }
          else if (verdict.status === 'old') stats.tooOld++;
          else if (verdict.status === 'nofeature') stats.noFeature++;
          else if (verdict.status === 'nofree') stats.noFree++;
          else stats.unverified++;
        }
      }
      failuresInARow = 0;
    } catch (error) {
      stats.errors++;
      const kind = 'check ' + String(error && error.message || 'error').slice(0, 20);
      errorKinds[kind] = (errorKinds[kind] || 0) + 1;
      if (++failuresInARow >= MAX_CONSECUTIVE_FAILURES) halted = true;
    }
    stats.checked++;
    if (Date.now() - lastProgress > 30000) {
      lastProgress = Date.now();
      log('Progress: ' + numberText(stats.checked) + ' of ' + numberText(candidates.length) + ' checked; ' + found.length + ' new matches so far.');
    }
    await sleep(WORKER_DELAY_MS);
  });

  log('Checks: ' + stats.checked + ' done, ' + stats.screened + ' screened out early, ' + stats.tooOld + ' too old, ' + stats.noFeature +
    ' without multiplayer, ' + stats.noFree + ' without free version, ' + stats.unverified + ' unverified, ' + stats.noCount +
    ' without player count, ' + stats.errors + ' connection failures.');
  if (Object.keys(errorKinds).length) log('Request problems seen (including ones that succeeded on retry): ' + JSON.stringify(errorKinds) + '.');
  if (halted) log('Checks stopped early after repeated connection failures; the next run will pick up the rest.');

  found.sort((a, b) => b.players - a.players || a.name.localeCompare(b.name));
  for (const item of found) {
    log('NEW: ' + item.name + ' (' + numberText(item.players) + ' players)');
  }
  if (DRY_RUN) { log('Dry run: ' + found.length + ' new matches; no files were changed.'); return 0; }

  // Each game gets its own addedAt (1 ms apart) so the feed order is stable and the biggest game is listed first.
  const base = Date.now();
  found.forEach((item, i) => { item.addedAt = base - i; state.items.push(item); });
  saveState(state);
  writeFileAtomic(FEED_PATH, buildFeed(state));   // always rebuilt, so older items also get their own dates
  log('Run finished: ' + found.length + ' new games written to the feed; ' + state.items.length + ' remembered in total.');
  return halted ? 1 : 0;
}

async function main() {
  if (!DRY_RUN) fs.mkdirSync(OUT_DIR, { recursive: true });
  if (hasFlag('--backup')) return doBackup();
  if (hasFlag('--restore')) return doRestore(optValue('--restore'));
  if (!DRY_RUN) {
    trimLogFile();
    if (!acquireLock()) { log('Another run is still in progress; skipping this one.'); return 0; }
  }
  return scan();
}

main().then(code => { process.exitCode = code; }, error => {
  log('Run failed: ' + (error && error.message ? error.message : 'unexpected error'));
  process.exitCode = 1;
});
