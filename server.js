'use strict';
/* FLIP THE RULE — leaderboard write service.
   The browser never holds a store key: it reads the public board entry and
   posts scores here. This service owns the key and only writes a score that
   is possible for the real elapsed play time of its signed session. */
const http = require('http');
const crypto = require('crypto');

const PORT = process.env.PORT || 10000;
const MANTLE_KEY = process.env.MANTLE_KEY || '';
const MANTLE_NS = process.env.MANTLE_NS || '';
const ENTRY = process.env.MANTLE_ENTRY || 'board';
const STORE_URL = 'https://mantledb.sh/v2/' + MANTLE_NS + '/' + ENTRY;

const VERSION = 10;
const LB_CEIL = 5000000;
const LB_TOP = 10;
const MAX_ROWS = 200;
/* One correct answer is worth 100 + round(timer_ms / 1000) * 25 points and the
   longest timer is 10s, so an answer is worth at most 350 points. The page then
   waits 380ms before the next challenge, so no run can score faster than one
   answer per 0.38s. The previous flat 250 points/second sat below that ceiling
   and rejected real runs: 105,475 points is 302 answers, which a fast player
   finishes well inside the 420s of session time 250/s demanded. */
const MAX_PTS_PER_ANSWER = 350;
const MIN_ANSWER_MS = 380;
const RATE = Math.ceil((MAX_PTS_PER_ANSWER * 1000) / MIN_ANSWER_MS); // 922 points per second
const GRACE = 500; // points allowed before any time passed
const SESSION_TTL = 6 * 3600 * 1000; // a session token lives 6 hours
const BODY_MAX = 4096;
const IP_LIMIT = 40; // submissions per IP per hour
const PID_RE = /^[A-Za-z0-9_-]{10,64}$/; // a browser's own player id

/* Public chat: one small entry next to the board, written only through this
   service. The oldest messages fall off the end; nothing here is trusted, so
   text is escaped on render and HTML is refused outright. */
const CHAT_ENTRY = process.env.MANTLE_ENTRY_CHAT || 'chat';
const CHAT_URL = 'https://mantledb.sh/v2/' + MANTLE_NS + '/' + CHAT_ENTRY;
const CHAT_MAX = 120;        // stored messages; the oldest are dropped
const CHAT_LEN = 200;        // characters in one message
const CHAT_ADMIN = process.env.CHAT_ADMIN_KEY || '';
const CHAT_IP_MINUTE = 5;    // messages per IP per minute
const CHAT_IP_HOUR = 60;     // messages per IP per hour

const HMAC_KEY = crypto.createHash('sha256').update('ftr-session-v1|' + MANTLE_KEY).digest();

function b64u(buf) {
  return Buffer.from(buf).toString('base64').replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}
function unb64u(s) {
  return Buffer.from(String(s).replace(/-/g, '+').replace(/_/g, '/'), 'base64');
}
function sign(payload) {
  return b64u(crypto.createHmac('sha256', HMAC_KEY).update(payload).digest());
}
function makeToken() {
  const body = b64u(JSON.stringify({ t: Date.now(), n: crypto.randomBytes(9).toString('hex') }));
  return body + '.' + sign(body);
}
function verifyToken(tok) {
  if (typeof tok !== 'string' || tok.length < 8 || tok.length > 200) return null;
  const i = tok.indexOf('.');
  if (i < 1) return null;
  const body = tok.slice(0, i);
  const sig = tok.slice(i + 1);
  const good = sign(body);
  if (sig.length !== good.length) return null;
  if (!crypto.timingSafeEqual(Buffer.from(sig, 'utf8'), Buffer.from(good, 'utf8'))) return null;
  let o;
  try { o = JSON.parse(unb64u(body).toString('utf8')); } catch (e) { return null; }
  if (!o || typeof o.t !== 'number' || typeof o.n !== 'string') return null;
  return o;
}

/* same rules as the page's lbName/lbRow/lbMerge, so stored rows look identical */
function cleanName(v) {
  let s = String(v == null ? '' : v)
    .replace(/[\u0000-\u001f\u007f\u200b-\u200f\u202a-\u202e\u2066-\u2069<>]/g, '')
    .replace(/\s+/g, ' ')
    .trim()
    .slice(0, 14);
  if (s !== 'لاعب') s = s.replace(/\s*لاعب$/, '').trim();
  return s || 'لاعب';
}
function keyOf(n) { return cleanName(n).toLowerCase(); }
/* A board may carry an alias table: typed-name key -> the key it belongs to, so
   one player who types their name two ways keeps a single row. */
function canonName(n, alias) {
  const k = keyOf(n);
  return (alias && Object.prototype.hasOwnProperty.call(alias, k)) ? alias[k] : k;
}
function rowOf(o) {
  if (!o || typeof o !== 'object') return null;
  const s = typeof o.s === 'number' ? Math.round(o.s) : NaN;
  if (!isFinite(s) || s < 1 || s > LB_CEIL || Math.round(s) !== s) return null;
  return {
    n: cleanName(o.n),
    s: s,
    t: typeof o.t === 'number' && o.t > 0 ? o.t : 0,
    r: typeof o.r === 'string' ? o.r.slice(0, 40) : '',
    p: typeof o.p === 'string' && PID_RE.test(o.p) ? o.p : ''
  };
}
function packRow(a) {
  const o = { n: a.n, s: a.s, t: a.t, r: a.r };
  if (a.p) o.p = a.p;
  return o;
}
/* One row per player. A row belongs to a browser's player id when it has one;
   rows written before ids existed (or from a browser that stores nothing) are
   joined to that id when exactly one id has used their name. The stored score
   is always the best the player ever reached, never the last run. */
function mergeRows(list, alias) {
  const byId = Object.create(null);
  const rows = [];
  list.forEach(function (raw) {
    const a = rowOf(raw);
    if (!a) return;
    const id = a.r ? 'r:' + a.r : '';
    if (id && byId[id]) {
      const cur = byId[id];
      if ((a.t || 0) >= (cur.t || 0)) { cur.n = a.n; cur.s = a.s; cur.t = a.t; cur.r = a.r; cur.p = a.p || cur.p; }
      return;
    }
    if (id) byId[id] = a;
    rows.push(a);
  });

  /* A row is either a player id's row or a name-keyed row from before ids
     existed. The two never merge: a name alone cannot prove that a stored
     score belongs to whoever just typed it, and a wrong guess hands someone a
     score they never earned. */
  const groups = Object.create(null);
  const out = [];
  rows.forEach(function (a) {
    const k = a.p ? 'p:' + a.p : 'n:' + canonName(a.n, alias);
    const g = groups[k];
    if (!g) {
      groups[k] = { n: a.n, s: a.s, t: a.t || 0, r: a.r, p: a.p || '', nt: a.t || 0 };
      out.push(groups[k]);
      return;
    }
    /* The score is always the best the player ever reached. */
    if (a.s > g.s) { g.s = a.s; g.r = a.r; g.t = a.t || 0; }
    /* The name is always the one the player uses now: the newest name wins,
       even on a run that scored less, so a rename reaches the board on the same
       row and without losing a point. A blank name (the default 'لاعب') never
       erases a real one, so nobody can hide again after naming themselves. */
    if ((a.t || 0) >= (g.nt || 0) && (keyOf(a.n) !== 'لاعب' || keyOf(g.n) === 'لاعب')) {
      g.n = a.n;
      g.nt = a.t || 0;
    }
    if (!g.p && a.p) g.p = a.p;
  });
  return out.sort(function (x, y) { return y.s - x.s || (x.t || 0) - (y.t || 0); });
}

function displayBoardRows(list) {
  const byRowId = Object.create(null);
  const deduped = [];
  list.forEach(function (raw) {
    const a = rowOf(raw);
    if (!a) return;
    const key = a.r ? 'r:' + a.r : '';
    const existing = key ? byRowId[key] : null;
    if (existing) {
      if (a.p && existing.pids.indexOf(a.p) < 0) existing.pids.push(a.p);
      if ((a.t || 0) >= (existing.t || 0)) {
        existing.n = a.n;
        existing.s = a.s;
        existing.t = a.t;
        existing.r = a.r;
      }
      return;
    }
    a.pids = a.p ? [a.p] : [];
    if (key) byRowId[key] = a;
    deduped.push(a);
  });

  const byName = Object.create(null);
  const visible = [];
  deduped.forEach(function (a) {
    const key = keyOf(a.n);
    const existing = byName[key];
    if (!existing) {
      byName[key] = a;
      visible.push(a);
      return;
    }
    a.pids.forEach(function (pid) {
      if (existing.pids.indexOf(pid) < 0) existing.pids.push(pid);
    });
    if (a.s > existing.s || (a.s === existing.s && (a.t || 0) > (existing.t || 0))) {
      existing.n = a.n;
      existing.s = a.s;
      existing.t = a.t;
      existing.r = a.r;
    }
  });
  return visible.sort(function (a, b) { return b.s - a.s || (a.t || 0) - (b.t || 0); });
}

let chain = Promise.resolve();
function serial(fn) {
  const p = chain.then(fn, fn);
  chain = p.then(function () {}, function () {});
  return p;
}

function aliasOf(j) {
  const out = Object.create(null);
  if (j && j.al && typeof j.al === 'object' && !Array.isArray(j.al)) {
    Object.keys(j.al).forEach(function (k) {
      const v = j.al[k];
      if (typeof k === 'string' && k && typeof v === 'string' && v && v !== k) {
        out[k.slice(0, 14)] = v.slice(0, 14);
      }
    });
  }
  return out;
}

async function readBoard() {
  const r = await fetch(STORE_URL, {
    headers: { 'X-Mantle-Key': MANTLE_KEY },
    cache: 'no-store'
  });
  if (r.status === 404) return { v: 1, at: 0, al: Object.create(null), fx: 0, rows: [] };
  if (!r.ok) throw new Error('store read ' + r.status);
  const j = await r.json();
  return {
    v: 1,
    at: (j && typeof j.at === 'number' && j.at) || 0,
    al: aliasOf(j),
    fx: (j && typeof j.fx === 'number' && j.fx) || 0,
    rows: (j && Array.isArray(j.rows)) ? j.rows : []
  };
}
async function writeBoard(obj) {
  const r = await fetch(STORE_URL, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json', 'X-Mantle-Key': MANTLE_KEY },
    body: JSON.stringify(obj)
  });
  if (!r.ok) throw new Error('store write ' + r.status);
}

/* One-time data fixes. They run from these constants at boot, never from a
   request: no client can ask for a score or a deletion, and the board carries a
   version marker so each one runs at most once. */
const REPAIR_ALIAS = { 'moaz elsayed': 'moaaz elsayed' };
const REPAIR = { key: 'moaaz elsayed', name: 'Moaaz Elsayed', score: 105475 };
/* Rows left by one device typing a name one letter at a time: each keystroke
   resubmitted the same run, so every partial name became its own row. */
const JUNK_IDS = [
  'r99b41a083ae379bb', 'r10a7ffcb23a9a94d', 'r0f037e2fdf53b15e',
  'rdf3df57224d20dd6', 'rba6a8eff4c873802', 'r4cac0205f4940cd9',
  'r4cf383b4097eecfd', 'r26e91fe27e5879d1', 'r6cb4c0b0eb7b47f4',
  'rf2cdef1d8d14f1ba', 'r93b197fd53ead599'
];

const MIGRATIONS = [
  {
    v: 1,
    name: 'merge the two Moaz Elsayed rows into one best-ever row',
    run: function (cur) {
      const alias = Object.assign(Object.create(null), cur.al, REPAIR_ALIAS);
      const rows = cur.rows.map(rowOf).filter(Boolean);
      if (!rows.length) return { al: alias, rows: [], info: { skipped: 'empty board' } };
      const mine = rows.filter(function (a) { return canonName(a.n, alias) === REPAIR.key; });
      const rest = rows.filter(function (a) { return canonName(a.n, alias) !== REPAIR.key; });
      const latest = mine.slice().sort(function (x, y) { return (y.t || 0) - (x.t || 0); })[0];
      const best = mine.reduce(function (m, a) { return a.s > m ? a.s : m; }, REPAIR.score);
      const keep = {
        n: REPAIR.name,
        s: best,
        t: Date.now(),
        r: 'repair-moaz-' + best,
        p: (latest && latest.p) || ''
      };
      return {
        al: alias,
        rows: mergeRows(rest.concat([keep]), alias),
        info: { merged: mine.length, score: best }
      };
    }
  },
  {
    v: 2,
    name: 'drop rows one device made by typing a name letter by letter',
    run: function (cur) {
      const rows = cur.rows.map(rowOf).filter(Boolean);
      const drop = [];
      const keep = [];
      rows.forEach(function (a) {
        if (JUNK_IDS.indexOf(a.r) >= 0) drop.push(a.n + ' ' + a.s + ' ' + a.r);
        else keep.push(a);
      });
      return { al: cur.al, rows: keep, info: { dropped: drop } };
    }
  },
  {
    v: 3,
    name: 'take back the old row a new player inherited',
    run: function (cur) {
      /* These rows existed before browsers sent a player id, so an id on one of
         them was attached by the old name-matching rule, not earned. The value
         is the name the row was scored under. */
      const INHERITED = { 'r3fe57f71677f1d20': 'لاعب' };
      const rows = cur.rows.map(rowOf).filter(Boolean);
      const fixed = [];
      rows.forEach(function (a) {
        if (!a.p || !Object.prototype.hasOwnProperty.call(INHERITED, a.r)) return;
        fixed.push(a.n + ' ' + a.s + ' (' + a.r + ') -> ' + INHERITED[a.r]);
        a.p = '';
        a.n = INHERITED[a.r];
      });
      return { al: cur.al, rows: rows, info: { unstuck: fixed } };
    }
  }
];

async function migrate() {
  let cur = await readBoard();
  const done = [];
  for (let i = 0; i < MIGRATIONS.length; i += 1) {
    const m = MIGRATIONS[i];
    if (cur.fx >= m.v) continue;
    const out = await m.run(cur);
    const rows = out.rows.slice(0, MAX_ROWS).map(packRow);
    await writeBoard({ v: 1, at: Date.now(), al: out.al, fx: m.v, rows: rows });
    console.log('migration v' + m.v + ' (' + m.name + '): ' + JSON.stringify(out.info) + ' -> ' + rows.length + ' rows');
    done.push(m.v);
    cur = await readBoard();
  }
  return { applied: done, fx: cur.fx };
}

function cleanChat(v) {
  return String(v == null ? '' : v)
    .replace(/[\u0000-\u001f\u007f\u200b-\u200f\u202a-\u202e\u2066-\u2069]/g, ' ')
    .replace(/\s+/g, ' ')
    .trim();
}

function chatRow(o) {
  if (!o || typeof o !== 'object') return null;
  const i = typeof o.i === 'number' ? Math.round(o.i) : NaN;
  if (!isFinite(i) || i < 1) return null;
  const m = cleanChat(o.m);
  if (!m) return null;
  const row = {
    i: i,
    n: cleanName(o.n),
    m: m.slice(0, CHAT_LEN),
    t: typeof o.t === 'number' && o.t > 0 ? o.t : 0
  };
  if (o.sys === true) row.sys = true;
  return row;
}

async function readChat() {
  const r = await fetch(CHAT_URL, {
    headers: { 'X-Mantle-Key': MANTLE_KEY },
    cache: 'no-store'
  });
  if (r.status === 404) return { v: 1, at: 0, next: 1, msgs: [] };
  if (!r.ok) throw new Error('chat read ' + r.status);
  const j = await r.json();
  const raw = (j && Array.isArray(j.msgs)) ? j.msgs : [];
  const msgs = raw.map(chatRow).filter(Boolean);
  const last = msgs.length ? msgs[msgs.length - 1].i : 0;
  const next = (j && typeof j.next === 'number' && j.next > last) ? j.next : last + 1;
  return {
    v: 1,
    at: (j && typeof j.at === 'number' && j.at) || 0,
    next: next,
    msgs: msgs.slice(-CHAT_MAX)
  };
}
async function writeChat(c) {
  const r = await fetch(CHAT_URL, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json', 'X-Mantle-Key': MANTLE_KEY },
    body: JSON.stringify(c)
  });
  if (!r.ok) throw new Error('chat write ' + r.status);
}

async function appendChat(name, text, sys) {
  const c = await readChat();
  const row = { i: c.next, n: name, m: text, t: Date.now() };
  if (sys) row.sys = true;
  const msgs = c.msgs.concat([row]).slice(-CHAT_MAX);
  await writeChat({ v: 1, at: Date.now(), next: row.i + 1, msgs: msgs });
  return row;
}

function num(v) { return String(v).replace(/\B(?=(\d{3})+(?!\d))/g, ','); }

/* One short line in the chat when a run actually changes the top of the board:
   a new best that moves the player up, and only inside the top ten. */
async function announce(name, score, rank, prevRank, passed, hadRow) {
  if (!rank || rank > 10) return null;
  if (hadRow && !(prevRank > rank)) return null;
  let text;
  if (rank === 1) text = '👑 ' + name + ' كسر الرقم وبقى رقم ١ — ' + num(score) + ' نقطة';
  else if (!hadRow) text = '🔥 ' + name + ' دخل البورد على رقم ' + rank + ' — ' + num(score) + ' نقطة';
  else if (passed) text = '⚡ ' + name + ' عدّى ' + passed + ' وبقى رقم ' + rank + ' — ' + num(score) + ' نقطة';
  else return null;
  return appendChat('النظام', text, true);
}

const chatHits = new Map();
function chatAllowed(ip) {
  const now = Date.now();
  const arr = (chatHits.get(ip) || []).filter(function (t) { return now - t < 3600 * 1000; });
  const minute = arr.filter(function (t) { return now - t < 60 * 1000; }).length;
  if (minute >= CHAT_IP_MINUTE || arr.length >= CHAT_IP_HOUR) {
    chatHits.set(ip, arr);
    return false;
  }
  arr.push(now);
  chatHits.set(ip, arr);
  if (chatHits.size > 5000) chatHits.clear();
  return true;
}

/* A rename is cheap but must not become a hammer: one call per name change
   from a real page, a few while someone types. */
const nameHits = new Map();
function nameAllowed(ip) {
  const now = Date.now();
  const arr = (nameHits.get(ip) || []).filter(function (t) { return now - t < 3600 * 1000; });
  if (arr.length >= 60) { nameHits.set(ip, arr); return false; }
  arr.push(now);
  nameHits.set(ip, arr);
  if (nameHits.size > 5000) nameHits.clear();
  return true;
}

const hits = new Map();
function ipAllowed(ip) {
  const now = Date.now();
  const arr = (hits.get(ip) || []).filter(function (t) { return now - t < 3600 * 1000; });
  if (arr.length >= IP_LIMIT) { hits.set(ip, arr); return false; }
  arr.push(now);
  hits.set(ip, arr);
  if (hits.size > 5000) hits.clear();
  return true;
}

function send(res, code, obj) {
  const body = JSON.stringify(obj);
  res.writeHead(code, {
    'Content-Type': 'application/json; charset=utf-8',
    'Access-Control-Allow-Origin': '*',
    'Access-Control-Allow-Methods': 'GET,POST,OPTIONS',
    'Access-Control-Allow-Headers': 'Content-Type',
    'Access-Control-Max-Age': '86400',
    'Cache-Control': 'no-store'
  });
  res.end(body);
}

function readBody(req) {
  return new Promise(function (resolve, reject) {
    let size = 0;
    const chunks = [];
    req.on('data', function (c) {
      size += c.length;
      if (size > BODY_MAX) { reject(new Error('too large')); req.destroy(); return; }
      chunks.push(c);
    });
    req.on('end', function () { resolve(Buffer.concat(chunks).toString('utf8')); });
    req.on('error', reject);
  });
}

const server = http.createServer(async function (req, res) {
  let path;
  try { path = new URL(req.url, 'http://x').pathname; } catch (e) { path = '/'; }

  if (req.method === 'OPTIONS') {
    res.writeHead(204, {
      'Access-Control-Allow-Origin': '*',
      'Access-Control-Allow-Methods': 'GET,POST,OPTIONS',
      'Access-Control-Allow-Headers': 'Content-Type',
      'Access-Control-Max-Age': '86400'
    });
    return res.end();
  }

  if (req.method === 'GET' && (path === '/api/health' || path === '/')) {
    return send(res, 200, { ok: true, t: Date.now(), ready: Boolean(MANTLE_KEY && MANTLE_NS), v: VERSION, chat: Boolean(CHAT_ADMIN) });
  }

  if (req.method === 'POST' && path === '/api/session') {
    return send(res, 200, { sid: makeToken(), t0: Date.now() });
  }

  if (req.method === 'POST' && path === '/api/submit') {
    if (!MANTLE_KEY || !MANTLE_NS) return send(res, 503, { ok: false, error: 'not configured' });
    const ip = String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
    let raw;
    try { raw = await readBody(req); } catch (e) { return send(res, 413, { ok: false, error: 'too large' }); }
    let body;
    try { body = JSON.parse(raw); } catch (e) { return send(res, 400, { ok: false, error: 'bad json' }); }
    if (!body || typeof body !== 'object') return send(res, 400, { ok: false, error: 'bad body' });

    const sess = verifyToken(body.sid);
    if (!sess) return send(res, 401, { ok: false, error: 'no session' });
    const now = Date.now();
    const age = now - sess.t;
    if (age < 0 || age > SESSION_TTL) return send(res, 401, { ok: false, error: 'session expired' });

    const score = typeof body.s === 'number' ? Math.round(body.s) : NaN;
    if (!isFinite(score) || score < 1 || score > LB_CEIL) return send(res, 400, { ok: false, error: 'bad score' });
    const cap = GRACE + Math.floor((age / 1000) * RATE);
    if (score > cap) {
      return send(res, 403, { ok: false, error: 'impossible', cap: cap, played_ms: age });
    }
    if (!ipAllowed(ip)) return send(res, 429, { ok: false, error: 'too many' });

    const pid = typeof body.p === 'string' && PID_RE.test(body.p) ? body.p : '';
    const row = {
      n: cleanName(body.n),
      s: score,
      t: now,
      r: 'r' + crypto.randomBytes(8).toString('hex'),
      p: pid
    };

    try {
      const result = await serial(async function () {
        const cur = await readBoard();
        const before = mergeRows(cur.rows, cur.al);
        const prevIdx = before.findIndex(function (x) {
          return (pid && x.p === pid) || (!pid && canonName(x.n, cur.al) === canonName(row.n, cur.al));
        });
        const prevRow = prevIdx >= 0 ? before[prevIdx] : null;
        const rows = mergeRows(cur.rows.concat([row]), cur.al);
        const trimmed = rows.slice(0, MAX_ROWS);
        const idx = trimmed.findIndex(function (x) {
          return x.r === row.r || (pid && x.p === pid) ||
            canonName(x.n, cur.al) === canonName(row.n, cur.al);
        });
        const rank = idx >= 0 ? idx + 1 : 0;
        await writeBoard({ v: 1, at: Date.now(), al: cur.al, fx: cur.fx, rows: trimmed.map(packRow) });
        if (!prevRow || score > prevRow.s) {
          const next = trimmed[rank];
          try {
            await announce(
              row.n,
              Math.max(score, prevRow ? prevRow.s : 0),
              rank,
              prevRow ? prevIdx + 1 : 0,
              next ? next.n : '',
              Boolean(prevRow)
            );
          } catch (e) { /* the chat must never break a score */ }
        }
        return { rank: rank, total: trimmed.length };
      });
      return send(res, 200, { ok: true, rank: result.rank, total: result.total, r: row.r });
    } catch (e) {
      return send(res, 502, { ok: false, error: 'store' });
    }
  }

  /* A player's own browser says what its name is now. The row that belongs to
     that browser keeps its score, its time and its place; only the name moves,
     so a rename never makes a second row and never costs a point. */
  if (req.method === 'POST' && path === '/api/name') {
    if (!MANTLE_KEY || !MANTLE_NS) return send(res, 503, { ok: false, error: 'not configured' });
    const ip = String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
    let raw;
    try { raw = await readBody(req); } catch (e) { return send(res, 413, { ok: false, error: 'too large' }); }
    let body;
    try { body = JSON.parse(raw); } catch (e) { return send(res, 400, { ok: false, error: 'bad json' }); }
    if (!body || typeof body !== 'object') return send(res, 400, { ok: false, error: 'bad body' });
    if (!verifyToken(body.sid)) return send(res, 401, { ok: false, error: 'no session' });
    const pid = typeof body.p === 'string' && PID_RE.test(body.p) ? body.p : '';
    if (!pid) return send(res, 400, { ok: false, error: 'no pid' });
    const name = cleanName(body.n);
    if (keyOf(name) === 'لاعب') return send(res, 400, { ok: false, error: 'placeholder name' });
    if (!nameAllowed(ip)) return send(res, 429, { ok: false, error: 'too many' });

    try {
      const out = await serial(async function () {
        const cur = await readBoard();
        const rows = cur.rows.map(rowOf).filter(Boolean);
        let changed = false;
        rows.forEach(function (a) {
          if (a.p === pid && keyOf(a.n) !== keyOf(name)) { a.n = name; changed = true; }
        });
        const after = mergeRows(rows, cur.al);
        if (changed) {
          await writeBoard({ v: 1, at: Date.now(), al: cur.al, fx: cur.fx, rows: after.slice(0, MAX_ROWS).map(packRow) });
        }
        const idx = after.findIndex(function (x) { return x.p === pid; });
        return { changed: changed, name: name, rank: idx >= 0 ? idx + 1 : 0, total: after.length };
      });
      return send(res, 200, { ok: true, changed: out.changed, name: out.name, rank: out.rank, total: out.total });
    } catch (e) {
      return send(res, 502, { ok: false, error: 'store' });
    }
  }

  if (req.method === 'GET' && path === '/api/chat') {
    let since = 0;
    try { since = Math.max(0, parseInt(new URL(req.url, 'http://x').searchParams.get('since') || '0', 10) || 0); } catch (e) { since = 0; }
    try {
      const c = await readChat();
      const msgs = c.msgs.filter(function (m) { return m.i > since; }).slice(-60);
      return send(res, 200, { ok: true, msgs: msgs, next: c.next, at: c.at });
    } catch (e) {
      return send(res, 502, { ok: false, error: 'store' });
    }
  }

  if (req.method === 'POST' && path === '/api/chat') {
    if (!MANTLE_KEY || !MANTLE_NS) return send(res, 503, { ok: false, error: 'not configured' });
    const ip = String(req.headers['x-forwarded-for'] || req.socket.remoteAddress || '').split(',')[0].trim();
    let raw;
    try { raw = await readBody(req); } catch (e) { return send(res, 413, { ok: false, error: 'too large' }); }
    let body;
    try { body = JSON.parse(raw); } catch (e) { return send(res, 400, { ok: false, error: 'bad json' }); }
    if (!body || typeof body !== 'object') return send(res, 400, { ok: false, error: 'bad body' });
    if (!verifyToken(body.sid)) return send(res, 401, { ok: false, error: 'no session' });

    const text = typeof body.m === 'string' ? body.m : '';
    if (/[<>]/.test(text)) return send(res, 400, { ok: false, error: 'no html' });
    const m = cleanChat(text);
    if (!m) return send(res, 400, { ok: false, error: 'empty' });
    if (m.length > CHAT_LEN) return send(res, 400, { ok: false, error: 'too long' });
    if (!chatAllowed(ip)) return send(res, 429, { ok: false, error: 'too many' });

    try {
      const msg = await serial(async function () {
        const c = await readChat();
        const row = { i: c.next, n: cleanName(body.n), m: m, t: Date.now() };
        const msgs = c.msgs.concat([row]).slice(-CHAT_MAX);
        await writeChat({ v: 1, at: Date.now(), next: row.i + 1, msgs: msgs });
        return row;
      });
      return send(res, 200, { ok: true, msg: msg });
    } catch (e) {
      return send(res, 502, { ok: false, error: 'store' });
    }
  }

  /* Owner-only one-row rename. Expected name, score and rank prevent a stale or ambiguous edit. */
  if (req.method === 'POST' && path === '/api/admin/rename') {
    if (!CHAT_ADMIN) return send(res, 503, { ok: false, error: 'no admin key' });
    let raw;
    try { raw = await readBody(req); } catch (e) { return send(res, 413, { ok: false, error: 'too large' }); }
    let body;
    try { body = JSON.parse(raw); } catch (e) { return send(res, 400, { ok: false, error: 'bad json' }); }
    if (!body || typeof body !== 'object') return send(res, 400, { ok: false, error: 'bad body' });
    const given = Buffer.from(typeof body.k === 'string' ? body.k : '', 'utf8');
    const want = Buffer.from(CHAT_ADMIN, 'utf8');
    if (given.length !== want.length || !crypto.timingSafeEqual(given, want)) {
      return send(res, 401, { ok: false, error: 'no admin' });
    }
    const pid = typeof body.p === 'string' && PID_RE.test(body.p) ? body.p : '';
    const expectedNameRaw = typeof body.old === 'string' ? body.old.trim() : '';
    const expectedName = expectedNameRaw ? cleanName(expectedNameRaw) : '';
    const expectedScore = Number.isSafeInteger(body.s) ? body.s : NaN;
    const expectedRank = Number.isSafeInteger(body.rank) ? body.rank : NaN;
    const name = typeof body.n === 'string' ? cleanName(body.n) : 'لاعب';
    if (!pid) return send(res, 400, { ok: false, error: 'bad player id' });
    if (!expectedName || !expectedNameRaw || !Number.isSafeInteger(expectedScore) || expectedScore < 1 || expectedScore > LB_CEIL ||
        !Number.isSafeInteger(expectedRank) || expectedRank < 1 || expectedRank > MAX_ROWS) {
      return send(res, 400, { ok: false, error: 'bad expected row' });
    }
    if (keyOf(name) === 'لاعب') return send(res, 400, { ok: false, error: 'placeholder name' });

    try {
      const out = await serial(async function () {
        const cur = await readBoard();
        const rows = Array.isArray(cur.rows) ? cur.rows.slice() : [];
        const matches = [];
        rows.forEach(function (rawRow, index) {
          const row = rowOf(rawRow);
          if (row && row.p === pid) matches.push({ index: index, raw: rawRow, row: row });
        });
        if (matches.length !== 1) return { ok: false, error: 'row missing or duplicated' };

        const target = matches[0];
        const before = displayBoardRows(rows);
        const beforeIndex = before.findIndex(function (row) { return row.pids.indexOf(pid) >= 0; });
        const beforeRank = beforeIndex + 1;
        if (keyOf(target.row.n) !== keyOf(expectedName) || target.row.s !== expectedScore || beforeRank !== expectedRank) {
          return { ok: false, error: 'row changed' };
        }
        if (keyOf(target.row.n) === keyOf(name)) {
          return { ok: true, changed: false, name: target.row.n, score: target.row.s, rank: beforeRank, total: rows.length };
        }

        rows[target.index] = Object.assign({}, target.raw, { n: name });
        const after = displayBoardRows(rows);
        const afterIndex = after.findIndex(function (row) { return row.pids.indexOf(pid) >= 0; });
        const afterRow = afterIndex >= 0 ? after[afterIndex] : null;
        const afterRank = afterIndex + 1;
        if (!afterRow || afterRank !== beforeRank || afterRow.s !== target.row.s) {
          return { ok: false, error: 'rank or score changed' };
        }
        await writeBoard({ v: 1, at: Date.now(), al: cur.al, fx: cur.fx, rows: rows });
        return { ok: true, changed: true, name: afterRow.n, score: afterRow.s, rank: afterRank, total: rows.length };
      });
      if (!out.ok) return send(res, 409, { ok: false, error: out.error || 'conflict' });
      return send(res, 200, out);
    } catch (e) {
      return send(res, 502, { ok: false, error: 'store' });
    }
  }

  if (req.method === 'POST' && path === '/api/chat/delete') {
    if (!CHAT_ADMIN) return send(res, 503, { ok: false, error: 'no admin key' });
    let raw;
    try { raw = await readBody(req); } catch (e) { return send(res, 413, { ok: false, error: 'too large' }); }
    let body;
    try { body = JSON.parse(raw); } catch (e) { return send(res, 400, { ok: false, error: 'bad json' }); }
    if (!body || typeof body !== 'object') return send(res, 400, { ok: false, error: 'bad body' });
    const given = Buffer.from(typeof body.k === 'string' ? body.k : '', 'utf8');
    const want = Buffer.from(CHAT_ADMIN, 'utf8');
    if (given.length !== want.length || !crypto.timingSafeEqual(given, want)) {
      return send(res, 401, { ok: false, error: 'no admin' });
    }
    const id = typeof body.i === 'number' ? Math.round(body.i) : NaN;
    if (!isFinite(id) || id < 1) return send(res, 400, { ok: false, error: 'bad id' });
    try {
      const out = await serial(async function () {
        const c = await readChat();
        const msgs = c.msgs.filter(function (x) { return x.i !== id; });
        const removed = msgs.length !== c.msgs.length;
        if (removed) await writeChat({ v: 1, at: Date.now(), next: c.next, msgs: msgs });
        return { removed: removed, left: msgs.length };
      });
      return send(res, 200, { ok: true, removed: out.removed, left: out.left });
    } catch (e) {
      return send(res, 502, { ok: false, error: 'store' });
    }
  }

  return send(res, 404, { ok: false, error: 'not found' });
});

server.listen(PORT, function () {
  console.log('ftr board service v' + VERSION + ' on ' + PORT + ' ns=' + (MANTLE_NS || 'MISSING') + ' rate=' + RATE);
  (function attempt(left) {
    migrate()
      .then(function (r) { console.log('migrations: ' + JSON.stringify(r)); })
      .catch(function (e) {
        console.log('migration failed: ' + (e && e.message));
        if (left > 0) setTimeout(function () { attempt(left - 1); }, 5000);
      });
  })(3);
});
