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

const LB_CEIL = 5000000;
const LB_TOP = 10;
const MAX_ROWS = 200;
const RATE = 250;                       // max points per second of session time
const GRACE = 500;                      // points allowed before any time passed
const SESSION_TTL = 6 * 3600 * 1000;    // a session token lives 6 hours
const BODY_MAX = 4096;
const IP_LIMIT = 40;                    // submissions per IP per hour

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
function rowOf(o) {
  if (!o || typeof o !== 'object') return null;
  const s = typeof o.s === 'number' ? Math.round(o.s) : NaN;
  if (!isFinite(s) || s < 1 || s > LB_CEIL || Math.round(s) !== s) return null;
  return {
    n: cleanName(o.n),
    s: s,
    t: typeof o.t === 'number' && o.t > 0 ? o.t : 0,
    r: typeof o.r === 'string' ? o.r.slice(0, 40) : ''
  };
}
function mergeRows(list) {
  const byId = Object.create(null);
  const rows = [];
  list.forEach(function (raw) {
    const a = rowOf(raw);
    if (!a) return;
    const id = a.r ? 'r:' + a.r : '';
    if (id && byId[id]) {
      const cur = byId[id];
      if ((a.t || 0) >= (cur.t || 0)) { cur.n = a.n; cur.s = a.s; cur.t = a.t; cur.r = a.r; }
      return;
    }
    if (id) byId[id] = a;
    rows.push(a);
  });
  const byName = Object.create(null);
  const out = [];
  rows.forEach(function (a) {
    const k = keyOf(a.n);
    const cur = byName[k];
    if (!cur) { byName[k] = a; out.push(a); return; }
    if (a.s > cur.s || (a.s === cur.s && (a.t || 0) > (cur.t || 0))) {
      cur.n = a.n; cur.s = a.s; cur.t = a.t; cur.r = a.r;
    }
  });
  return out.sort(function (x, y) { return y.s - x.s || (x.t || 0) - (y.t || 0); });
}

let chain = Promise.resolve();
function serial(fn) {
  const p = chain.then(fn, fn);
  chain = p.then(function () {}, function () {});
  return p;
}

async function readBoard() {
  const r = await fetch(STORE_URL, {
    headers: { 'X-Mantle-Key': MANTLE_KEY },
    cache: 'no-store'
  });
  if (r.status === 404) return { v: 1, at: 0, rows: [] };
  if (!r.ok) throw new Error('store read ' + r.status);
  const j = await r.json();
  return { v: 1, at: (j && typeof j.at === 'number' && j.at) || 0, rows: (j && Array.isArray(j.rows)) ? j.rows : [] };
}
async function writeBoard(obj) {
  const r = await fetch(STORE_URL, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json', 'X-Mantle-Key': MANTLE_KEY },
    body: JSON.stringify(obj)
  });
  if (!r.ok) throw new Error('store write ' + r.status);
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
    return send(res, 200, { ok: true, t: Date.now(), ready: Boolean(MANTLE_KEY && MANTLE_NS) });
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

    const row = { n: cleanName(body.n), s: score, t: now, r: 'r' + crypto.randomBytes(8).toString('hex') };

    try {
      const result = await serial(async function () {
        const cur = await readBoard();
        const rows = mergeRows(cur.rows.concat([row]));
        const trimmed = rows.slice(0, MAX_ROWS);
        const idx = trimmed.findIndex(function (x) { return x.r === row.r; });
        const rank = idx >= 0 ? idx + 1 : 0;
        await writeBoard({ v: 1, at: Date.now(), rows: trimmed });
        return { rank: rank, total: trimmed.length };
      });
      return send(res, 200, { ok: true, rank: result.rank, total: result.total, r: row.r });
    } catch (e) {
      return send(res, 502, { ok: false, error: 'store' });
    }
  }

  return send(res, 404, { ok: false, error: 'not found' });
});

/* one-off maintenance: remove the self-test row, then this block is reverted */
async function maintenance() {
  try {
    const cur = await readBoard();
    const keep = cur.rows.filter(function (x) {
      const a = rowOf(x);
      return !(a && a.r === 'rb17c560e9941d3c9');
    });
    console.log('maintenance: ' + cur.rows.length + ' -> ' + keep.length);
    if (keep.length !== cur.rows.length) {
      await writeBoard({ v: 1, at: Date.now(), rows: keep });
      console.log('maintenance: written');
    }
  } catch (e) {
    console.log('maintenance failed: ' + e.message);
  }
}

server.listen(PORT, function () {
  console.log('ftr board service on ' + PORT + ' ns=' + (MANTLE_NS || 'MISSING'));
  maintenance();
});
