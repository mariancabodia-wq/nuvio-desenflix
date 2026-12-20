'use strict';

var SITE = 'https://desenflix.online';
var BYSE_DEFAULT = 'https://byseraguci.com';
var UA = 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36';

var POW_LR = -1640531535;
var POW_HR = -2048144777;
var POW_MASK = 511;
var POW_PRE_CODE = '000000000000';
var powBuf = new Int32Array(512);
var powDigs = new Uint8Array(12);
var imul = Math.imul || function (a, b) {
  var ah = (a >>> 16) & 0xffff;
  var al = a & 0xffff;
  var bh = (b >>> 16) & 0xffff;
  var bl = b & 0xffff;
  return ((al * bl) + (((ah * bl + al * bh) << 16) >>> 0)) | 0;
};

var cachedToken = { token: '', exp: 0 };

var B64_CHARS = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
var B64_MAP = {};
(function () {
  for (var i = 0; i < B64_CHARS.length; i++) {
    B64_MAP[B64_CHARS.charAt(i)] = i;
  }
})();

function b64urlToBytes(str) {
  var s = String(str || '').replace(/-/g, '+').replace(/_/g, '/').replace(/[\s=]+/g, '');
  var len = s.length;
  var outLen = Math.floor((len * 3) / 4);
  var out = new Uint8Array(outLen);
  var i = 0;
  var j = 0;
  while (i < len) {
    var a = B64_MAP[s.charAt(i++)] || 0;
    var b = i < len ? (B64_MAP[s.charAt(i++)] || 0) : 0;
    var c = i < len ? (B64_MAP[s.charAt(i++)] || 0) : 0;
    var d = i < len ? (B64_MAP[s.charAt(i++)] || 0) : 0;
    var n = (a << 18) | (b << 12) | (c << 6) | d;
    if (j < outLen) out[j++] = (n >>> 16) & 0xff;
    if (j < outLen) out[j++] = (n >>> 8) & 0xff;
    if (j < outLen) out[j++] = n & 0xff;
  }
  return out;
}

function concatBytes(list) {
  var total = 0;
  var i;
  for (i = 0; i < list.length; i++) total += list[i].length;
  var out = new Uint8Array(total);
  var off = 0;
  for (i = 0; i < list.length; i++) {
    out.set(list[i], off);
    off += list[i].length;
  }
  return out;
}

function utf8ToStr(bytes) {
  var out = '';
  var i = 0;
  var len = bytes.length;
  while (i < len) {
    var c = bytes[i++];
    if (c < 0x80) {
      out += String.fromCharCode(c);
    } else if ((c & 0xe0) === 0xc0 && i < len) {
      out += String.fromCharCode(((c & 0x1f) << 6) | (bytes[i++] & 0x3f));
    } else if ((c & 0xf0) === 0xe0 && i + 1 < len) {
      out += String.fromCharCode(((c & 0x0f) << 12) | ((bytes[i++] & 0x3f) << 6) | (bytes[i++] & 0x3f));
    } else if ((c & 0xf8) === 0xf0 && i + 2 < len) {
      var cp = ((c & 0x07) << 18) | ((bytes[i++] & 0x3f) << 12) | ((bytes[i++] & 0x3f) << 6) | (bytes[i++] & 0x3f);
      cp -= 0x10000;
      out += String.fromCharCode(0xd800 + (cp >> 10), 0xdc00 + (cp & 0x3ff));
    }
  }
  return out;
}

// Pure-JS AES-128/192/256-GCM (FIPS 197 + NIST SP 800-38D)
function xtime(x) {
  return ((x << 1) ^ ((x & 0x80) ? 0x11b : 0)) & 0xff;
}

function rotl8(x, n) {
  return ((x << n) | (x >>> (8 - n))) & 0xff;
}

var SBOX = new Uint8Array(256);
(function () {
  var exp = new Uint8Array(256);
  var log = new Uint8Array(256);
  var p = 1;
  var i;
  for (i = 0; i < 255; i++) {
    exp[i] = p;
    log[p] = i;
    p = (p ^ xtime(p)) & 0xff;
  }
  for (i = 0; i < 256; i++) {
    var inv = i === 0 ? 0 : exp[(255 - log[i]) % 255];
    SBOX[i] = (inv ^ rotl8(inv, 1) ^ rotl8(inv, 2) ^ rotl8(inv, 3) ^ rotl8(inv, 4) ^ 0x63) & 0xff;
  }
})();

function aesExpandKey(key) {
  var kl = key.length;
  var nr = kl === 16 ? 10 : (kl === 24 ? 12 : (kl === 32 ? 14 : 0));
  if (!nr) throw new Error('Invalid AES key length: ' + kl);
  var total = 16 * (nr + 1);
  var rk = new Uint8Array(total);
  var i;
  for (i = 0; i < kl; i++) rk[i] = key[i];
  var rcon = 1;
  i = kl;
  while (i < total) {
    var t0 = rk[i - 4];
    var t1 = rk[i - 3];
    var t2 = rk[i - 2];
    var t3 = rk[i - 1];
    if (i % kl === 0) {
      var tmp = t0;
      t0 = SBOX[t1] ^ rcon;
      t1 = SBOX[t2];
      t2 = SBOX[t3];
      t3 = SBOX[tmp];
      rcon = xtime(rcon);
    } else if (kl === 32 && (i % 32) === 16) {
      t0 = SBOX[t0];
      t1 = SBOX[t1];
      t2 = SBOX[t2];
      t3 = SBOX[t3];
    }
    rk[i] = rk[i - kl] ^ t0;
    rk[i + 1] = rk[i - kl + 1] ^ t1;
    rk[i + 2] = rk[i - kl + 2] ^ t2;
    rk[i + 3] = rk[i - kl + 3] ^ t3;
    i += 4;
  }
  return { rk: rk, nr: nr };
}

function aesEncryptBlock(rk, nr, inp) {
  var s = new Uint8Array(16);
  var t = new Uint8Array(16);
  var i, r, ro, c, a0, a1, a2, a3, xr;
  for (i = 0; i < 16; i++) s[i] = inp[i] ^ rk[i];
  for (r = 1; r < nr; r++) {
    t[0] = SBOX[s[0]];  t[1] = SBOX[s[5]];  t[2] = SBOX[s[10]]; t[3] = SBOX[s[15]];
    t[4] = SBOX[s[4]];  t[5] = SBOX[s[9]];  t[6] = SBOX[s[14]]; t[7] = SBOX[s[3]];
    t[8] = SBOX[s[8]];  t[9] = SBOX[s[13]]; t[10] = SBOX[s[2]]; t[11] = SBOX[s[7]];
    t[12] = SBOX[s[12]]; t[13] = SBOX[s[1]]; t[14] = SBOX[s[6]]; t[15] = SBOX[s[11]];
    ro = r * 16;
    for (c = 0; c < 16; c += 4) {
      a0 = t[c]; a1 = t[c + 1]; a2 = t[c + 2]; a3 = t[c + 3];
      xr = a0 ^ a1 ^ a2 ^ a3;
      s[c] = (a0 ^ xtime(a0 ^ a1) ^ xr) ^ rk[ro + c];
      s[c + 1] = (a1 ^ xtime(a1 ^ a2) ^ xr) ^ rk[ro + c + 1];
      s[c + 2] = (a2 ^ xtime(a2 ^ a3) ^ xr) ^ rk[ro + c + 2];
      s[c + 3] = (a3 ^ xtime(a3 ^ a0) ^ xr) ^ rk[ro + c + 3];
    }
  }
  ro = nr * 16;
  t[0] = SBOX[s[0]] ^ rk[ro];      t[1] = SBOX[s[5]] ^ rk[ro + 1];
  t[2] = SBOX[s[10]] ^ rk[ro + 2]; t[3] = SBOX[s[15]] ^ rk[ro + 3];
  t[4] = SBOX[s[4]] ^ rk[ro + 4];  t[5] = SBOX[s[9]] ^ rk[ro + 5];
  t[6] = SBOX[s[14]] ^ rk[ro + 6]; t[7] = SBOX[s[3]] ^ rk[ro + 7];
  t[8] = SBOX[s[8]] ^ rk[ro + 8];  t[9] = SBOX[s[13]] ^ rk[ro + 9];
  t[10] = SBOX[s[2]] ^ rk[ro + 10]; t[11] = SBOX[s[7]] ^ rk[ro + 11];
  t[12] = SBOX[s[12]] ^ rk[ro + 12]; t[13] = SBOX[s[1]] ^ rk[ro + 13];
  t[14] = SBOX[s[6]] ^ rk[ro + 14]; t[15] = SBOX[s[11]] ^ rk[ro + 15];
  return t;
}

function ghashMul(X, Y) {
  var Z = new Uint8Array(16);
  var V = new Uint8Array(16);
  var i, j, k, b, lsb;
  for (i = 0; i < 16; i++) V[i] = Y[i];
  for (i = 0; i < 16; i++) {
    b = X[i];
    for (j = 7; j >= 0; j--) {
      if ((b >>> j) & 1) {
        for (k = 0; k < 16; k++) Z[k] ^= V[k];
      }
      lsb = V[15] & 1;
      for (k = 15; k > 0; k--) V[k] = (V[k] >>> 1) | ((V[k - 1] & 1) << 7);
      V[0] >>>= 1;
      if (lsb) V[0] ^= 0xe1;
    }
  }
  return Z;
}

function ghash(H, ct) {
  var Y = new Uint8Array(16);
  var i, j;
  for (i = 0; i < ct.length; i += 16) {
    for (j = 0; j < 16; j++) {
      if (i + j < ct.length) Y[j] ^= ct[i + j];
    }
    Y = ghashMul(Y, H);
  }
  var lb = new Uint8Array(16);
  var bits = ct.length * 8;
  lb[12] = (bits >>> 24) & 0xff;
  lb[13] = (bits >>> 16) & 0xff;
  lb[14] = (bits >>> 8) & 0xff;
  lb[15] = bits & 0xff;
  for (j = 0; j < 16; j++) Y[j] ^= lb[j];
  return ghashMul(Y, H);
}

function inc32(c) {
  for (var i = 15; i >= 12; i--) {
    c[i] = (c[i] + 1) & 0xff;
    if (c[i] !== 0) break;
  }
}

function aesGcmDecrypt(key, iv, ctWithTag) {
  if (ctWithTag.length < 16) throw new Error('GCM payload too short');
  var exp = aesExpandKey(key);
  var H = aesEncryptBlock(exp.rk, exp.nr, new Uint8Array(16));
  var ctLen = ctWithTag.length - 16;
  var ct = ctWithTag.subarray(0, ctLen);
  var tag = ctWithTag.subarray(ctLen);
  var j0;
  if (iv.length === 12) {
    j0 = new Uint8Array(16);
    j0.set(iv, 0);
    j0[15] = 1;
  } else {
    j0 = ghash(H, iv);
  }
  var s = ghash(H, ct);
  var t0 = aesEncryptBlock(exp.rk, exp.nr, j0);
  var diff = 0;
  var i;
  for (i = 0; i < 16; i++) diff |= (t0[i] ^ s[i]) ^ tag[i];
  if (diff !== 0) throw new Error('GCM auth tag mismatch');

  var ctr = new Uint8Array(16);
  ctr.set(j0, 0);
  var plain = new Uint8Array(ctLen);
  var off, ks, j;
  for (off = 0; off < ctLen; off += 16) {
    inc32(ctr);
    ks = aesEncryptBlock(exp.rk, exp.nr, ctr);
    for (j = 0; j < 16 && off + j < ctLen; j++) {
      plain[off + j] = ct[off + j] ^ ks[j];
    }
  }
  return plain;
}

function decryptBysePayload(json) {
  var p = (json && json.playback) ? json.playback : json;
  if (!p || !p.iv || !p.payload || !Array.isArray(p.key_parts)) return null;
  var kp = p.key_parts;
  var ver = Number(p.version);
  var parts = kp;
  if (ver >= 1 && ver <= 20 && ver <= kp.length && (31 - ver) >= 1 && (31 - ver) <= kp.length) {
    parts = [kp[ver - 1], kp[31 - ver - 1]];
  }
  var keyList = [];
  for (var i = 0; i < parts.length; i++) {
    if (typeof parts[i] === 'string' && parts[i]) keyList.push(b64urlToBytes(parts[i]));
  }
  var key = concatBytes(keyList);
  var iv = b64urlToBytes(p.iv);
  var data = b64urlToBytes(p.payload);
  var plain = aesGcmDecrypt(key, iv, data);
  return JSON.parse(utf8ToStr(plain));
}

function powPreState(pfx) {
  var a = 1779033703, b = 3144134277, c = 1013904242, d = 2773480762, t;
  for (var i = 0; i < pfx.length; i++) {
    a = (a + (pfx.charCodeAt(i) & 255)) | 0; a = (a << 7) | (a >>> 25);
    a = (a + b) | 0; t = d ^ a; d = (t << 16) | (t >>> 16);
    c = (c + d) | 0; t = b ^ c; b = (t << 12) | (t >>> 20);
    a = (a + b) | 0; t = d ^ a; d = (t << 8) | (t >>> 24);
    c = (c + d) | 0; t = b ^ c; b = (t << 7) | (t >>> 25);
  }
  return [a, b, c, d];
}

function powWord0(st, num) {
  var a = st[0], b = st[1], c = st[2], d = st[3], t, i, k, x, v, nv;
  var buf = powBuf;
  var dg = powDigs;
  var m32 = imul;
  var lr = POW_LR;
  var hr = POW_HR;
  var n = num, dl = 0;
  do {
    dg[dl++] = 48 + (n % 10);
    n = (n / 10) | 0;
  } while (n > 0);
  for (i = dl - 1; i >= 0; i--) {
    a = (a + dg[i]) | 0; a = (a << 7) | (a >>> 25);
    a = (a + b) | 0; t = d ^ a; d = (t << 16) | (t >>> 16);
    c = (c + d) | 0; t = b ^ c; b = (t << 12) | (t >>> 20);
    a = (a + b) | 0; t = d ^ a; d = (t << 8) | (t >>> 24);
    c = (c + d) | 0; t = b ^ c; b = (t << 7) | (t >>> 25);
  }
  for (i = 0; i < 8; i++) {
    a = (a + b) | 0; t = d ^ a; d = (t << 16) | (t >>> 16);
    c = (c + d) | 0; t = b ^ c; b = (t << 12) | (t >>> 20);
    a = (a + b) | 0; t = d ^ a; d = (t << 8) | (t >>> 24);
    c = (c + d) | 0; t = b ^ c; b = (t << 7) | (t >>> 25);
  }
  for (i = 0; i < 512; i++) {
    a = (a + b) | 0; t = d ^ a; d = (t << 16) | (t >>> 16);
    c = (c + d) | 0; t = b ^ c; b = (t << 12) | (t >>> 20);
    a = (a + b) | 0; t = d ^ a; d = (t << 8) | (t >>> 24);
    c = (c + d) | 0; t = b ^ c; b = (t << 7) | (t >>> 25);
    buf[i] = a ^ c;
  }
  for (k = 0; k < 2; k++) {
    v = buf[0];
    for (i = 0; i < 511; i++) {
      nv = buf[i + 1];
      x = (v + buf[v & 511]) | 0;
      x = ((x << 13) | (x >>> 19)) ^ m32(nv, lr);
      buf[i] = x;
      v = nv;
      a ^= x;
      a = (a + b) | 0; t = d ^ a; d = (t << 16) | (t >>> 16);
      c = (c + d) | 0; t = b ^ c; b = (t << 12) | (t >>> 20);
      a = (a + b) | 0; t = d ^ a; d = (t << 8) | (t >>> 24);
      c = (c + d) | 0; t = b ^ c; b = (t << 7) | (t >>> 25);
    }
    x = (v + buf[v & 511]) | 0;
    x = ((x << 13) | (x >>> 19)) ^ m32(buf[0], lr);
    buf[511] = x;
    a ^= x;
    a = (a + b) | 0; t = d ^ a; d = (t << 16) | (t >>> 16);
    c = (c + d) | 0; t = b ^ c; b = (t << 12) | (t >>> 20);
    a = (a + b) | 0; t = d ^ a; d = (t << 8) | (t >>> 24);
    c = (c + d) | 0; t = b ^ c; b = (t << 7) | (t >>> 25);
  }
  a = (a + b) | 0; t = d ^ a; d = (t << 16) | (t >>> 16);
  c = (c + d) | 0; t = b ^ c; b = (t << 12) | (t >>> 20);
  a = (a + b) | 0; t = d ^ a; d = (t << 8) | (t >>> 24);
  c = (c + d) | 0; t = b ^ c; b = (t << 7) | (t >>> 25);
  var s = a;
  for (i = 0; i < 64; i++) {
    v = buf[i];
    s = (s + v) | 0;
    s = ((s << 5) | (s >>> 27)) ^ m32(v, hr);
  }
  return (s ^ c) >>> 0;
}

function solvePow(nonce, difficulty, maxMs) {
  var diff = Number(difficulty || 0);
  if (!nonce || diff <= 0) return '0';
  if (diff > 24) return null;
  var limit = (maxMs && maxMs > 0) ? maxMs : 12000;
  var st = powPreState(nonce + ':');
  var shift = 32 - diff;
  var t0 = Date.now();
  for (var n = 0; n < 350000; n++) {
    if ((powWord0(st, n) >>> shift) === 0) return String(n);
    if ((n & 255) === 255 && (Date.now() - t0) > limit) return null;
  }
  return null;
}

function fetchText(url, opts) {
  return fetch(url, opts || { headers: { 'User-Agent': UA } }).then(function (r) {
    return r.text().then(function (text) {
      return { ok: r.ok, status: r.status, url: r.url || url, text: text };
    });
  }).catch(function () {
    return { ok: false, status: 0, url: url, text: '' };
  });
}

function fetchJson(url, opts) {
  return fetchText(url, opts).then(function (res) {
    if (!res.text) return { ok: res.ok, status: res.status, data: null };
    try {
      return { ok: res.ok, status: res.status, data: JSON.parse(res.text) };
    } catch (e) {
      return { ok: false, status: res.status, data: null };
    }
  });
}

function decodeEntities(s) {
  return String(s || '')
    .replace(/&#0?38;|&amp;/gi, '&')
    .replace(/&#0?39;|&apos;|&#8217;|&#8216;/gi, "'")
    .replace(/&quot;|&#8220;|&#8221;/gi, '"')
    .replace(/&#8211;|&ndash;/gi, '-')
    .replace(/&#8212;|&mdash;/gi, '-')
    .replace(/&lt;/gi, '<')
    .replace(/&gt;/gi, '>')
    .replace(/&nbsp;/gi, ' ');
}

function norm(s) {
  var out = decodeEntities(s).toLowerCase();
  if (typeof out.normalize === 'function') {
    out = out.normalize('NFD').replace(/[\u0300-\u036f]/g, '');
  }
  return out
    .replace(/\(\s*dublat[^)]*\)/g, ' ')
    .replace(/\(\s*\d{4}(?:\s*[-–]\s*\d{4})?\s*\)/g, ' ')
    .replace(/[^a-z0-9]+/g, ' ')
    .replace(/\s+/g, ' ')
    .trim();
}

function uniqueStrings(arr) {
  var seen = {};
  var out = [];
  for (var i = 0; i < arr.length; i++) {
    var v = String(arr[i] || '').trim();
    if (!v) continue;
    var k = norm(v);
    if (k && !seen[k]) {
      seen[k] = true;
      out.push(v);
    }
  }
  return out;
}

function extractYear(s) {
  var m = String(s || '').match(/\b(19\d{2}|20\d{2})\b/);
  return m ? Number(m[1]) : 0;
}

function lookupWikidata(tmdbId, isMovie) {
  var prop = isMovie ? 'P4947' : 'P4983';
  var dp = isMovie ? 'P577' : 'P580';
  var q = 'SELECT ?imdb ?en ?ro (MIN(YEAR(?dt)) AS ?yr) WHERE { ?item wdt:' + prop + ' "' + tmdbId + '". ' +
    'OPTIONAL { ?item wdt:P345 ?imdb. } ' +
    'OPTIONAL { ?item rdfs:label ?en. FILTER(LANG(?en)="en") } ' +
    'OPTIONAL { ?item rdfs:label ?ro. FILTER(LANG(?ro)="ro") } ' +
    'OPTIONAL { ?item wdt:' + dp + ' ?dt. } } GROUP BY ?imdb ?en ?ro LIMIT 1';
  var url = 'https://query.wikidata.org/sparql?format=json&query=' + encodeURIComponent(q);
  return fetchJson(url, {
    headers: { 'User-Agent': 'nuvio-desenflix/1.0', 'Accept': 'application/sparql-results+json' }
  }).then(function (r) {
    var b = r.data && r.data.results && r.data.results.bindings && r.data.results.bindings[0];
    if (!b) return null;
    return {
      imdbId: (b.imdb && b.imdb.value) ? b.imdb.value : '',
      enTitle: (b.en && b.en.value) ? b.en.value : '',
      roTitle: (b.ro && b.ro.value) ? b.ro.value : '',
      year: (b.yr && b.yr.value) ? (parseInt(b.yr.value, 10) || 0) : 0
    };
  });
}

function lookupArmFallback(tmdbId, isMovie) {
  if (isMovie) return Promise.resolve('');
  var url = 'https://arm.haglund.dev/api/v2/themoviedb?id=' + encodeURIComponent(tmdbId);
  return fetchJson(url, { headers: { 'User-Agent': UA } }).then(function (r) {
    var d = r.data;
    if (Array.isArray(d)) d = d[0];
    return (d && d.imdb_id) ? String(d.imdb_id) : '';
  });
}

function lookupCinemeta(imdbId, isMovie) {
  if (!imdbId) return Promise.resolve(null);
  var kind = isMovie ? 'movie' : 'series';
  var url = 'https://v3-cinemeta.strem.io/meta/' + kind + '/' + encodeURIComponent(imdbId) + '.json';
  return fetchJson(url, { headers: { 'User-Agent': UA } }).then(function (r) {
    var m = r.data && r.data.meta;
    if (!m) return null;
    return {
      name: m.name || '',
      year: extractYear(m.year || m.releaseInfo || '')
    };
  });
}

function resolveMeta(rawId, isMovie) {
  var idStr = String(rawId || '').trim();
  if (/^tt\d+$/i.test(idStr)) {
    return lookupCinemeta(idStr, isMovie).then(function (cm) {
      if (!cm || !cm.name) return null;
      return {
        tmdbId: '',
        imdbId: idStr,
        title: cm.name,
        year: cm.year,
        titles: uniqueStrings([cm.name, cm.name.split(':')[0]])
      };
    });
  }
  var tmdbId = idStr.replace(/^tmdb:/i, '');
  if (!/^\d+$/.test(tmdbId)) return Promise.resolve(null);

  return lookupWikidata(tmdbId, isMovie).then(function (wd) {
    var imdbId = wd ? wd.imdbId : '';
    var enTitle = wd ? wd.enTitle : '';
    var roTitle = wd ? wd.roTitle : '';
    var wdYear = wd ? wd.year : 0;
    var fastTitle = enTitle || roTitle || '';
    if (fastTitle && wdYear) {
      return {
        tmdbId: tmdbId,
        imdbId: imdbId || '',
        title: fastTitle,
        year: wdYear,
        titles: uniqueStrings([
          fastTitle,
          enTitle,
          roTitle,
          fastTitle.indexOf(':') > 0 ? fastTitle.split(':')[0] : ''
        ])
      };
    }
    var ensureImdb = imdbId ? Promise.resolve(imdbId) : lookupArmFallback(tmdbId, isMovie);
    return ensureImdb.then(function (finalImdb) {
      return lookupCinemeta(finalImdb, isMovie).then(function (cm) {
        var mainTitle = (cm && cm.name) || fastTitle || '';
        if (!mainTitle) return null;
        return {
          tmdbId: tmdbId,
          imdbId: finalImdb || '',
          title: mainTitle,
          year: (cm && cm.year) || wdYear || 0,
          titles: uniqueStrings([
            mainTitle,
            enTitle,
            roTitle,
            mainTitle.indexOf(':') > 0 ? mainTitle.split(':')[0] : ''
          ])
        };
      });
    });
  });
}

function scoreCandidate(post, meta, isMovie) {
  var dm = post.dfx_media || {};
  var dt = post.dfx_tmdb || {};
  var pTitles = [];
  if (dm.original_title) pTitles.push(dm.original_title);
  if (Array.isArray(dm.original_titles)) {
    for (var i = 0; i < dm.original_titles.length; i++) pTitles.push(dm.original_titles[i]);
  }
  if (dt.title) pTitles.push(dt.title);
  if (post.title && post.title.rendered) pTitles.push(post.title.rendered);

  var normP = pTitles.map(norm).filter(Boolean);
  var normQ = meta.titles.map(norm).filter(Boolean);
  var score = 0;
  var matched = false;
  for (var a = 0; a < normQ.length; a++) {
    for (var b = 0; b < normP.length; b++) {
      if (normP[b] === normQ[a]) {
        score = Math.max(score, 100);
        matched = true;
      } else if (normQ[a].length >= 4 && (normP[b].indexOf(normQ[a]) >= 0 || normQ[a].indexOf(normP[b]) >= 0)) {
        score = Math.max(score, 40);
        matched = true;
      }
    }
  }
  if (!matched) return -999;

  var typeTxt = String(dm.type_label || dt.type || '').toLowerCase();
  if (typeTxt) {
    var looksMovie = /film|movie/.test(typeTxt);
    var looksTv = /serial|tv|anime/.test(typeTxt);
    if (isMovie && looksMovie) score += 30;
    else if (!isMovie && looksTv) score += 30;
    else if ((isMovie && looksTv) || (!isMovie && looksMovie)) score -= 80;
  }

  if (meta.year) {
    var pYear = extractYear(dm.year || dt.year || (post.title && post.title.rendered) || '');
    if (pYear === meta.year) score += 25;
    else if (pYear && Math.abs(pYear - meta.year) === 1) score += 10;
    else if (pYear && Math.abs(pYear - meta.year) > 2) score -= 25;
  }
  return score;
}

function inspectPageIds(html) {
  var tmdb = [];
  var imdb = [];
  var m;
  var reTmdb = /themoviedb\.org\/(?:movie|tv)\/(\d+)/gi;
  while ((m = reTmdb.exec(html)) !== null) {
    if (tmdb.indexOf(m[1]) < 0) tmdb.push(m[1]);
  }
  var reImdb = /imdb\.com\/title\/(tt\d+)/gi;
  while ((m = reImdb.exec(html)) !== null) {
    if (imdb.indexOf(m[1]) < 0) imdb.push(m[1]);
  }
  return { tmdb: tmdb, imdb: imdb };
}

function checkPageMatch(cand, html, meta) {
  if (!html) return { exact: false, fallback: false };
  var ids = inspectPageIds(html);
  var tmdbMatch = meta.tmdbId && ids.tmdb.indexOf(meta.tmdbId) >= 0;
  var imdbMatch = meta.imdbId && ids.imdb.indexOf(meta.imdbId) >= 0;
  if (tmdbMatch || imdbMatch) return { exact: true, fallback: true };
  var tmdbConflict = meta.tmdbId && ids.tmdb.length > 0 && ids.tmdb.indexOf(meta.tmdbId) < 0;
  var imdbConflict = meta.imdbId && ids.imdb.length > 0 && ids.imdb.indexOf(meta.imdbId) < 0;
  return { exact: false, fallback: (!tmdbConflict && !imdbConflict && cand.score >= 100) };
}

function findBestPageHtml(meta, isMovie, deadline) {
  var queries = meta.titles.slice(0, 2);
  var reqs = queries.map(function (q) {
    var url = SITE + '/wp-json/wp/v2/posts?search=' + encodeURIComponent(q) +
      '&per_page=10&_fields=id,slug,link,title,dfx_media';
    return fetchJson(url, { headers: { 'User-Agent': UA, 'Referer': SITE + '/' } });
  });

  return Promise.all(reqs).then(function (results) {
    var byId = {};
    var cands = [];
    for (var i = 0; i < results.length; i++) {
      var list = results[i] && results[i].data;
      if (!Array.isArray(list)) continue;
      for (var j = 0; j < list.length; j++) {
        var post = list[j];
        if (!post || !post.id || byId[post.id]) continue;
        byId[post.id] = true;
        var sc = scoreCandidate(post, meta, isMovie);
        if (sc > 0) cands.push({ post: post, score: sc });
      }
    }
    if (!cands.length) return null;
    cands.sort(function (x, y) { return y.score - x.score; });

    var first = cands[0];
    return fetchText(first.post.link, { headers: { 'User-Agent': UA, 'Referer': SITE + '/' } }).then(function (res) {
      var h0 = res.ok ? res.text : '';
      var m0 = checkPageMatch(first, h0, meta);
      if (m0.exact) return h0;
      var fb = m0.fallback ? h0 : null;
      var rest = cands.slice(1, 3);
      if (!rest.length || (deadline && (deadline - Date.now()) < 3000)) return fb;
      return Promise.all(rest.map(function (c) {
        return fetchText(c.post.link, { headers: { 'User-Agent': UA, 'Referer': SITE + '/' } }).then(function (r) {
          return { cand: c, html: r.ok ? r.text : '' };
        });
      })).then(function (pages) {
        for (var k = 0; k < pages.length; k++) {
          var mk = checkPageMatch(pages[k].cand, pages[k].html, meta);
          if (mk.exact) return pages[k].html;
          if (!fb && mk.fallback) fb = pages[k].html;
        }
        return fb;
      });
    });
  });
}

function parseByseEmbed(rawUrl) {
  var u = decodeEntities(rawUrl).trim();
  var m = u.match(/^(https?:\/\/(?:[a-z0-9-]+\.)?(?:byseraguci\.com|byse\.sx))\/e\/([a-z0-9]+)/i);
  if (!m) return null;
  return { origin: m[1], code: m[2], url: u };
}

function extractMovieEmbed(html) {
  var m = html.match(/data-dfx-player-src=["']([^"']+)["']/i) ||
    html.match(/<iframe[^>]+src=["']([^"']*(?:byseraguci\.com|byse\.sx)\/e\/[^"']+)["']/i) ||
    html.match(/(https?:\/\/(?:byseraguci\.com|byse\.sx)\/e\/[a-z0-9]+[^"'<>\s]*)/i);
  return m ? parseByseEmbed(m[1]) : null;
}

function parseSeasonEpisode(titleText, urlText, defaultSeason) {
  var t = decodeEntities(titleText || '');
  var u = decodeEntities(urlText || '');
  var m;
  m = t.match(/sezon(?:ul)?\s*(\d+)[^0-9]{1,12}episod(?:ul)?\s*(\d+)/i) ||
      t.match(/\bs\s*(\d+)\s*e\s*(\d+)\b/i) ||
      t.match(/\b(\d+)\s*x\s*(\d+)\b/i);
  if (m) return { s: Number(m[1]), e: Number(m[2]) };

  m = u.match(/sezon(?:ul)?-(\d+)-episod(?:ul)?-(\d+)/i) ||
      u.match(/(\d+)x(\d{1,3})/i) ||
      u.match(/\bs(\d+)e(\d{1,3})\b/i);
  if (m) return { s: Number(m[1]), e: Number(m[2]) };

  m = t.match(/episod(?:ul)?\s*(\d+)/i) || u.match(/episod(?:ul)?-(\d+)/i);
  if (m) return { s: defaultSeason || 1, e: Number(m[1]) };

  return null;
}

function extractEpisodeEmbed(html, wantS, wantE) {
  var tokenRe = /<h3[^>]*class=["'][^"']*dfx-episode-season[^"']*["'][^>]*>([\s\S]*?)<\/h3>|<details\b[^>]*class=["'][^"']*dfx-episode-card[^"']*["'][^>]*>/gi;
  var curSeason = 1;
  var m;
  while ((m = tokenRe.exec(html)) !== null) {
    if (m[1]) {
      var sm = m[1].match(/(\d+)/);
      if (sm) curSeason = Number(sm[1]);
      continue;
    }
    var tag = m[0];
    var srcM = tag.match(/data-src=["']([^"']+)["']/i);
    if (!srcM) continue;
    var titleM = tag.match(/data-title=["']([^"']+)["']/i);
    var se = parseSeasonEpisode(titleM ? titleM[1] : '', srcM[1], curSeason);
    if (se && se.s === wantS && se.e === wantE) {
      return parseByseEmbed(srcM[1]);
    }
  }
  return null;
}

function byseHeaders(origin, code, token) {
  var h = {
    'User-Agent': UA,
    'Origin': origin,
    'Referer': origin + '/e/' + code + '/',
    'Accept': '*/*',
    'Accept-Language': 'en-US,en;q=0.9',
    'Sec-Fetch-Dest': 'empty',
    'Sec-Fetch-Mode': 'cors',
    'Sec-Fetch-Site': 'same-origin',
    'X-Embed-Origin': SITE,
    'X-Embed-Referer': SITE + '/'
  };
  if (token) h['X-Captcha-Token'] = token;
  return h;
}

function postPlayback(origin, code, token) {
  var h = byseHeaders(origin, code, token);
  h['Content-Type'] = 'application/json';
  return fetchJson(origin + '/api/videos/' + encodeURIComponent(code) + '/embed/playback', {
    method: 'POST',
    headers: h,
    body: '{"fingerprint":{}}'
  });
}

function requestPowChallenge(origin, code) {
  var h = byseHeaders(origin, code, '');
  h['Content-Type'] = 'application/json';
  var base = origin + '/api/videos/' + encodeURIComponent(code) + '/embed/captcha';
  return fetchJson(base, {
    method: 'POST',
    headers: h,
    body: '{}'
  }).then(function (r) {
    var cap = r.data;
    if (!r.ok || !cap || !cap.pow_nonce || !cap.pow_token) return null;
    return { origin: origin, code: code, base: base, headers: h, cap: cap };
  });
}

function yieldTick() {
  if (typeof setTimeout === 'function') {
    return new Promise(function (resolve) { setTimeout(resolve, 0); });
  }
  return Promise.resolve();
}

function verifyPowChallenge(ch, deadline, doYield) {
  if (!ch || !ch.cap) return Promise.resolve('');
  var start = doYield ? yieldTick() : Promise.resolve();
  return start.then(function () {
    var maxPowMs = deadline ? Math.max(2000, deadline - Date.now() - 1100) : 12000;
    var sol = solvePow(ch.cap.pow_nonce, ch.cap.pow_difficulty, maxPowMs);
    if (sol === null) return '';
    return fetchJson(ch.base + '/verify', {
      method: 'POST',
      headers: ch.headers,
      body: JSON.stringify({ pow_token: ch.cap.pow_token, solution: sol })
    }).then(function (vr) {
      var vd = vr.data;
      if (!vr.ok || !vd || vd.status !== 'ok' || !vd.token) return '';
      var expSec = Number(vd.expires_in || ch.cap.expires_in || 1200);
      cachedToken = { token: vd.token, exp: Date.now() + Math.max(60, expSec - 60) * 1000 };
      return vd.token;
    });
  });
}

function acquirePowToken(origin, code, deadline) {
  return requestPowChallenge(origin, code).then(function (ch) {
    return verifyPowChallenge(ch, deadline, false);
  });
}

function resolveByseSources(embed, deadline, preToken) {
  var origin = embed.origin || BYSE_DEFAULT;
  var code = embed.code;
  var tok = preToken || ((cachedToken.token && Date.now() < cachedToken.exp) ? cachedToken.token : '');
  var run;

  if (tok) {
    run = postPlayback(origin, code, tok).then(function (res) {
      if (res.ok && res.data) return res.data;
      cachedToken = { token: '', exp: 0 };
      if (deadline && (deadline - Date.now()) < 2500) return null;
      return acquirePowToken(origin, code, deadline).then(function (newTok) {
        if (!newTok) return null;
        return postPlayback(origin, code, newTok).then(function (res2) {
          return (res2.ok && res2.data) ? res2.data : null;
        });
      });
    });
  } else {
    if (deadline && (deadline - Date.now()) < 2500) return Promise.resolve([]);
    run = acquirePowToken(origin, code, deadline).then(function (newTok) {
      if (!newTok) return null;
      return postPlayback(origin, code, newTok).then(function (res2) {
        return (res2.ok && res2.data) ? res2.data : null;
      });
    });
  }

  return run.then(function (payload) {
    if (!payload) return [];
    var decoded = null;
    try {
      decoded = decryptBysePayload(payload);
    } catch (e) {
      return [];
    }
    return (decoded && Array.isArray(decoded.sources)) ? decoded.sources : [];
  });
}

function detectQuality(src, origin, deadline) {
  var q = String(src.quality || src.label || '').toLowerCase();
  var fallback = q === 'x' ? '1080p' : (q === 'h' ? 'HD' : (q === 'n' ? '480p' : (q === 'l' ? '360p' : 'Auto')));
  if (!src.url || src.url.indexOf('.m3u8') < 0) return Promise.resolve(fallback);
  if (deadline && (deadline - Date.now()) < 1600) return Promise.resolve(fallback);
  return fetchText(src.url, { headers: { 'User-Agent': UA, 'Referer': origin + '/' } }).then(function (r) {
    if (!r.ok || r.text.indexOf('#EXTM3U') < 0) return fallback;
    var maxW = 0;
    var maxH = 0;
    var re = /RESOLUTION=(\d+)x(\d+)/gi;
    var m;
    while ((m = re.exec(r.text)) !== null) {
      var w = Number(m[1]);
      var h = Number(m[2]);
      if (w > maxW) maxW = w;
      if (h > maxH) maxH = h;
    }
    if (maxW >= 3600 || maxH >= 2000) return '4K';
    if (maxW >= 1800 || maxH >= 1000) return '1080p';
    if (maxW >= 1200 || maxH >= 700) return '720p';
    if (maxW >= 800 || maxH >= 460) return '480p';
    if (maxH > 0) return maxH + 'p';
    return fallback;
  });
}

function getStreams(tmdbId, mediaType, seasonNum, episodeNum) {
  var isMovie = String(mediaType || '').toLowerCase() === 'movie';
  var wantS = Number(seasonNum || 1);
  var wantE = Number(episodeNum || 1);
  var deadline = Date.now() + 14200;
  var warmTok = (cachedToken.token && Date.now() < cachedToken.exp) ? cachedToken.token : '';
  var capP = warmTok ? Promise.resolve(null) : requestPowChallenge(BYSE_DEFAULT, POW_PRE_CODE);

  return resolveMeta(tmdbId, isMovie).then(function (meta) {
    if (!meta) return [];
    var pageP = findBestPageHtml(meta, isMovie, deadline);
    var tokP = warmTok
      ? Promise.resolve(warmTok)
      : capP.then(function (ch) { return verifyPowChallenge(ch, deadline, true); });

    return Promise.all([pageP, tokP]).then(function (pair) {
      var html = pair[0];
      var tok = pair[1];
      if (!html) return [];
      var embed = isMovie ? extractMovieEmbed(html) : extractEpisodeEmbed(html, wantS, wantE);
      if (!embed) return [];
      return resolveByseSources(embed, deadline, tok).then(function (sources) {
        if (!sources.length) return [];
        var valid = sources.filter(function (s) { return s && typeof s.url === 'string' && /^https?:\/\//i.test(s.url); });
        return Promise.all(valid.map(function (src) {
          return detectQuality(src, embed.origin, deadline).then(function (quality) {
            return {
              name: 'DesenFlix • Byse',
              title: meta.title + (isMovie ? '' : ' • S' + wantS + 'E' + wantE) + ' • Dublat în Română (' + quality + ' HLS)',
              url: src.url,
              quality: quality,
              headers: {
                'User-Agent': UA,
                'Referer': embed.origin + '/'
              }
            };
          });
        }));
      });
    });
  }).catch(function () {
    return [];
  });
}

if (typeof module !== 'undefined' && module.exports) {
  module.exports = { getStreams: getStreams };
}
