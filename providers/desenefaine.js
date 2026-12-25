'use strict';

var SITE = 'https://desenflix.online';
var BYSE_DEFAULT = 'https://bysewihe.com';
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
  var a=st[0],b=st[1],c=st[2],d=st[3],t,i,k,x,v,nv,h,n,dl,buf=powBuf,dg=powDigs,m32=imul;
  n=num;dl=0;do{dg[dl++]=48+(n%10);n=(n/10)|0;}while(n>0);for(i=dl-1;i>=0;i--){a=(a+dg[i])|0;a=(a<<7)|(a>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);}a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);for(i=0;i<512;i+=4){a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);buf[i]=a^c;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);buf[i+1]=a^c;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);buf[i+2]=a^c;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);buf[i+3]=a^c;}for(k=0;k<2;k++){v=buf[0];for(i=0;i<510;i+=2){nv=buf[i+1];x=(v+buf[v&511])|0;x=((x<<13)|(x>>>19))^m32(nv,-1640531535);buf[i]=x;v=nv;a^=x;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);nv=buf[i+2];x=(v+buf[v&511])|0;x=((x<<13)|(x>>>19))^m32(nv,-1640531535);buf[i+1]=x;v=nv;a^=x;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);}nv=buf[511];x=(v+buf[v&511])|0;x=((x<<13)|(x>>>19))^m32(nv,-1640531535);buf[510]=x;v=nv;a^=x;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);x=(v+buf[v&511])|0;x=((x<<13)|(x>>>19))^m32(buf[0],-1640531535);buf[511]=x;a^=x;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);}a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);h=a;for(i=0;i<64;i+=4){v=buf[i];h=(h+v)|0;h=((h<<5)|(h>>>27))^m32(v,-2048144777);v=buf[i+1];h=(h+v)|0;h=((h<<5)|(h>>>27))^m32(v,-2048144777);v=buf[i+2];h=(h+v)|0;h=((h<<5)|(h>>>27))^m32(v,-2048144777);v=buf[i+3];h=(h+v)|0;h=((h<<5)|(h>>>27))^m32(v,-2048144777);}
  return (h^c)>>>0;
}
function solvePowRange(st, shift, startN, maxN, stopAt) {
  var s0=st[0],s1=st[1],s2=st[2],s3=st[3],buf=powBuf,dg=powDigs,m32=imul;
  var a,b,c,d,t,i,k,x,v,nv,h,n,dl,num;
  for (num = startN; num < maxN; num++) {
    a=s0;b=s1;c=s2;d=s3;
    n=num;dl=0;do{dg[dl++]=48+(n%10);n=(n/10)|0;}while(n>0);for(i=dl-1;i>=0;i--){a=(a+dg[i])|0;a=(a<<7)|(a>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);}a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);for(i=0;i<512;i+=4){a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);buf[i]=a^c;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);buf[i+1]=a^c;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);buf[i+2]=a^c;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);buf[i+3]=a^c;}for(k=0;k<2;k++){v=buf[0];for(i=0;i<510;i+=2){nv=buf[i+1];x=(v+buf[v&511])|0;x=((x<<13)|(x>>>19))^m32(nv,-1640531535);buf[i]=x;v=nv;a^=x;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);nv=buf[i+2];x=(v+buf[v&511])|0;x=((x<<13)|(x>>>19))^m32(nv,-1640531535);buf[i+1]=x;v=nv;a^=x;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);}nv=buf[511];x=(v+buf[v&511])|0;x=((x<<13)|(x>>>19))^m32(nv,-1640531535);buf[510]=x;v=nv;a^=x;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);x=(v+buf[v&511])|0;x=((x<<13)|(x>>>19))^m32(buf[0],-1640531535);buf[511]=x;a^=x;a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);}a=(a+b)|0;t=d^a;d=(t<<16)|(t>>>16);c=(c+d)|0;t=b^c;b=(t<<12)|(t>>>20);a=(a+b)|0;t=d^a;d=(t<<8)|(t>>>24);c=(c+d)|0;t=b^c;b=(t<<7)|(t>>>25);h=a;for(i=0;i<64;i+=4){v=buf[i];h=(h+v)|0;h=((h<<5)|(h>>>27))^m32(v,-2048144777);v=buf[i+1];h=(h+v)|0;h=((h<<5)|(h>>>27))^m32(v,-2048144777);v=buf[i+2];h=(h+v)|0;h=((h<<5)|(h>>>27))^m32(v,-2048144777);v=buf[i+3];h=(h+v)|0;h=((h<<5)|(h>>>27))^m32(v,-2048144777);}
    if (((h^c)>>>shift) === 0) return { sol: String(num), nextN: num + 1 };
    if ((num & 255) === 255 && Date.now() >= stopAt) return { sol: null, nextN: num + 1 };
  }
  return { sol: null, nextN: maxN };
}
function solvePow(nonce, difficulty, maxMs) {
  var diff = Number(difficulty || 0);
  if (!nonce || diff <= 0) return '0';
  if (diff > 24) return null;
  var limit = (maxMs && maxMs > 0) ? maxMs : 12000;
  return solvePowRange(powPreState(nonce + ':'), 32 - diff, 0, 350000, Date.now() + limit).sol;
}
var DF_BASE = 'https://desenefaine.com';
var DF_UA = (typeof UA !== 'undefined' && UA) ? UA : 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/137.0.0.0 Safari/537.36';
var DF_B64 = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
var DF_LANG_MAP = {
  ro:'RO', ron:'RO', rum:'RO', romana:'RO', romanian:'RO',
  en:'EN', eng:'EN', engleza:'EN', english:'EN',
  es:'ES', spa:'ES', espanol:'ES', spanish:'ES',
  fr:'FR', fra:'FR', fre:'FR', french:'FR',
  de:'DE', deu:'DE', ger:'DE', german:'DE',
  it:'IT', ita:'IT', italian:'IT',
  hu:'HU', hun:'HU', hungarian:'HU',
  pt:'PT', por:'PT', portuguese:'PT',
  ru:'RU', rus:'RU', russian:'RU',
  ja:'JA', jpn:'JA', japanese:'JA'
};
var dfTokCache = {};
var dfPowJobs = {};
var DF_PRE_ORIGIN = 'https://bysewihe.com';
var DF_PRE_CODE = '0000000000';

function dfOrigin(u) { var m = String(u || '').match(/^(https?:\/\/[^/?#]+)/i); return m ? m[1] : ''; }
function dfAbs(u, base) {
  u = String(u || '').trim();
  if (!u) return '';
  if (/^https?:\/\//i.test(u)) return u;
  if (u.indexOf('//') === 0) return 'https:' + u;
  if (u.charAt(0) === '/') return dfOrigin(base) + u;
  return String(base || '').replace(/\/[^/?#]*([?#].*)?$/, '/') + u;
}
function dfEnt(s) {
  return String(s || '').replace(/&amp;/g, '&').replace(/&#0?38;/g, '&')
    .replace(/&quot;/g, '"').replace(/&#0?39;|&#8217;|&apos;/g, "'")
    .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&#(\d+);/g, function(_, n) { return String.fromCharCode(Number(n)); });
}
function dfNorm(s) {
  return dfEnt(s).toLowerCase().replace(/[ăâ]/g, 'a').replace(/î/g, 'i')
    .replace(/[șş]/g, 's').replace(/[țţ]/g, 't').replace(/[^a-z0-9]+/g, ' ').replace(/\s+/g, ' ').trim();
}
function dfCleanTitle(s) {
  return dfEnt(s).replace(/\(\s*\d{4}\s*\)/g, '').replace(/-\s*dublat\b.*$/i, '').replace(/-\s*subtitrat\b.*$/i, '').trim();
}
function dfUniq(arr) {
  var seen = {}, out = [];
  for (var i = 0; i < arr.length; i++) {
    var v = String(arr[i] || '').trim();
    if (v && !seen[v]) { seen[v] = 1; out.push(v); }
  }
  return out;
}
function dfLang(code, name) {
  var c = dfNorm(code), n = dfNorm(name);
  if (DF_LANG_MAP[c]) return DF_LANG_MAP[c];
  if (DF_LANG_MAP[n]) return DF_LANG_MAP[n];
  var m = n.match(/(roman|englez|english|span|french|german|italian|hungar|portug|russ|japan)/);
  if (m) return { roman:'RO', englez:'EN', english:'EN', span:'ES', french:'FR', german:'DE', italian:'IT', hungar:'HU', portug:'PT', russ:'RU', japan:'JA' }[m[1]];
  if (/^[a-z]{2}$/.test(c)) return c.toUpperCase();
  return c ? c.slice(0, 3).toUpperCase() : '';
}
function dfB64Decode(s) {
  var clean = String(s || '').replace(/[^A-Za-z0-9+/=]/g, ''), out = [];
  for (var i = 0; i < clean.length; i += 4) {
    var a = DF_B64.indexOf(clean.charAt(i)), b = DF_B64.indexOf(clean.charAt(i + 1));
    var c = clean.charAt(i + 2) === '=' ? -1 : DF_B64.indexOf(clean.charAt(i + 2));
    var d = clean.charAt(i + 3) === '=' ? -1 : DF_B64.indexOf(clean.charAt(i + 3));
    if (a < 0 || b < 0) break;
    var n = (a << 18) | (b << 12) | ((c > 0 ? c : 0) << 6) | (d > 0 ? d : 0);
    out.push((n >> 16) & 255);
    if (c >= 0) out.push((n >> 8) & 255);
    if (d >= 0) out.push(n & 255);
  }
  return utf8ToStr(new Uint8Array(out));
}
function dfHexRevDecode(hex) {
  var rev = String(hex || '').split('').reverse().join('');
  if (!rev || rev.length % 2 !== 0) return '';
  var out = new Uint8Array(rev.length / 2);
  for (var i = 0; i < rev.length; i += 2) {
    var v = parseInt(rev.slice(i, i + 2), 16);
    if (isNaN(v)) return '';
    out[i / 2] = v;
  }
  return utf8ToStr(out);
}
function dfFetch(url, opts) {
  opts = opts || {};
  return fetch(url, opts).then(function(r) {
    return r.text().then(function(t) { return { ok: r.ok, status: r.status, text: t }; });
  });
}
function dfJson(url, opts) {
  return dfFetch(url, opts).then(function(r) {
    if (!r.ok) return null;
    try { return JSON.parse(r.text); } catch (e) { return null; }
  });
}
function dfWikidata(tmdbId, isMovie) {
  var prop = isMovie ? 'P4947' : 'P4983';
  var q = 'SELECT ?imdb ?ro ?en WHERE { ?item wdt:' + prop + ' "' + tmdbId + '". OPTIONAL { ?item wdt:P345 ?imdb. } OPTIONAL { ?item rdfs:label ?ro. FILTER(LANG(?ro)="ro") } OPTIONAL { ?item rdfs:label ?en. FILTER(LANG(?en)="en") } } LIMIT 3';
  return dfJson('https://query.wikidata.org/sparql?format=json&query=' + encodeURIComponent(q), {
    headers: { 'User-Agent': 'nuvio-desenefaine/1.0', 'Accept': 'application/sparql-results+json' }
  }).then(function(j) {
    var rows = j && j.results && j.results.bindings;
    if (!rows || !rows.length) return {};
    var out = { imdb: '', ro: '', en: '' };
    for (var i = 0; i < rows.length; i++) {
      if (!out.imdb && rows[i].imdb && rows[i].imdb.value) out.imdb = rows[i].imdb.value;
      if (!out.ro && rows[i].ro && rows[i].ro.value) out.ro = rows[i].ro.value;
      if (!out.en && rows[i].en && rows[i].en.value) out.en = rows[i].en.value;
    }
    return out;
  }).catch(function() { return {}; });
}
function dfArm(tmdbId) {
  return dfJson('https://arm.haglund.dev/api/v2/themoviedb?id=' + encodeURIComponent(tmdbId), {
    headers: { 'User-Agent': DF_UA }
  }).then(function(j) {
    var o = Array.isArray(j) ? j[0] : j;
    return (o && o.imdb) ? String(o.imdb) : '';
  }).catch(function() { return ''; });
}
function dfBuildQueries(ro, en, wdEn) {
  var raw = [ro, wdEn, en, dfCleanTitle(ro), dfCleanTitle(wdEn), dfCleanTitle(en)];
  var extra = [];
  for (var i = 0; i < raw.length; i++) {
    var s = String(raw[i] || '').trim();
    if (!s) continue;
    var ci = s.indexOf(':');
    if (ci > 0 && ci < s.length - 2) {
      var sub = s.slice(ci + 1).trim();
      extra.push(sub);
      extra.push(sub.replace(/^(?:the|a|an)\s+/i, '').trim());
    }
    extra.push(s.replace(/^(?:the|a|an)\s+/i, '').trim());
  }
  var all = raw.concat(extra), out = [], seen = {};
  for (var j = 0; j < all.length; j++) {
    var t = String(all[j] || '').trim();
    var k = dfNorm(t);
    if (k && !seen[k]) { seen[k] = 1; out.push(t); }
  }
  return out;
}
function dfGetMeta(rawId, isMovie) {
  var id = String(rawId || '').trim();
  var p = /^tt\d+$/i.test(id) ? Promise.resolve({ imdb: id, ro: '', en: '' }) : dfWikidata(id, isMovie).then(function(w) {
    return w.imdb ? w : dfArm(id).then(function(im) { w.imdb = im; return w; });
  });
  return p.then(function(w) {
    var kind = isMovie ? 'movie' : 'series';
    var cp = w.imdb ? dfJson('https://v3-cinemeta.strem.io/meta/' + kind + '/' + encodeURIComponent(w.imdb) + '.json', { headers: { 'User-Agent': DF_UA } }) : Promise.resolve(null);
    return cp.then(function(cj) {
      var m = (cj && cj.meta) || {};
      var ym = String(m.year || m.releaseInfo || '').match(/(\d{4})/);
      var en = m.name || w.en || '';
      var ro = w.ro || '';
      return {
        imdb: w.imdb || '', titleEn: en, titleRo: ro,
        displayTitle: en || ro || id,
        year: ym ? Number(ym[1]) : 0,
        queries: dfBuildQueries(ro, en, w.en)
      };
    });
  });
}
var DF_STOP = { the:1, a:1, an:1, and:1, of:1, in:1, on:1, at:1, to:1, for:1, si:1, de:1, la:1, din:1, cu:1, un:1, o:1, pe:1, al:1, ale:1, lui:1, cel:1, cea:1, cei:1, cele:1 };
var DF_SFX_RE = /^(?:ul|ului|i|ii|ilor|a|ea|e|ei|le|lor|s|es|ed)$/;
function dfTok(s) {
  var parts = dfNorm(s).split(' '), out = [];
  for (var i = 0; i < parts.length; i++) if (parts[i] && !DF_STOP[parts[i]]) out.push(parts[i]);
  return out;
}
function dfTokMatch(a, b) {
  if (a === b) return 1;
  var sh = a.length <= b.length ? a : b, lo = a.length <= b.length ? b : a;
  if (sh.length >= 5 && lo.indexOf(sh) === 0 && DF_SFX_RE.test(lo.slice(sh.length))) return 0.9;
  return 0;
}
function dfScore(title, slug, year, queries, wantYear) {
  var nt = dfNorm(dfCleanTitle(title)), ns = dfNorm(slug);
  var hay = dfTok(dfCleanTitle(title));
  if (!hay.length) hay = dfTok(slug);
  var best = -100;
  for (var i = 0; i < queries.length; i++) {
    var q = dfNorm(queries[i]);
    if (!q) continue;
    if (nt === q || ns === q) { best = Math.max(best, 100); continue; }
    var qt = dfTok(queries[i]);
    if (!qt.length || !hay.length) continue;
    var matched = 0, exact = 0;
    for (var j = 0; j < qt.length; j++) {
      var hit = 0;
      for (var k = 0; k < hay.length; k++) {
        var sc = dfTokMatch(qt[j], hay[k]);
        if (sc > hit) hit = sc;
      }
      if (hit > 0) { matched++; if (hit === 1) exact++; }
    }
    if (matched === qt.length) {
      var base = exact === qt.length ? 85 : 80;
      best = Math.max(best, Math.max(20, base - Math.abs(hay.length - qt.length) * 10));
    }
  }
  if (best > 0 && wantYear && year) {
    var diff = Math.abs(year - wantYear);
    if (diff === 0) best += 40;
    else if (diff === 1) best += 10;
    else best -= 60;
  }
  return best;
}
function dfPhraseNorm(str, mode) {
  var t = dfEnt(String(str || ''))
    .replace(/&#(\d+);/g, function(_, n) { return String.fromCharCode(Number(n)); })
    .toLowerCase()
    .replace(/[\u0103\u00e2]/g, 'a')
    .replace(/\u00ee/g, 'i')
    .replace(/[\u0219\u015f]/g, 's')
    .replace(/[\u021b\u0163]/g, 't');
  if (mode === 1) t = t.replace(/['\u2018\u2019\u02bc\x60]s\b/g, ' ');
  else if (mode === 2) t = t.replace(/['\u2018\u2019\u02bc\x60]/g, ' ');
  else t = t.replace(/['\u2018\u2019\u02bc\x60]/g, '');
  return t.replace(/[^a-z0-9]+/g, ' ').replace(/^\s+|\s+$/g, '');
}
function dfPageMatch(html, queries, metaYear, pageYear) {
  if (metaYear && pageYear && Math.abs(pageYear - metaYear) > 1) return false;
  var parts = [], mm, dm, om;
  if ((mm = html.match(/<title[^>]*>([\s\S]*?)<\/title>/i))) parts.push(mm[1]);
  if ((dm = html.match(/name=["']description["'][^>]*content=["']([^"']+)["']/i))) parts.push(dm[1]);
  if ((om = html.match(/property=["']og:description["'][^>]*content=["']([^"']+)["']/i))) parts.push(om[1]);
  var h1i = html.search(/<h1\b/i);
  var body = h1i >= 0 ? html.slice(h1i) : html;
  var cut = body.search(/>\s*(?:Similare|Recomandate|Alte filme|Pe aceeasi tema)|<footer\b|class=["'][^"']*(?:related|similar|comments|sidebar)/i);
  if (cut > 0) body = body.slice(0, cut);
  body = body.replace(/<script[\s\S]*?<\/script>/gi, ' ').replace(/<style[\s\S]*?<\/style>/gi, ' ').replace(/<[^>]+>/g, ' ');
  parts.push(body.slice(0, 8000));
  var joined = parts.join(' ');
  var hay0 = ' ' + dfPhraseNorm(joined, 0) + ' ';
  var hay1 = ' ' + dfPhraseNorm(joined, 1) + ' ';
  var hay2 = ' ' + dfPhraseNorm(joined, 2) + ' ';
  for (var i = 0; i < (queries || []).length; i++) {
    var q = queries[i] || '';
    var n0 = dfPhraseNorm(q, 0), n1 = dfPhraseNorm(q, 1), n2 = dfPhraseNorm(q, 2);
    var words = n0 ? n0.split(' ').length : 0;
    if (words >= 2) {
      if ((n0 && hay0.indexOf(' ' + n0 + ' ') >= 0) || (n1 && hay1.indexOf(' ' + n1 + ' ') >= 0) || (n2 && hay2.indexOf(' ' + n2 + ' ') >= 0)) return true;
    } else if (n0.length >= 4) {
      if (hay0.indexOf(' titlu original ' + n0 + ' ') >= 0 || hay0.indexOf(' original title ' + n0 + ' ') >= 0) return true;
    }
  }
  return false;
}
function dfFindPage(meta, isMovie, deadline) {
  var cands = {}, rawHits = [], rawSeen = {}, queries = (meta.queries || []).slice(0, 4);
  return Promise.all(queries.map(function(q) {
    return dfFetch(DF_BASE + '/?s=' + encodeURIComponent(q), { headers: { 'User-Agent': DF_UA, 'Referer': DF_BASE + '/' } }).then(function(r) {
      if (!r.ok) return;
      var sh = r.text || '';
      var li = sh.indexOf('id="lista"');
      var scoped = li >= 0 ? sh.slice(li) : sh;
      var endI = scoped.search(/<footer\b|id=["']sidebar["']/i);
      if (endI > 0) scoped = scoped.slice(0, endI);
      var hasCard = /class=["'][^"']*\bcard\b[^"']*["']/i.test(scoped);
      var re = /<a\b([^>]*href=["'](https:\/\/desenefaine\.com\/(film|serial|anime)\/([^"'\/]+)\/)["'][^>]*)>([\s\S]*?)<\/a>/gi, m;
      while ((m = re.exec(scoped)) !== null) {
        if (hasCard && !/class=["'][^"']*\bcard\b/i.test(m[1])) continue;
        var kind = m[3].toLowerCase();
        if (isMovie ? kind !== 'film' : kind === 'film') continue;
        var inner = m[5] || '';
        var ctitle = (inner.match(/class=["'][^"']*(?:entry-title|card-title|title)[^"']*["'][^>]*>([^<]+)</i) || [])[1]
          || (inner.match(/<b\b[^>]*>([^<]+)<\/b>/i) || [])[1]
          || (inner.match(/<h[1-4][^>]*>([\s\S]*?)<\/h[1-4]>/i) || [])[1]
          || (inner.match(/\balt=["']([^"']+)["']/i) || [])[1]
          || inner;
        ctitle = dfEnt(ctitle.replace(/<[^>]+>/g, ' ').replace(/\s+/g, ' ').trim());
        var cym = inner.match(/<small\b[^>]*>[^<]*?(\d{4})/i);
        var cYear = cym ? Number(cym[1]) : 0;
        var sc = dfScore(ctitle, m[4], cYear, meta.queries, meta.year);
        if (sc > 0 && (!cands[m[2]] || sc > cands[m[2]].score)) {
          cands[m[2]] = { url: m[2], title: ctitle, slug: m[4], score: sc };
        }
        if (!rawSeen[m[2]] && rawHits.length < 4) {
          rawSeen[m[2]] = 1;
          rawHits.push({ url: m[2], title: ctitle, slug: m[4], score: 0 });
        }
      }
    }).catch(function() {});
  })).then(function() {
    var list = Object.keys(cands).map(function(k) { return cands[k]; }).sort(function(a, b) { return b.score - a.score; }).slice(0, 3);
    var tried = {}, best = null;
    function checkOne(c) {
      if (tried[c.url]) return Promise.resolve();
      tried[c.url] = 1;
      return dfFetch(c.url, { headers: { 'User-Agent': DF_UA, 'Referer': DF_BASE + '/' } }).then(function(r) {
        if (!r.ok) return;
        var h1 = (r.text.match(/<h1[^>]*>([^<]+)</i) || [])[1] || c.title;
        var ym = r.text.match(/datePublished["']?\s*[:=]\s*["'](\d{4})/i)
          || r.text.match(/class=["'][^"']*year[^"']*["'][^>]*>(\d{4})/i)
          || r.text.match(/og:title["'][^>]*content=["'][^"']*\((\d{4})\)/i)
          || r.text.match(/<title[^>]*>[^<]*\((\d{4})\)/i);
        var py = ym ? Number(ym[1]) : 0;
        var sc = dfScore(h1, c.slug, py, meta.queries, meta.year);
        if (sc <= 0 && dfPageMatch(r.text, meta.queries, meta.year, py)) {
          sc = (py && meta.year && py === meta.year) ? 95 : 70;
        }
        if (sc > 0 && (!best || sc > best.score)) {
          best = { url: c.url, html: r.text, score: sc, title: dfCleanTitle(h1) };
        }
      }).catch(function() {});
    }
    var idx = 0, rIdx = 0;
    function verify() {
      if (Date.now() > deadline - 5000) return Promise.resolve(best);
      if (best && best.score >= 135) return Promise.resolve(best);
      if (idx < list.length) return checkOne(list[idx++]).then(verify);
      if (!best && rIdx < rawHits.length && rIdx < 3) return checkOne(rawHits[rIdx++]).then(verify);
      return Promise.resolve(best);
    }
    return verify();
  });
}
function dfFindEpisodeUrl(html, wantS, wantE) {
  var re = /href=["'](https:\/\/desenefaine\.com\/epi\/([^"'\/]+)\/?)["']/gi, m;
  while ((m = re.exec(html)) !== null) {
    var slug = m[2].toLowerCase(), s = 0, e = 0, x;
    if ((x = slug.match(/(?:sezon(?:ul)?|season|sez)[\s_.-]*(\d+)[\s_\/-]*(?:episod(?:ul)?|episode|ep)[\s_.-]*(\d+)/))) { s = +x[1]; e = +x[2]; }
    else if ((x = slug.match(/(?:^|[-_])s(\d+)[\s_.-]*ep?[\s_.-]*(\d+)(?:[-_]|$)/))) { s = +x[1]; e = +x[2]; }
    else if ((x = slug.match(/(?:^|[-_])(\d+)x(\d+)(?:[-_]|$)/))) { s = +x[1]; e = +x[2]; }
    else if ((x = slug.match(/(?:^|[-_])(?:episod(?:ul)?|episode|ep)[\s_.-]*(\d+)(?:[-_]|$)/))) { s = 1; e = +x[1]; }
    if (s === wantS && e === wantE) return m[1];
  }
  return '';
}
function dfExtractServers(html) {
  var out = [], seen = {}, m;
  var re = /<button[^>]+data-src=["']([^"']+)["'][^>]*>([\s\S]*?)<\/button>/gi;
  while ((m = re.exec(html || '')) !== null) {
    var raw = dfEnt(m[1] || '').trim();
    if (!raw) continue;
    var url = dfAbs(raw, DF_BASE);
    var lbl = dfEnt((m[2] || '').replace(/<[^>]+>/g, ' ').replace(/\s+/g, ' ').trim())
      .replace(/^Player\s*\d+\s*/i, '');
    if (/^trailer$/i.test(lbl) || /youtube|youtu\.be|vimeo/i.test(url)) continue;
    if (!seen[url]) {
      seen[url] = 1;
      out.push({ url: url, label: lbl || 'Server', isByse: /byse|bxpway|filemoon/i.test(lbl + ' ' + url) });
    }
  }
  if (!out.length) {
    var ire = /<iframe[^>]+src=["']([^"']+)["']/gi;
    while ((m = ire.exec(html || '')) !== null) {
      var u = dfAbs(dfEnt(m[1] || '').trim(), DF_BASE);
      if (!u || /youtube|youtu\.be|vimeo/i.test(u) || seen[u]) continue;
      seen[u] = 1;
      out.push({ url: u, label: 'Server', isByse: /byse|bxpway/i.test(u) });
    }
  }
  return out;
}
function dfUnwrapTrembed(tUrl, pageUrl) {
  if (!/trembed=/i.test(tUrl)) return Promise.resolve(tUrl);
  return dfFetch(tUrl, { headers: { 'User-Agent': DF_UA, 'Referer': pageUrl } }).then(function(r) {
    if (!r.ok) return '';
    var tm = r.text.match(/tid=([0-9a-f]+)/i);
    if (tm) return dfHexRevDecode(tm[1]);
    var ifr = r.text.match(/<iframe[^>]+(?:src|data-src)=["'](https?:\/\/[^"']+)["']/i);
    return ifr ? dfEnt(ifr[1]) : '';
  }).catch(function() { return ''; });
}
function dfParseByse(url) {
  var m = String(url || '').match(/^(https?:\/\/[^/?#]+)\/(?:e|d|v67y|v)\/([a-z0-9]+)/i);
  if (!m) return null;
  if (!/(byse|bxpway|raguci|seraguci)/i.test(m[1])) return null;
  return { origin: m[1], code: m[2], url: url };
}
function dfDecryptPlayback(data) {
  var pb = (data && data.playback) ? data.playback : data;
  if (pb && pb.payload && pb.iv && Array.isArray(pb.key_parts)) {
    var kp = pb.key_parts, v = Number(String(pb.version || '').trim()), a = 31 - v;
    var pk = (v >= 1 && v <= 20 && a >= 1 && v <= kp.length && a <= kp.length) ? [kp[v - 1], kp[a - 1]] : kp;
    var parts = [];
    for (var i = 0; i < pk.length; i++) if (typeof pk[i] === 'string' && pk[i]) parts.push(b64urlToBytes(pk[i]));
    return JSON.parse(utf8ToStr(aesGcmDecrypt(concatBytes(parts), b64urlToBytes(pb.iv), b64urlToBytes(pb.payload))));
  }
  var res = decryptBysePayload(data);
  return typeof res === 'string' ? JSON.parse(res) : res;
}
function dfParseM3(txt) {
  var lines = String(txt || '').split(/\r?\n/), bestW = 0, bestH = 0, bestBw = 0, bestVr = 'SDR';
  var audios = [], subs = [];
  for (var i = 0; i < lines.length; i++) {
    var l = lines[i];
    if (l.indexOf('#EXT-X-STREAM-INF:') === 0) {
      var rm = l.match(/RESOLUTION=(\d+)x(\d+)/i), bm = l.match(/AVERAGE-BANDWIDTH=(\d+)/i) || l.match(/BANDWIDTH=(\d+)/i);
      var vm = l.match(/VIDEO-RANGE=([A-Z0-9]+)/i);
      var w = rm ? +rm[1] : 0, h = rm ? +rm[2] : 0;
      if (w * h >= bestW * bestH) { bestW = w; bestH = h; bestBw = bm ? +bm[1] : bestBw; bestVr = vm ? vm[1].toUpperCase() : 'SDR'; }
    } else if (l.indexOf('#EXT-X-MEDIA:') === 0) {
      var tm = l.match(/TYPE=([A-Z]+)/i), lm = l.match(/LANGUAGE="([^"]*)"/i), nm = l.match(/NAME="([^"]*)"/i);
      var lg = dfLang(lm ? lm[1] : '', nm ? nm[1] : '');
      if (tm && tm[1] === 'AUDIO' && lg) audios.push(lg);
      if (tm && tm[1] === 'SUBTITLES' && lg) subs.push(lg);
    }
  }
  var q = (bestW >= 3800 || bestH >= 2100) ? '4K' : (bestW >= 1800 || bestH >= 1000) ? '1080p' : (bestW >= 1200 || bestH >= 700) ? '720p' : (bestH > 0 ? bestH + 'p' : '');
  return { quality: q, bw: bestBw, vr: bestVr, audios: dfUniq(audios), subs: dfUniq(subs) };
}
function dfTick() {
  return (typeof setTimeout === 'function') ? new Promise(function(r) { setTimeout(r, 0); }) : Promise.resolve();
}
function dfSolveJob(origin, code, deadline, ctl, forceFresh) {
  var c = dfTokCache[origin];
  if (!forceFresh && c && Date.now() < c.exp) return Promise.resolve(c.token);
  var h = { 'User-Agent': DF_UA, 'Referer': origin + '/e/' + code, 'Origin': origin, 'Content-Type': 'application/json', 'Accept': 'application/json' };
  var job = (!forceFresh && dfPowJobs[origin] && Date.now() < dfPowJobs[origin].exp) ? dfPowJobs[origin] : null;
  var chP = job ? Promise.resolve(job) : dfJson(origin + '/api/videos/' + code + '/embed/captcha', { method: 'POST', headers: h, body: '{}' }).then(function(ch) {
    if (!ch || !ch.pow_nonce || !ch.pow_token) return null;
    var j = { code: code, token: ch.pow_token, diff: Number(ch.pow_difficulty || 0), st: powPreState(ch.pow_nonce + ':'), nextN: 0, exp: Date.now() + Math.max(60, (ch.expires_in || 1800) - 90) * 1000 };
    dfPowJobs[origin] = j;
    return j;
  }).catch(function() { return null; });
  return chP.then(function(j) {
    if (!j || j.diff > 24) return '';
    if (j.diff <= 0) return dfVerifyJob(origin, j);
    var shift = 32 - j.diff, stopAt = deadline - 1100;
    function chunk() {
      if ((ctl && ctl.stop) || Date.now() >= stopAt) return Promise.resolve('');
      return dfTick().then(function() {
        if ((ctl && ctl.stop) || Date.now() >= stopAt) return '';
        var end = Math.min(350000, j.nextN + 1024);
        var res = solvePowRange(j.st, shift, j.nextN, end, stopAt);
        j.nextN = res.nextN;
        if (res.sol !== null) return dfVerifyJob(origin, j, res.sol);
        if (j.nextN >= 350000) { delete dfPowJobs[origin]; return ''; }
        return chunk();
      });
    }
    return chunk();
  });
}
function dfVerifyJob(origin, j, sol) {
  var h = { 'User-Agent': DF_UA, 'Referer': origin + '/e/' + j.code, 'Origin': origin, 'Content-Type': 'application/json', 'Accept': 'application/json' };
  return dfJson(origin + '/api/videos/' + j.code + '/embed/captcha/verify', {
    method: 'POST', headers: h, body: JSON.stringify({ pow_token: j.token, solution: String(sol === undefined ? '0' : sol) })
  }).then(function(vr) {
    delete dfPowJobs[origin];
    if (vr && vr.status === 'ok' && vr.token) {
      dfTokCache[origin] = { token: vr.token, exp: Date.now() + Math.max(60, (vr.expires_in || 1200) - 60) * 1000 };
      return vr.token;
    }
    return '';
  }).catch(function() { delete dfPowJobs[origin]; return ''; });
}
function dfGetToken(origin, code, deadline, forceFresh, prePowP) {
  var c = dfTokCache[origin];
  if (!forceFresh && c && Date.now() < c.exp) return Promise.resolve(c.token);
  if (forceFresh) delete dfPowJobs[origin];
  var p = (!forceFresh && prePowP) ? prePowP : Promise.resolve('');
  return p.then(function(tok) {
    if (tok) return tok;
    if (!forceFresh && dfTokCache[origin] && Date.now() < dfTokCache[origin].exp) return dfTokCache[origin].token;
    if (Date.now() > deadline - 1600) return '';
    return dfSolveJob(origin, code, deadline, null, forceFresh);
  });
}
function dfResolveByse(embed, srv, displayTitle, isMovie, wantS, wantE, deadline, prePowP) {
  var h = { 'User-Agent': DF_UA, 'Referer': embed.origin + '/e/' + embed.code, 'Origin': embed.origin, 'Accept': 'application/json' };
  var setP = dfJson(embed.origin + '/api/videos/' + embed.code + '/embed/settings', { headers: h }).catch(function() { return null; });
  var dlP = dfJson(embed.origin + '/api/videos/' + embed.code + '/downloads', { headers: h }).catch(function() { return null; });
  function doPb(tok, retried) {
    if (!tok) return Promise.resolve(null);
    return dfFetch(embed.origin + '/api/videos/' + embed.code + '/embed/playback', {
      method: 'POST',
      headers: { 'User-Agent': DF_UA, 'Referer': embed.origin + '/e/' + embed.code, 'Origin': embed.origin, 'Accept': 'application/json', 'Content-Type': 'application/json', 'X-Captcha-Token': tok },
      body: '{"fingerprint":{"token":"x"}}'
    }).then(function(r) {
      if ((r.status === 401 || r.status === 403) && !retried) {
        delete dfTokCache[embed.origin];
        return dfGetToken(embed.origin, embed.code, deadline, true, null).then(function(nt) { return doPb(nt, true); });
      }
      if (!r.ok) return null;
      try { return JSON.parse(r.text); } catch (e) { return null; }
    });
  }
  return Promise.all([setP, dlP, dfGetToken(embed.origin, embed.code, deadline, false, embed.origin === DF_PRE_ORIGIN ? prePowP : null)]).then(function(arr) {
    var set = arr[0] || {}, dl = arr[1] || {}, tok = arr[2];
    return doPb(tok, false).then(function(data) {
      if (!data) return null;
      var dec;
      try { dec = dfDecryptPlayback(data); } catch (e) { return null; }
      var srcs = (dec && dec.sources) || [];
      var src = null;
      for (var i = 0; i < srcs.length; i++) if (/\.m3u8/i.test(srcs[i].url || '')) { src = srcs[i]; break; }
      if (!src) src = srcs[0];
      if (!src || !src.url) return null;
      var m3Url = dfAbs(src.url, embed.origin + '/');
      return dfFetch(m3Url, { headers: { 'User-Agent': DF_UA, 'Referer': embed.origin + '/', 'Origin': embed.origin } }).then(function(mr) {
        var m = mr.ok && mr.text.indexOf('#EXTM3U') >= 0 ? dfParseM3(mr.text) : { quality:'', bw:0, vr:'SDR', audios:[], subs:[] };
        var dlo = (dl.options && dl.options[0]) || {};
        var quality = m.quality || src.label || src.quality || dlo.label || 'HD';
        var mbps = m.bw ? (m.bw / 1e6).toFixed(1) + ' Mbps' : ((src.bitrate_kbps || src.bitrate_kb) ? ((src.bitrate_kbps || src.bitrate_kb) / 1000).toFixed(1) + ' Mbps' : '');
        var sizeStr = dlo.size_bytes ? (dlo.size_bytes / 1073741824).toFixed(2) + ' GiB' : '';
        var tracks = (dec && dec.tracks) || [], tSubs = [];
        for (var j = 0; j < tracks.length; j++) {
          if (/sub|cap/i.test(tracks[j].kind || '')) {
            var sl = dfLang(tracks[j].language, tracks[j].title);
            if (sl) tSubs.push(sl);
          }
        }
        var subs = dfUniq(m.subs.concat(tSubs));
        var setLang = dfLang(set.default_language, '');
        var audioStr = m.audios.length ? m.audios.join('/') : (srv.langHint ? srv.langHint + ' (label)' : (setLang ? setLang + ' (label)' : 'Default'));
        var subStr = subs.length ? subs.join('/') : 'None';
        var specs = [];
        if (mbps) specs.push(mbps + (m.vr ? ' ' + m.vr : ''));
        if (sizeStr) specs.push(sizeStr);
        var hostTag = /bysewihe/i.test(embed.origin) ? 'Bysewihe' : (/bxpway/i.test(embed.origin) ? 'Bxpway' : 'Byse');
        var tracksLine = 'Sub: ' + subStr + ' \u2022 Audio: ' + audioStr;
        var specLine = specs.join(' \u2022 ');
        return {
          name: 'DeseneFaine \u2022 ' + hostTag + ' \u2022 ' + quality + '\n' + tracksLine,
          title: displayTitle + (isMovie ? '' : ' S' + wantS + 'E' + wantE) + (specLine ? ' \u2022 ' + specLine : '') + '\n' + tracksLine,
          description: specLine,
          url: m3Url,
          quality: quality,
          headers: { 'User-Agent': DF_UA, 'Referer': embed.origin + '/', 'Origin': embed.origin }
        };
      });
    });
  }).catch(function() { return null; });
}
function dfParseDood(url) {
  var m = String(url || '').match(/^https?:\/\/(?:www\.)?(dood(?:stream)?\.[a-z0-9.-]+|dsvplay\.[a-z0-9.-]+|ds2(?:play|video)\.[a-z0-9.-]+|d0+o?0*d\.[a-z0-9.-]+|my\d*cloud\.[a-z0-9.-]+|do7go\.[a-z0-9.-]+)\/(?:e|d)\/([a-zA-Z0-9]+)/i);
  if (!m) return null;
  var host = m[1].toLowerCase(), code = m[2];
  var target = (/^(?:doodstream\.|my\d*cloud\.)/.test(host) ? 'https://' + host : 'https://doodstream.com') + '/e/' + code;
  return { host: host, code: code, url: target };
}
function dfResolveDood(dood, srv, displayTitle, isMovie, wantS, wantE, deadline) {
  if (!dood || Date.now() > deadline - 2000) return Promise.resolve(null);
  return fetch(dood.url, { headers: { 'User-Agent': DF_UA, 'Referer': DF_BASE + '/' } }).then(function(r) {
    if (!r || !r.ok) return null;
    var finalUrl = r.url || dood.url;
    var orig = dfOrigin(finalUrl) || dfOrigin(dood.url) || 'https://doodstream.com';
    return r.text().then(function(html) {
      var pm = (html.match(/(\/pass_md5\/[^'"\s)]+)/) || [])[1];
      if (!pm) return null;
      var tok = (html.slice(html.indexOf(pm)).match(/[?&]token=([a-zA-Z0-9_-]+)/) || [])[1] || (pm.split('/').pop() || '');
      if (!tok) return null;
      var tm = html.match(/<title[^>]*>([^<]+)<\/title>/i);
      var pTitle = tm ? dfEnt(tm[1]) : '';
      var qm = pTitle.match(/\b(2160p|4k|1080p|720p|480p|360p)\b/i);
      var quality = qm ? (/2160|4k/i.test(qm[1]) ? '4K' : qm[1].toLowerCase()) : 'HD';
      var md5Url = pm.indexOf('http') === 0 ? pm : orig + pm;
      return fetch(md5Url, { headers: { 'User-Agent': DF_UA, 'Referer': finalUrl } }).then(function(mr) {
        if (!mr || !mr.ok) return null;
        return mr.text().then(function(base) {
          base = String(base || '').trim();
          if (!/^https?:\/\/\S+$/i.test(base) || /RELOAD/i.test(base)) return null;
          var abc = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789', rnd = '', i;
          for (i = 0; i < 10; i++) rnd += abc.charAt(Math.floor(Math.random() * abc.length));
          var mp4Url = base + rnd + '?token=' + tok + '&expiry=' + Date.now();
          var tag = /dsv/i.test(srv.label || '') ? 'Dsvplay' : 'DoodStream';
          return {
            name: 'DeseneFaine \u2022 ' + tag + ' \u2022 ' + quality + '\nMP4 \u2022 Direct (no PoW)',
            title: displayTitle + (isMovie ? '' : ' S' + wantS + 'E' + wantE) + ' \u2022 ' + tag + ' MP4',
            description: 'MP4 \u2022 Direct',
            url: mp4Url,
            quality: quality,
            headers: { 'User-Agent': DF_UA, 'Referer': orig + '/' }
          };
        });
      });
    });
  }).catch(function() { return null; });
}
function dfVoeB64Bytes(str) {
  var c = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
  var t = String(str || '').replace(/[^A-Za-z0-9+/]/g, '');
  var out = '', i = 0, n = t.length;
  while (i < n) {
    var a = c.indexOf(t.charAt(i++));
    var b = i < n ? c.indexOf(t.charAt(i++)) : -1;
    var d = i < n ? c.indexOf(t.charAt(i++)) : -1;
    var e = i < n ? c.indexOf(t.charAt(i++)) : -1;
    if (a < 0 || b < 0) break;
    var x = (a << 18) | (b << 12) | ((d < 0 ? 0 : d) << 6) | (e < 0 ? 0 : e);
    out += String.fromCharCode((x >> 16) & 255);
    if (d >= 0) out += String.fromCharCode((x >> 8) & 255);
    if (e >= 0) out += String.fromCharCode(x & 255);
  }
  return out;
}
function dfVoeUtf8(b) {
  var out = '', i = 0, n = b.length;
  while (i < n) {
    var c = b.charCodeAt(i++);
    if (c < 128) out += String.fromCharCode(c);
    else if (c > 191 && c < 224 && i < n) out += String.fromCharCode(((c & 31) << 6) | (b.charCodeAt(i++) & 63));
    else if (c > 223 && c < 240 && i + 1 < n) {
      var c2 = b.charCodeAt(i++), c3 = b.charCodeAt(i++);
      out += String.fromCharCode(((c & 15) << 12) | ((c2 & 63) << 6) | (c3 & 63));
    } else if (i + 2 < n) {
      var d2 = b.charCodeAt(i++), d3 = b.charCodeAt(i++), d4 = b.charCodeAt(i++);
      var cp = (((c & 7) << 18) | ((d2 & 63) << 12) | ((d3 & 63) << 6) | (d4 & 63)) - 0x10000;
      out += String.fromCharCode(0xD800 + (cp >> 10), 0xDC00 + (cp & 0x3FF));
    }
  }
  return out;
}
function dfVoeDecode(raw) {
  var t = String(raw || '').replace(/[a-zA-Z]/g, function(ch) {
    var code = ch.charCodeAt(0), base = code <= 90 ? 65 : 97;
    return String.fromCharCode(((code - base + 13) % 26) + base);
  });
  var pats = ['@$', '^^', '~@', '%?', '*~', '*-', '!!', '#&'];
  for (var i = 0; i < pats.length; i++) t = t.split(pats[i]).join('');
  t = t.replace(/_/g, '');
  var s1 = dfVoeB64Bytes(t), s2 = '';
  for (var j = s1.length - 1; j >= 0; j--) s2 += String.fromCharCode(s1.charCodeAt(j) - 3);
  return JSON.parse(dfVoeUtf8(dfVoeB64Bytes(s2)));
}
function dfIsVoe(emb, srv) {
  return /(?:^|[^a-z0-9])voe(?:[^a-z0-9]|$)/i.test((srv && srv.label) || '')
    || /^https?:\/\/(?:www\.)?(?:voe\.[a-z]{2,}|voe(?:un-?block|network|content)[a-z0-9-]*\.[a-z]{2,})\/(?:e|d)\/[a-zA-Z0-9]+/i.test(emb || '');
}
function dfResolveVoe(emb, srv, displayTitle, isMovie, wantS, wantE, deadline) {
  if (!emb || Date.now() > deadline - 2000) return Promise.resolve(null);
  return fetch(emb, { headers: { 'User-Agent': DF_UA, 'Referer': DF_BASE + '/' } }).then(function(r1) {
    if (!r1 || !r1.ok) return null;
    var u1 = r1.url || emb;
    return r1.text().then(function(h1) {
      var red = (h1.match(/location\.(?:href|replace)\s*(?:=|\()\s*['"](https?:\/\/[^'"]+)/i) || [])[1];
      var nextP = red
        ? fetch(red, { headers: { 'User-Agent': DF_UA, 'Referer': u1 } }).then(function(r2) {
            if (!r2 || !r2.ok) return null;
            return r2.text().then(function(h2) { return { url: r2.url || red, html: h2 }; });
          })
        : Promise.resolve({ url: u1, html: h1 });
      return nextP.then(function(page) {
        if (!page || !page.html) return null;
        var jm = page.html.match(/<script[^>]+type=["']application\/json["'][^>]*>\s*\[\s*"([^"]+)"\s*\]\s*<\/script>/i);
        if (!jm) return null;
        var obj;
        try { obj = dfVoeDecode(jm[1]); } catch (e) { return null; }
        if (!obj) return null;
        var hls = typeof obj.source === 'string' && /^https?:\/\//i.test(obj.source) ? obj.source : '';
        var mp4 = obj.direct_access_allowed !== false && typeof obj.direct_access_url === 'string' && /^https?:\/\//i.test(obj.direct_access_url) ? obj.direct_access_url : '';
        var streamUrl = hls || mp4;
        if (!streamUrl) return null;
        var isHls = !!hls;
        var tm = page.html.match(/<title[^>]*>([^<]+)<\/title>/i);
        var pTitle = String(obj.title || (tm ? dfEnt(tm[1]) : '') || '');
        var qm = pTitle.match(/\b(2160p|4k|1080p|720p|480p|360p)\b/i);
        var quality = qm ? (/2160|4k/i.test(qm[1]) ? '4K' : qm[1].toLowerCase()) : 'HD';
        var orig = dfOrigin(page.url) || dfOrigin(emb) || 'https://voe.sx';
        var kindLbl = isHls ? 'HLS' : 'MP4';
        return {
          name: 'DeseneFaine \u2022 Voe \u2022 ' + quality + '\n' + kindLbl + ' \u2022 Direct (no PoW)',
          title: displayTitle + (isMovie ? '' : ' S' + wantS + 'E' + wantE) + ' \u2022 Voe ' + kindLbl,
          description: kindLbl + ' \u2022 Direct',
          url: streamUrl,
          quality: quality,
          headers: { 'User-Agent': DF_UA, 'Referer': orig + '/' }
        };
      });
    });
  }).catch(function() { return null; });
}
function dfResolvePage(pageUrl, pageHtml, displayTitle, isMovie, wantS, wantE, deadline, prePowP, ctl) {
  var servers = dfExtractServers(pageHtml);
  if (!servers.length) { if (ctl) ctl.stop = true; return Promise.resolve([]); }
  return Promise.all(servers.map(function(srv) {
    if (!/trembed=/i.test(srv.url)) return Promise.resolve({ srv: srv, emb: dfEnt(srv.url) });
    return dfUnwrapTrembed(srv.url, pageUrl).then(function(emb) {
      return { srv: srv, emb: dfEnt(emb || '') };
    }).catch(function() { return { srv: srv, emb: '' }; });
  })).then(function(list) {
    var doods = [], voes = [], byses = [], seenD = {}, seenV = {}, seenB = {};
    for (var i = 0; i < list.length; i++) {
      var item = list[i];
      if (!item.emb) continue;
      var d = dfParseDood(item.emb);
      if (d) {
        if (!seenD[d.code]) { seenD[d.code] = 1; doods.push({ dood: d, srv: item.srv }); }
        continue;
      }
      if (dfIsVoe(item.emb, item.srv)) {
        if (!seenV[item.emb]) { seenV[item.emb] = 1; voes.push({ emb: item.emb, srv: item.srv }); }
        continue;
      }
      var b = dfParseByse(item.emb);
      if (b) {
        var bk = b.origin + '/' + b.code;
        if (!seenB[bk]) { seenB[bk] = 1; byses.push({ parsed: b, emb: item.emb, srv: item.srv }); }
      }
    }
    if (!byses.length && ctl) ctl.stop = true;
    var fastJobs = [];
    for (var j = 0; j < doods.length; j++) {
      fastJobs.push(dfResolveDood(doods[j].dood, doods[j].srv, displayTitle, isMovie, wantS, wantE, deadline));
    }
    for (var k = 0; k < voes.length; k++) {
      fastJobs.push(dfResolveVoe(voes[k].emb, voes[k].srv, displayTitle, isMovie, wantS, wantE, deadline));
    }
    var fastP = fastJobs.length
      ? Promise.all(fastJobs).then(function(res) { return res.filter(Boolean); })
      : Promise.resolve([]);
    return fastP.then(function(fast) {
      if (fast.length) { if (ctl) ctl.stop = true; return fast; }
      var streams = [];
      function nextByse(idx) {
        if (idx >= byses.length || Date.now() > deadline - 2200) {
          if (!streams.length && ctl) ctl.stop = true;
          return Promise.resolve(streams);
        }
        var b = byses[idx];
        if (b.parsed.origin !== DF_PRE_ORIGIN && ctl) ctl.stop = true;
        return dfResolveByse(b.parsed, { url: b.emb, label: b.srv.label, isByse: true }, displayTitle, isMovie, wantS, wantE, deadline, prePowP).then(function(st) {
          if (st) { streams.push(st); if (ctl) ctl.stop = true; return streams; }
          return nextByse(idx + 1);
        }).catch(function() { return nextByse(idx + 1); });
      }
      return nextByse(0);
    });
  }).catch(function() { if (ctl) ctl.stop = true; return []; });
}
function getStreams(tmdbId, mediaType, seasonNum, episodeNum) {
  var isMovie = String(mediaType || '').toLowerCase() === 'movie';
  var wantS = Number(seasonNum || 1), wantE = Number(episodeNum || 1);
  var deadline = Date.now() + 14200;
  var ctl = { stop: false };
  var prePowP = dfSolveJob(DF_PRE_ORIGIN, DF_PRE_CODE, deadline, ctl, false);
  return dfGetMeta(tmdbId, isMovie).then(function(meta) {
    if (!meta || !meta.queries.length) { ctl.stop = true; return []; }
    return dfFindPage(meta, isMovie, deadline).then(function(page) {
      if (!page) { ctl.stop = true; return []; }
      if (isMovie) return dfResolvePage(page.url, page.html, meta.displayTitle, true, wantS, wantE, deadline, prePowP, ctl);
      var epUrl = dfFindEpisodeUrl(page.html, wantS, wantE);
      if (!epUrl) { ctl.stop = true; return []; }
      return dfFetch(epUrl, { headers: { 'User-Agent': DF_UA, 'Referer': page.url } }).then(function(er) {
        if (!er.ok) { ctl.stop = true; return []; }
        return dfResolvePage(epUrl, er.text, meta.displayTitle, false, wantS, wantE, deadline, prePowP, ctl);
      });
    });
  }).catch(function() { ctl.stop = true; return []; });
}
module.exports = { getStreams: getStreams };
