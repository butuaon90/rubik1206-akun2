// Rubik's cube solver: Kociemba two-phase search, written from scratch.
// Move definitions and the facelet layout are the kit's shared problem
// definition (generator/subject/cube.mjs); the search below is original:
// coordinate pruning tables built by BFS at startup, IDA* in both phases,
// node-count budgets only (no clock reads, no randomness) so two runs
// write byte-identical answers.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const URF = 0, UFL = 1, ULB = 2, UBR = 3, DFR = 4, DLF = 5, DBL = 6, DRB = 7;
const UR = 0, UF = 1, UL = 2, UB = 3, DR = 4, DF = 5, DL = 6, DB = 7, FR = 8, FL = 9, BL = 10, BR = 11;

// Six basic quarter turns, in U R F D L B order (kit cube.mjs BASIC).
const BASIC = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

const FACES = 'URFDLB';
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const moveFace = (m) => (m / 3) | 0;

// ---- cube state ----
function solvedState() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneState(s) {
  return { cp: s.cp.slice(), co: s.co.slice(), ep: s.ep.slice(), eo: s.eo.slice() };
}
function applyBasic(st, f) {
  const m = BASIC[f];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const s = m.cp[i]; cp[i] = st.cp[s]; co[i] = (st.co[s] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const s = m.ep[i]; ep[i] = st.ep[s]; eo[i] = (st.eo[s] + m.eo[i]) % 2; }
  st.cp = cp; st.co = co; st.ep = ep; st.eo = eo;
}
function applyMove(st, m) {
  const f = (m / 3) | 0;
  const k = m % 3;
  for (let i = 0; i <= k; i++) applyBasic(st, f);
}
function applyMoves(st, moves) { for (const m of moves) applyMove(st, m); }

// ---- facelet string <-> cubie state (kit's facelet layout definition) ----
const _f = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [_f('U', 9), _f('R', 1), _f('F', 3)], [_f('U', 7), _f('F', 1), _f('L', 3)],
  [_f('U', 1), _f('L', 1), _f('B', 3)], [_f('U', 3), _f('B', 1), _f('R', 3)],
  [_f('D', 3), _f('F', 9), _f('R', 7)], [_f('D', 1), _f('L', 9), _f('F', 7)],
  [_f('D', 7), _f('B', 9), _f('L', 7)], [_f('D', 9), _f('R', 9), _f('B', 7)],
];
const EDGE_FACELET = [
  [_f('U', 6), _f('R', 2)], [_f('U', 8), _f('F', 2)], [_f('U', 4), _f('L', 2)], [_f('U', 2), _f('B', 2)],
  [_f('D', 6), _f('R', 8)], [_f('D', 2), _f('F', 8)], [_f('D', 4), _f('L', 8)], [_f('D', 8), _f('B', 8)],
  [_f('F', 6), _f('R', 4)], [_f('F', 4), _f('L', 6)], [_f('B', 6), _f('L', 4)], [_f('B', 4), _f('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedState();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}
function toFacelets(st) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + st.co[i]) % 3]] = CORNER_COLOR[st.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + st.eo[i]) % 2]] = EDGE_COLOR[st.ep[i]][n];
  return out.join('');
}

// ---- combinatorics ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880];
const CBIN = [];
for (let n = 0; n <= 12; n++) {
  CBIN[n] = [];
  for (let k = 0; k <= 12; k++) CBIN[n][k] = (k < 0 || k > n) ? 0 : (k === 0 || k === n) ? 1 : CBIN[n - 1][k - 1] + CBIN[n - 1][k];
}
function permIndex(perm) {
  const n = perm.length;
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (perm[j] < perm[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function permFromIndex(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const perm = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const j = (idx / f) | 0;
    perm[i] = avail.splice(j, 1)[0];
    idx %= f;
  }
  return perm;
}
function twistIndex(co) {
  let idx = 0;
  for (let i = 0; i < 7; i++) idx += co[i] * (3 ** i);
  return idx;
}
function twistFromIndex(idx) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = idx % 3; idx = (idx / 3) | 0; sum += co[i]; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipIndex(eo) {
  let idx = 0;
  for (let i = 0; i < 11; i++) idx += eo[i] * (2 ** i);
  return idx;
}
function flipFromIndex(idx) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = idx % 2; idx = (idx / 2) | 0; sum += eo[i]; }
  eo[11] = sum % 2;
  return eo;
}
function sliceIndex(ep) {
  let idx = 0, k = 4;
  for (let i = 11; i >= 0; i--) {
    if (ep[i] >= 8) { idx += CBIN[i][k]; k--; }
  }
  return 494 - idx; // solved state (slice edges home) is coordinate 0
}
function slicePositions(idx) {
  return slicePositionsRaw(494 - idx);
}
function slicePositionsRaw(rank) {
  let idx = rank;
  const pos = [];
  let k = 4;
  for (let i = 11; i >= 0; i--) {
    if (idx >= CBIN[i][k]) { pos.push(i); idx -= CBIN[i][k]; k--; }
  }
  return pos.sort((a, b) => a - b);
}
function ep8Index(ep) { return permIndex(ep.slice(0, 8)); }
function slicePermIndex(ep) { return permIndex(ep.slice(8, 12).map((v) => v - 8)); }

// ---- move tables (built once, deterministic) ----
const P2MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U,U2,U',D,D2,D',R2,L2,F2,B2
const P2ORDER_B = [1, 4, 6, 7, 8, 9, 0, 2, 3, 5]; // half-turns first
const ORDER_B = [1, 10, 4, 13, 7, 16, 0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17];

function buildMoveTables() {
  const twistMove = new Int16Array(2187 * 18);
  const flipMove = new Int16Array(2048 * 18);
  const sliceMove = new Int16Array(495 * 18);
  for (let t = 0; t < 2187; t++) {
    const base = solvedState();
    base.co = twistFromIndex(t);
    for (let m = 0; m < 18; m++) {
      const st = cloneState(base);
      applyMove(st, m);
      twistMove[t * 18 + m] = twistIndex(st.co);
    }
  }
  for (let f = 0; f < 2048; f++) {
    const base = solvedState();
    base.eo = flipFromIndex(f);
    for (let m = 0; m < 18; m++) {
      const st = cloneState(base);
      applyMove(st, m);
      flipMove[f * 18 + m] = flipIndex(st.eo);
    }
  }
  for (let s = 0; s < 495; s++) {
    const pos = slicePositions(s);
    const posSet = new Set(pos);
    const base = solvedState();
    const rest = [0, 1, 2, 3, 4, 5, 6, 7];
    let ri = 0, si = 0;
    for (let i = 0; i < 12; i++) {
      if (posSet.has(i)) base.ep[i] = 8 + si++;
      else base.ep[i] = rest[ri++];
    }
    for (let m = 0; m < 18; m++) {
      const st = cloneState(base);
      applyMove(st, m);
      sliceMove[s * 18 + m] = sliceIndex(st.ep);
    }
  }
  const cpMove2 = new Int32Array(40320 * 10);
  const epMove2 = new Int32Array(40320 * 10);
  const spMove = new Int16Array(24 * 10);
  for (let c = 0; c < 40320; c++) {
    const base = solvedState();
    base.cp = permFromIndex(c, 8);
    for (let pi = 0; pi < 10; pi++) {
      const st = cloneState(base);
      applyMove(st, P2MOVES[pi]);
      cpMove2[c * 10 + pi] = permIndex(st.cp);
    }
  }
  for (let e = 0; e < 40320; e++) {
    const base = solvedState();
    const p = permFromIndex(e, 8);
    for (let i = 0; i < 8; i++) base.ep[i] = p[i];
    for (let pi = 0; pi < 10; pi++) {
      const st = cloneState(base);
      applyMove(st, P2MOVES[pi]);
      epMove2[e * 10 + pi] = ep8Index(st.ep);
    }
  }
  for (let s = 0; s < 24; s++) {
    const base = solvedState();
    const p = permFromIndex(s, 4);
    for (let i = 0; i < 4; i++) base.ep[8 + i] = 8 + p[i];
    for (let pi = 0; pi < 10; pi++) {
      const st = cloneState(base);
      applyMove(st, P2MOVES[pi]);
      spMove[s * 10 + pi] = slicePermIndex(st.ep);
    }
  }
  return { twistMove, flipMove, sliceMove, cpMove2, epMove2, spMove };
}

function buildPrune(n1, n2, nMoves, move1, move2) {
  const size = n1 * n2;
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  dist[0] = 0;
  q[0] = 0;
  let head = 0, tail = 1, depth = 0;
  while (head < tail) {
    const levelEnd = tail;
    depth++;
    for (; head < levelEnd; head++) {
      const s = q[head];
      const c1 = (s / n2) | 0, c2 = s % n2;
      const b1 = c1 * nMoves, b2 = c2 * nMoves;
      for (let m = 0; m < nMoves; m++) {
        const ni = move1[b1 + m] * n2 + move2[b2 + m];
        if (dist[ni] === 255) { dist[ni] = depth; q[tail++] = ni; }
      }
    }
  }
  return dist;
}

let TABLES = null;
function initTables() {
  if (TABLES) return TABLES;
  const mt = buildMoveTables();
  const flipSlice = buildPrune(2048, 495, 18, mt.flipMove, mt.sliceMove);
  const twistSlice = buildPrune(2187, 495, 18, mt.twistMove, mt.sliceMove);
  const cpSlice = buildPrune(40320, 24, 10, mt.cpMove2, mt.spMove);
  const epSlice = buildPrune(40320, 24, 10, mt.epMove2, mt.spMove);
  TABLES = { ...mt, flipSlice, twistSlice, cpSlice, epSlice };
  return TABLES;
}

// ---- search ----
function coordsOf(st) {
  return {
    tw: twistIndex(st.co), fl: flipIndex(st.eo), sl: sliceIndex(st.ep),
    cp: permIndex(st.cp), ep: ep8Index(st.ep), sp: slicePermIndex(st.ep),
  };
}

// Canonical move-sequence pruning: no same face twice in a row; no three
// moves on one axis in a row; opposite-face pairs only in canonical order
// (U before D, R before L, F before B) since opposite faces commute.
const AXIS_OF_FACE = [0, 1, 2, 0, 1, 2];
function allowedMove(m, l1, l2) {
  if (l1 < 0) return true;
  const f = (m / 3) | 0, f1 = (l1 / 3) | 0;
  if (f === f1) return false;
  if (AXIS_OF_FACE[f] === AXIS_OF_FACE[f1]) {
    if (l2 >= 0 && AXIS_OF_FACE[(l2 / 3) | 0] === AXIS_OF_FACE[f]) return false;
    if (f === (f1 ^ 3)) return f >= 3; // only U->D, R->L, F->B order
  }
  return true;
}

// Duel winner (variant C): enumerate many phase-1 endpoints, phase-2 with
// transposition table + iterative deepening per endpoint, keep best total.
function solveC(cube, nodeBudget) {
  const T = TABLES;
  const start = coordsOf(cube);
  const init = cloneState(cube);
  let nodes = 0, dead = false, best = null, bestLen = 23;

  function h1(tw, fl, sl) {
    return Math.max(T.flipSlice[fl * 495 + sl], T.twistSlice[tw * 495 + sl]);
  }
  function h2(cp, ep, sp) {
    return Math.max(T.cpSlice[cp * 24 + sp], T.epSlice[ep * 24 + sp]);
  }

  function phase1MinDepth() {
    for (let lim = 0; lim <= 12; lim++) {
      let found = false;
      (function dfs(depth, l1, l2, tw, fl, sl) {
        if (found || dead) return;
        if (depth + h1(tw, fl, sl) > lim) return;
        if (tw === 0 && fl === 0 && sl === 0) { found = true; return; }
        if (depth === lim) return;
        for (let oi = 0; oi < 18; oi++) {
          const m = ORDER_B[oi];
          if (!allowedMove(m, l1, l2)) continue;
          if (++nodes > nodeBudget) { dead = true; return; }
          dfs(depth + 1, m, l1, T.twistMove[tw * 18 + m], T.flipMove[fl * 18 + m], T.sliceMove[sl * 18 + m]);
          if (found || dead) return;
        }
      })(0, -1, -1, start.tw, start.fl, start.sl);
      if (found) return lim;
      if (dead) return -1;
    }
    return -1;
  }

  function collect(d1, keep, cap) {
    const sols = [];
    const path = [];
    const mark = nodes;
    (function dfs(depth, l1, l2, tw, fl, sl) {
      if (dead || sols.length >= keep || nodes - mark > cap) return;
      if (depth + h1(tw, fl, sl) > d1) return;
      if (tw === 0 && fl === 0 && sl === 0) { sols.push(path.slice()); return; }
      if (depth === d1) return;
      for (let oi = 0; oi < 18; oi++) {
        const m = ORDER_B[oi];
        if (!allowedMove(m, l1, l2)) continue;
        if (++nodes > nodeBudget) { dead = true; return; }
        path.push(m);
        dfs(depth + 1, m, l1, T.twistMove[tw * 18 + m], T.flipMove[fl * 18 + m], T.sliceMove[sl * 18 + m]);
        path.pop();
        if (dead || sols.length >= keep || nodes - mark > cap) return;
      }
    })(0, -1, -1, start.tw, start.fl, start.sl);
    return sols;
  }

  function phase2(p1, cap) {
    const c = cloneState(init);
    applyMoves(c, p1);
    const c2 = coordsOf(c);
    const startH = h2(c2.cp, c2.ep, c2.sp);
    const mark = nodes;
    const maxLim = Math.min(17, bestLen - 1 - p1.length);
    for (let LIM = startH; LIM <= maxLim; LIM++) {
      const tt = new Map();
      const p2 = [];
      let found = null;
      (function dfs(depth, l1, cp, ep, sp) {
        if (found || dead) return;
        if (nodes - mark > cap) return;
        const h = h2(cp, ep, sp);
        if (depth + h > LIM) return;
        if (cp === 0 && ep === 0 && sp === 0) { found = p2.slice(); return; }
        if (depth === LIM) return;
        const k = cp * 967680 + ep * 24 + sp;
        const prev = tt.get(k);
        if (prev !== undefined && prev <= depth) return;
        tt.set(k, depth);
        for (let oi = 0; oi < 10; oi++) {
          const pi = P2ORDER_B[oi];
          const m = P2MOVES[pi];
          if (l1 >= 0 && moveFace(m) === moveFace(l1)) continue;
          if (++nodes > nodeBudget) { dead = true; return; }
          p2.push(m);
          dfs(depth + 1, m, T.cpMove2[cp * 10 + pi], T.epMove2[ep * 10 + pi], T.spMove[sp * 10 + pi]);
          p2.pop();
          if (found || dead) return;
        }
      })(0, -1, c2.cp, c2.ep, c2.sp);
      if (found) {
        const tot = p1.concat(found);
        if (tot.length < bestLen) { best = tot; bestLen = tot.length; }
        return true;
      }
      if (dead || nodes - mark > cap) return false;
    }
    return false;
  }

  const dmin = phase1MinDepth();
  if (dmin >= 0) {
    const epCap = Math.max(30000, Math.floor(nodeBudget / 20));
    const collCap = Math.max(100000, Math.floor(nodeBudget / 4));
    for (let d1 = dmin; d1 <= Math.min(12, dmin + 4) && !dead; d1++) {
      const sols = collect(d1, 800, collCap);
      for (const s of sols) {
        phase2(s, epCap);
        if (dead) break;
        if (bestLen <= d1 + 1) break;
      }
      if (best && bestLen <= 15) break;
    }
  }
  if (!best && !dead) {
    const sols = collect(12, 1, nodeBudget);
    if (sols.length > 0) {
      const saved = bestLen;
      bestLen = 23;
      phase2(sols[0], nodeBudget);
      if (!best) bestLen = saved;
    }
  }
  return { moves: best, nodes, dead };
}

// ---- entrypoint: one run answers all 10 instances, deterministically ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(text);
  let out = 'U';
  if (cube !== null) {
    const r = solveC(cube, 15000000);
    if (r.moves !== null) out = r.moves.map(moveName).join(' ');
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out + '\n');
}
console.log('rubik solver done');
