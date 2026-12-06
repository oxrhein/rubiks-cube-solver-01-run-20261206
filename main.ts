// main.ts -- a two-phase Rubik's Cube solver for make.fun's
// rubiks-cube-solver-01-run-20261206 ($150, 10 cubes, one 60 s wall budget
// for the whole set).
//
// Herbert Kociemba's two-phase algorithm, implemented from scratch: a cubie
// model, coordinate move tables and pruning tables built once at start-up,
// then a node-budgeted search per cube. Deterministic by construction: every
// limit is a count of search nodes, never the wall clock, so two runs write
// the same bytes -- except for the wall-clock guard below, which only fires
// past 50 s (practice takes ~13 s) and exists so a harder final set or a
// slower grader ends the run with output written instead of timing out.
//
// The search has two stages per cube. First it takes the first solution of
// at most 22 moves (the house baseline's stopping rule), so every cube is
// answered quickly. Then it spends the rest of the cube's node budget
// looking for shorter ones: it enumerates phase-1 states depth by depth and
// tries a capped phase-2 search on the ones whose lower bound can still beat
// the best solution found so far.
//
// Run: node main.ts, with MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR (defaults
// /input and /output). Reads <input>/<id>/cube.txt, writes
// <output>/<id>/solution.txt, one move string per cube. Stdlib only.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Wall-clock guard (emergency only): the whole set gets one 60 s wall
// budget, and a run past it is timed out and earns nothing. The node
// budgets below still govern every normal run, so the guard never trips
// there and two runs write the same bytes. It only fires if the final set
// is much harder or the grader is much slower: then the search stops, the
// best solution so far is kept, and cubes not yet searched still get an
// (empty) solution.txt, so the run finishes inside the wall.
const WALL_START = Date.now();
const WALL_BUDGET_MS = 50000;
let wallHit = false;
function wallExpired() {
  if (wallHit) return true;
  if (Date.now() - WALL_START > WALL_BUDGET_MS) { wallHit = true; return true; }
  return false;
}

const FACES = 'URFDLB';
// Move number m = face * 3 + power: power 0 a quarter turn, 1 a half turn,
// 2 a counter-clockwise quarter turn. The half-turn metric: each counts one.
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const faceOf = (m) => (m / 3) | 0;

// ---------------------------------------------------------------- cubie model
// Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7); edges UR UF UL UB DR DF DL
// DB FR FL BL BR (0..11). A face turn is a "to <- from" permutation plus an
// orientation delta per position: the standard Kociemba tables, written here
// as flat rows, one per face turn U R F D L B.
const CP_MOVE = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const CO_MOVE = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const EP_MOVE = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const EO_MOVE = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// A cube is { cp, co, ep, eo }: corner/edge permutation and orientation.
function identityCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// Applies one quarter turn of face f (0..5) to the cube, in place.
function turnFace(cube, f) {
  const cp = CP_MOVE[f], co = CO_MOVE[f], ep = EP_MOVE[f], eo = EO_MOVE[f];
  const ncp = new Array(8), nco = new Array(8);
  for (let to = 0; to < 8; to++) {
    const from = cp[to];
    ncp[to] = cube.cp[from];
    nco[to] = (cube.co[from] + co[to]) % 3;
  }
  const nep = new Array(12), neo = new Array(12);
  for (let to = 0; to < 12; to++) {
    const from = ep[to];
    nep[to] = cube.ep[from];
    neo[to] = (cube.eo[from] + eo[to]) % 2;
  }
  cube.cp = ncp; cube.co = nco; cube.ep = nep; cube.eo = neo;
  return cube;
}

// ---------------------------------------------------------------- facelets
// Kociemba's facelet order: faces U, R, F, D, L, B, nine facelets each, read
// row by row as the face is seen from outside. The facelet indices of each
// corner and edge position, and the colours of each cubie in solved order.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The cube a 54-letter facelet string names, or null when it names none.
function parseFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8);
  const ep = new Array(12), eo = new Array(12);
  const seenC = new Array(8).fill(false);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const key = s[CORNER_FACELET[i][ori]] + s[CORNER_FACELET[i][(ori + 1) % 3]] + s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) if (CORNER_COLOR[k] === key) { j = k; break; }
    if (j < 0 || seenC[j]) return null;
    seenC[j] = true;
    cp[i] = j; co[i] = ori;
  }
  const seenE = new Array(12).fill(false);
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = -1, o = 0;
    for (let k = 0; k < 12; k++) if (EDGE_COLOR[k] === a + b) { j = k; break; }
    if (j < 0) {
      for (let k = 0; k < 12; k++) if (EDGE_COLOR[k] === b + a) { j = k; break; }
      o = 1;
    }
    if (j < 0 || seenE[j]) return null;
    seenE[j] = true;
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------- combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function cnk(n, k) {
  if (k < 0 || k > n) return 0;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}

// Corner twist (0..2186): base-3 number of co[0..6]; co[7] follows from it.
function twistOf(co) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + co[i];
  return v;
}
// Edge flip (0..2047): base-2 number of eo[0..10]; eo[11] follows from it.
function flipOf(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + eo[i];
  return v;
}

// Index of the positions holding pieces lo..hi, over n positions, in
// position order: the combination rank times k! plus the Lehmer code of
// their order. The identity arrangement ranks 0 whenever the pieces sit on
// the first positions, which holds for URFtoDLF, URtoDF and URtoUL.
function permIndex(perm, lo, hi, n) {
  const k = hi - lo + 1;
  let a = 0, x = 0;
  const seq = new Array(k);
  for (let j = 0; j < n; j++) {
    const p = perm[j];
    if (p >= lo && p <= hi) { a += cnk(j, x + 1); seq[x] = p; x++; }
  }
  let b = 0;
  for (let i = 0; i < k; i++) {
    let c = 0;
    for (let j = i + 1; j < k; j++) if (seq[j] < seq[i]) c++;
    b = b * (k - i) + c;
  }
  return a * FACT[k] + b;
}

// The inverse: write the subset's pieces into `perm` at the positions the
// index names (other positions left -1), and return the positions used.
function permSet(perm, lo, hi, n, idx) {
  const k = hi - lo + 1;
  let a = (idx / FACT[k]) | 0;
  let b = idx % FACT[k];
  const pos = [];
  let rem = a, need = k;
  for (let j = n - 1; j >= 0 && need > 0; j--) {
    const c = cnk(j, need);
    if (rem >= c) { pos.push(j); rem -= c; need--; }
  }
  pos.reverse();
  const avail = [];
  for (let p = lo; p <= hi; p++) avail.push(p);
  for (let i = 0; i < k; i++) {
    const f = FACT[k - 1 - i];
    const c = (b / f) | 0;
    b -= c * f;
    perm[pos[i]] = avail.splice(c, 1)[0];
  }
  return pos;
}

// FRtoBR (0..11879): the slice edges FR FL BL BR, with the combination
// rank counted from the far end, so the solved cube -- slice edges in the
// slice -- is 0; times 24 plus the permutation of the four edges.
function frtoBRIndex(ep) {
  let a = 0, x = 0;
  const seq = new Array(4);
  for (let j = 11; j >= 0; j--) {
    const p = ep[j];
    if (p >= 8 && p <= 11) { a += cnk(11 - j, x + 1); seq[3 - x] = p; x++; }
  }
  let b = 0;
  for (let i = 0; i < 4; i++) {
    let c = 0;
    for (let j = i + 1; j < 4; j++) if (seq[j] < seq[i]) c++;
    b = b * (4 - i) + c;
  }
  return a * 24 + b;
}

// The inverse of frtoBRIndex: writes the four slice edges into `ep`.
function frtoBRSet(ep, idx) {
  let a = (idx / 24) | 0;
  let b = idx % 24;
  // a = sum of C(c_t, t) for t = 1..4 with c_1 < c_2 < c_3 < c_4, where
  // c_t = 11 - (t-th largest selected position).
  const c = new Array(5);
  let rem = a;
  for (let t = 4; t >= 1; t--) {
    const upper = t === 4 ? 11 : c[t + 1] - 1;
    let cc = upper;
    while (cc >= t && cnk(cc, t) > rem) cc--;
    c[t] = cc;
    rem -= cnk(cc, t);
  }
  const pos = [];
  for (let t = 4; t >= 1; t--) pos.push(11 - c[t]);
  const avail = [8, 9, 10, 11];
  for (let i = 0; i < 4; i++) {
    const f = FACT[3 - i];
    const k = (b / f) | 0;
    b -= k * f;
    ep[pos[i]] = avail.splice(k, 1)[0];
  }
  return pos;
}

// Corner parity: the parity of the corner permutation (0 even, 1 odd).
function cornerParity(cp) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++;
  return s % 2;
}

// ---------------------------------------------------------------- move tables
// One table per coordinate: table[i * 18 + m] is the coordinate after move m
// (face * 3 + power) from coordinate i. Built once, by setting a cube to the
// coordinate and turning it -- so the tables only ever depend on the
// coordinate itself, which is what makes them coordinates at all.
const N_TWIST = 2187, N_FLIP = 2048, N_FRTOBR = 11880;
const N_SLICE = 495, N_SLICE2 = 24;
const N_URFTODLF = 20160;
// URtoDF counts 20160 states only on cubes whose U/D edges sit on U/D
// faces -- the subgroup states phase 2 ever sees. Its full range over all
// cubes is 665280, so phase 1 never tracks it directly: it tracks URtoUL
// and UBtoDF (1320 each) and merges them at the subgroup boundary, where
// both are under 336.
const N_URTODF = 20160, N_URTOUL = 1320, N_UBTODF = 1320, N_MERGE = 336;

let T = null; // filled by initTables()

function cubeFromTwist(t) {
  const cube = identityCube();
  let s = 0;
  for (let i = 6; i >= 0; i--) { cube.co[i] = t % 3; s += cube.co[i]; t = (t / 3) | 0; }
  cube.co[7] = (3 - (s % 3)) % 3;
  return cube;
}
function cubeFromFlip(f) {
  const cube = identityCube();
  let s = 0;
  for (let i = 10; i >= 0; i--) { cube.eo[i] = f % 2; s += cube.eo[i]; f = (f / 2) | 0; }
  cube.eo[11] = (2 - (s % 2)) % 2;
  return cube;
}
// A cube whose one coordinate is i and everything else is the identity:
// the subset's pieces sit where the index says, the rest in ascending order.
function fillRest(perm, lo, hi, n) {
  const missing = [];
  const used = new Array(n).fill(false);
  for (let j = 0; j < n; j++) if (perm[j] !== -1) used[perm[j]] = true;
  for (let p = 0; p < n; p++) if (!used[p]) missing.push(p);
  let k = 0;
  for (let j = 0; j < n; j++) if (perm[j] === -1) perm[j] = missing[k++];
  return perm;
}
function cubeFromFRtoBR(i) {
  const cube = identityCube();
  cube.ep = new Array(12).fill(-1);
  frtoBRSet(cube.ep, i);
  fillRest(cube.ep, 8, 11, 12);
  return cube;
}
function cubeFromURFtoDLF(i) {
  const cube = identityCube();
  cube.cp = new Array(8).fill(-1);
  permSet(cube.cp, 0, 5, 8, i);
  fillRest(cube.cp, 0, 5, 8);
  return cube;
}
function cubeFromURtoDF(i) {
  const cube = identityCube();
  cube.ep = new Array(12).fill(-1);
  permSet(cube.ep, 0, 5, 12, i);
  fillRest(cube.ep, 0, 5, 12);
  return cube;
}
function cubeFromURtoUL(i) {
  const cube = identityCube();
  cube.ep = new Array(12).fill(-1);
  permSet(cube.ep, 0, 2, 12, i);
  fillRest(cube.ep, 0, 2, 12);
  return cube;
}
function cubeFromUBtoDF(i) {
  const cube = identityCube();
  cube.ep = new Array(12).fill(-1);
  permSet(cube.ep, 3, 5, 12, i);
  fillRest(cube.ep, 3, 5, 12);
  return cube;
}

function buildMoveTable(size, makeCube, readCoord) {
  const table = new Int32Array(size * 18);
  for (let i = 0; i < size; i++) {
    const cube = makeCube(i);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) {
        turnFace(cube, f);
        table[i * 18 + f * 3 + p] = readCoord(cube);
      }
      turnFace(cube, f);
    }
  }
  return table;
}

// ---------------------------------------------------------------- pruning tables
// Breadth-first distances to the solved coordinate, as one flat byte per
// state. Phase 1's heuristic is the max of the slice/twist and slice/flip
// tables; phase 2's the max of the two parity tables.
function buildPruning(size, moves, next) {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const i = queue[head++];
    const d = table[i] + 1;
    for (let k = 0; k < moves.length; k++) {
      const j = next(i, moves[k]);
      if (table[j] === 255) { table[j] = d; queue[tail++] = j; }
    }
  }
  return table;
}

// Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2 -- the moves that
// keep a phase-1 state inside the subgroup.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
// Parity flips on a quarter turn of R, F, L or B, and on U and D too (a
// 4-cycle is odd); half turns keep it.
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
// Moves allowed after a move of face `last` (6 = none yet): never the same
// face twice running, and opposite faces only in the order U D, R L, F B,
// which keeps each solution's spelling unique.
const NEXT1 = [];
const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  const a1 = [];
  for (let f = 0; f < 6; f++) {
    if (last !== 6 && (f === last || f === last - 3)) continue;
    for (let p = 0; p < 3; p++) a1.push(f * 3 + p);
  }
  NEXT1.push(a1);
  NEXT2.push(MOVES2.filter((m) => last === 6 || (faceOf(m) !== last && faceOf(m) !== last - 3)));
}
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
const ALL_MOVES = Array.from({ length: 18 }, (_, m) => m);

function initTables() {
  if (T) return;
  const twist = buildMoveTable(N_TWIST, cubeFromTwist, (c) => twistOf(c.co));
  const flip = buildMoveTable(N_FLIP, cubeFromFlip, (c) => flipOf(c.eo));
  const frtobr = buildMoveTable(N_FRTOBR, cubeFromFRtoBR, (c) => frtoBRIndex(c.ep));
  const urftodlf = buildMoveTable(N_URFTODLF, cubeFromURFtoDLF, (c) => permIndex(c.cp, 0, 5, 8));
  const urtodf = buildMoveTable(N_URTODF, cubeFromURtoDF, (c) => permIndex(c.ep, 0, 5, 12));
  const urtoul = buildMoveTable(N_URTOUL, cubeFromURtoUL, (c) => permIndex(c.ep, 0, 2, 12));
  const ubtodf = buildMoveTable(N_UBTODF, cubeFromUBtoDF, (c) => permIndex(c.ep, 3, 5, 12));
  // merge[urtoul * 336 + ubtodf] is the URtoDF index of the subgroup state
  // those two halves describe, or -1 when they place two edges on one
  // position. Only the halves under 336 can occur in the subgroup, where
  // the U/D edges sit on U/D faces.
  const merge = new Int32Array(N_MERGE * N_MERGE);
  for (let x = 0; x < N_MERGE; x++) {
    for (let y = 0; y < N_MERGE; y++) {
      const a = identityCube();
      a.ep = new Array(12).fill(-1);
      permSet(a.ep, 0, 2, 12, x);
      const b = identityCube();
      b.ep = new Array(12).fill(-1);
      permSet(b.ep, 3, 5, 12, y);
      let bad = false;
      for (let i = 0; i < 12; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { bad = true; break; }
          b.ep[i] = a.ep[i];
        }
      }
      merge[x * N_MERGE + y] = bad ? -1 : permIndex(b.ep, 0, 5, 12);
    }
  }
  // Phase 1: distance to the subgroup, from (twist, slice) and (flip, slice).
  const sliceTwist = buildPruning(N_SLICE * N_TWIST, ALL_MOVES, (i, m) => {
    const slice = i % N_SLICE;
    const tw = (i / N_SLICE) | 0;
    return twist[tw * 18 + m] * N_SLICE + ((frtobr[slice * 24 * 18 + m] / 24) | 0);
  });
  const sliceFlip = buildPruning(N_SLICE * N_FLIP, ALL_MOVES, (i, m) => {
    const slice = i % N_SLICE;
    const fl = (i / N_SLICE) | 0;
    return flip[fl * 18 + m] * N_SLICE + ((frtobr[slice * 24 * 18 + m] / 24) | 0);
  });
  // Phase 2: distance to solved inside the subgroup, from (corner
  // permutation, slice permutation) and (edge permutation, slice permutation),
  // each with the corner parity. In the subgroup the slice edges never leave
  // the slice, so a FRtoBR index under 24 stays under 24 and doubles as the
  // slice permutation.
  const sliceURFtoDLFParity = buildPruning(N_SLICE2 * N_URFTODLF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const rest = (i / 2) | 0;
    const slice = rest % N_SLICE2;
    const c = (rest / N_SLICE2) | 0;
    return (urftodlf[c * 18 + m] * N_SLICE2 + frtobr[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  const sliceURtoDFParity = buildPruning(N_SLICE2 * N_URTODF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const rest = (i / 2) | 0;
    const slice = rest % N_SLICE2;
    const c = (rest / N_SLICE2) | 0;
    return (urtodf[c * 18 + m] * N_SLICE2 + frtobr[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T = { twist, flip, frtobr, urftodlf, urtodf, urtoul, ubtodf, merge, sliceTwist, sliceFlip, sliceURFtoDLFParity, sliceURtoDFParity };
}

// ---------------------------------------------------------------- whole-cube rotations
// A rotation is a map on 3D vectors, applied to every facelet's position
// and normal. Facelet slots are located in 3D once, from the net's layout:
// U's bottom row touches F, D's top row touches F, and so on. Rotating the
// cube and renaming the colours (the face that moves to U is called U
// afterwards) turns the F/B axis, or the R/L axis, into the U/D axis the
// two-phase search works on, which gives the search an independent shot at
// a short solution on each axis. A move keeps its power under a rotation:
// a proper rotation never turns a clockwise turn counter-clockwise.
function toFacelets(cube) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + cube.co[i]) % 3]] = CORNER_COLOR[cube.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + cube.eo[i]) % 2]] = EDGE_COLOR[cube.ep[i]][n];
  return out.join('');
}

const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function slotGeometry() {
  const slots = [];
  const put = (face, r, c, pos, nor) => { slots[face * 9 + r * 3 + c] = { pos, nor }; };
  for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    put(0, r, c, [c - 1, 1, r - 1], [0, 1, 0]); // U
    put(1, r, c, [1, 1 - r, 1 - c], [1, 0, 0]); // R
    put(2, r, c, [c - 1, 1 - r, 1], [0, 0, 1]); // F
    put(3, r, c, [c - 1, -1, 1 - r], [0, -1, 0]); // D
    put(4, r, c, [-1, 1 - r, c - 1], [-1, 0, 0]); // L
    put(5, r, c, [1 - c, 1 - r, -1], [0, 0, -1]); // B
  }
  return slots;
}
const SLOTS = slotGeometry();
const keyOf = (v) => v.join(',');
function rotationMaps(rot, rotInv) {
  // src[dest] is the old slot that moves to dest; relabel[old face] is the
  // face it becomes. Both are pure geometry, computed once.
  const byGeom = new Map();
  for (let i = 0; i < 54; i++) byGeom.set(keyOf(SLOTS[i].pos) + '|' + keyOf(SLOTS[i].nor), i);
  const src = new Array(54);
  for (let i = 0; i < 54; i++) {
    src[i] = byGeom.get(keyOf(rotInv(SLOTS[i].pos)) + '|' + keyOf(rotInv(SLOTS[i].nor)));
  }
  const relabel = new Array(6);
  for (let f = 0; f < 6; f++) {
    const n = rot(FACE_NORMAL[f]);
    relabel[f] = FACE_NORMAL.findIndex((m) => m[0] === n[0] && m[1] === n[1] && m[2] === n[2]);
  }
  const relabelInv = new Array(6);
  for (let f = 0; f < 6; f++) relabelInv[relabel[f]] = f;
  return { src, relabel, relabelInv };
}
// (x, y, z) -> (x, -z, y): the old B face comes to the top, so the F/B axis
// becomes the U/D axis. (x, y, z) -> (z, x, y): the old R face comes to the
// top, so the R/L axis becomes the U/D axis.
const ROTATIONS = [
  null, // axis 0: no rotation
  rotationMaps(([x, y, z]) => [x, -z, y], ([x, y, z]) => [x, z, -y]),
  rotationMaps(([x, y, z]) => [z, x, y], ([x, y, z]) => [y, z, x]),
];

function rotateCube(cube, ax) {
  const { src, relabel } = ROTATIONS[ax];
  const s = toFacelets(cube);
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[i] = FACES[relabel[FACES.indexOf(s[src[i]])]];
  return parseFacelets(out.join(''));
}

// A solution found on a rotated cube, back in the cube's own faces.
function unrotateMoves(moves, ax) {
  const { relabelInv } = ROTATIONS[ax];
  return moves.map((m) => relabelInv[faceOf(m)] * 3 + (m % 3));
}

// ---------------------------------------------------------------- the search
// Budgets are node counts, never wall time: the same cube always costs the
// same search, so two runs write the same bytes.
const STAGE1_CAP = 4000000; // nodes for the first solution (at most 22 moves)
const PER_AXIS = 6000000; // nodes per cube per axis, both stages together
const ATTEMPT_CAP = 150000; // nodes for one phase-2 attempt on one candidate
const ENUM_PER_DEPTH = 3000000; // nodes spent enumerating one phase-1 depth
const MAX_D1 = 12; // deepest phase 1 the improvement stage tries
const STOP_AT = 14; // a solution this short is good enough to stop improving

function solveOne(cube) {
  initTables();
  const flip0 = flipOf(cube.eo);
  const twist0 = twistOf(cube.co);
  const frtobr0 = frtoBRIndex(cube.ep);
  const slice0 = (frtobr0 / N_SLICE2) | 0;
  const urftodlf0 = permIndex(cube.cp, 0, 5, 8);
  const urtoul0 = permIndex(cube.ep, 0, 2, 12);
  const ubtodf0 = permIndex(cube.ep, 3, 5, 12);
  const parity0 = cornerParity(cube.cp);

  // Phase-1 distance: the max of the two pruning tables. Phase-2 distance:
  // the max of the two parity tables. Both are lower bounds; in the
  // subgroup the FRtoBR index is under 24 and doubles as the slice
  // permutation, which is why dist2 takes the bare index.
  const dist1 = (flip, twist, slice) =>
    Math.max(T.sliceFlip[flip * N_SLICE + slice], T.sliceTwist[twist * N_SLICE + slice]);
  const dist2 = (urtodf, urftodlf, frtobr, parity) =>
    Math.max(
      T.sliceURtoDFParity[(urtodf * N_SLICE2 + frtobr) * 2 + parity],
      T.sliceURFtoDLFParity[(urftodlf * N_SLICE2 + frtobr) * 2 + parity],
    );

  const path = new Int8Array(64);
  let best = null;
  let bestLen = 23;
  let spent = 0;
  let stop = false;

  // Phase 2, exact depth: a solution of exactly `togo` moves from a phase-1
  // state, written into path[depth..]. Returns 1 on a solution, 0 when the
  // depth is exhausted without one, 2 when `deadline` (a node count) is hit.
  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, last, deadline) {
    if (++spent > deadline) return 2;
    if ((spent & 4095) === 0 && wallExpired()) return 2;
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0 ? 1 : 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return 0;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      const r = phase2(
        depth + 1, togo - 1,
        T.urtodf[urtodf * 18 + m], T.urftodlf[urftodlf * 18 + m],
        T.frtobr[frtobr * 18 + m], PARITY_MOVE[parity][m], faceOf(m), deadline,
      );
      if (r !== 0) return r;
    }
    return 0;
  }

  // Runs phase 2 for one phase-1 state of depth d1, shortest first. The
  // URtoDF index of the state comes from merging its two edge halves.
  function startPhase2First(d1, urtoul, ubtodf, urftodlf, frtobr, parity, deadline) {
    const urtodf = T.merge[urtoul * N_MERGE + ubtodf];
    if (urtodf < 0) return false;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    const last = d1 === 0 ? 6 : faceOf(path[d1 - 1]);
    for (let d2 = d2min; d1 + d2 <= 22; d2++) {
      const r = phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last, deadline);
      if (r === 1) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return true;
      }
      if (r === 2) { stop = true; return false; }
    }
    return false;
  }

  // Stage 1: phase 1 by increasing depth, phase 2 on each state it reaches,
  // stopping at the first solution of at most 22 moves.
  function phase1First(depth, togo, flip, twist, frtobr, urftodlf, urtoul, ubtodf, parity, last, deadline) {
    if (++spent > deadline) { stop = true; return; }
    if ((spent & 4095) === 0 && wallExpired()) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, (frtobr / N_SLICE2) | 0) === 0
        && (depth === 0 || !IN_MOVES2[path[depth - 1]])) {
        if (startPhase2First(depth, urtoul, ubtodf, urftodlf, frtobr, parity, deadline)) stop = true;
      }
      return;
    }
    if (dist1(flip, twist, (frtobr / N_SLICE2) | 0) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1First(
        depth + 1, togo - 1,
        T.flip[flip * 18 + m], T.twist[twist * 18 + m], T.frtobr[frtobr * 18 + m],
        T.urftodlf[urftodlf * 18 + m], T.urtoul[urtoul * 18 + m], T.ubtodf[ubtodf * 18 + m],
        PARITY_MOVE[parity][m], faceOf(m), deadline,
      );
      if (stop) return;
    }
  }

  function runStage1(deadline) {
    stop = false;
    for (let d1 = 0; d1 <= 22 && !stop; d1++) {
      phase1First(0, d1, flip0, twist0, frtobr0, urftodlf0, urtoul0, ubtodf0, parity0, 6, deadline);
    }
  }

  runStage1(STAGE1_CAP);
  if (!best && !wallHit) runStage1(PER_AXIS); // the first cap ran out before any solution

  // Stage 2: for each phase-1 depth, enumerate the subgroup states it
  // reaches and try a capped phase-2 search on the ones whose lower bound
  // can still beat the best solution. A phase-1 state whose last move is a
  // phase-2 move is skipped: the same total solution is found with that
  // move counted in phase 2 instead. Running out of a depth's enumeration
  // nodes only ends that depth, never the whole stage.
  if (best) {
    stop = false;
    const d1min = dist1(flip0, twist0, slice0);
    for (let d1 = d1min; d1 <= MAX_D1 && !stop && spent < PER_AXIS; d1++) {
      const enumStart = spent;
      let enumDone = false;
      (function dfs(depth, togo, flip, twist, frtobr, urftodlf, urtoul, ubtodf, parity, last) {
        if (enumDone || stop) return;
        if (++spent > PER_AXIS) { stop = true; return; }
        if (spent - enumStart > ENUM_PER_DEPTH) { enumDone = true; return; }
        if ((spent & 4095) === 0 && wallExpired()) { stop = true; return; }
        if (togo === 0) {
          if (dist1(flip, twist, (frtobr / N_SLICE2) | 0) !== 0) return;
          if (depth !== 0 && IN_MOVES2[path[depth - 1]]) return;
          const urtodf = T.merge[urtoul * N_MERGE + ubtodf];
          if (urtodf < 0) return;
          const d2min = dist2(urtodf, urftodlf, frtobr, parity);
          if (d1 + d2min >= bestLen) return;
          const lastFace = d1 === 0 ? 6 : faceOf(path[d1 - 1]);
          for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
            const r = phase2(d1, d2, urtodf, urftodlf, frtobr, parity, lastFace,
              Math.min(spent + ATTEMPT_CAP, PER_AXIS));
            if (r === 1) {
              best = Array.from(path.subarray(0, d1 + d2));
              bestLen = d1 + d2;
              if (bestLen <= STOP_AT) stop = true;
              return;
            }
            if (r === 2) { if (wallHit || spent >= PER_AXIS) stop = true; return; } // wall hit, or this candidate is too expensive; move on
            if (stop) return;
          }
          return;
        }
        if (dist1(flip, twist, (frtobr / N_SLICE2) | 0) > togo) return;
        const next = NEXT1[last];
        const rot = (d1 * 5) % next.length;
        for (let k = 0; k < next.length; k++) {
          const m = next[(k + rot) % next.length];
          path[depth] = m;
          dfs(
            depth + 1, togo - 1,
            T.flip[flip * 18 + m], T.twist[twist * 18 + m], T.frtobr[frtobr * 18 + m],
            T.urftodlf[urftodlf * 18 + m], T.urtoul[urtoul * 18 + m], T.ubtodf[ubtodf * 18 + m],
            PARITY_MOVE[parity][m], faceOf(m),
          );
          if (enumDone || stop) return;
        }
      })(0, d1, flip0, twist0, frtobr0, urftodlf0, urtoul0, ubtodf0, parity0, 6);
    }
  }
  return best;
}

// One cube, on all three axes: the two-phase search works on the U/D axis,
// so each rotation gives it an independent shot at a short solution, and
// the shortest of the three wins.
function solveCube(cube) {
  let best = null;
  let bestLen = 99;
  for (let ax = 0; ax < 3; ax++) {
    if (wallHit) break; // wall budget gone: keep the best solution so far
    const target = ax === 0 ? cube : rotateCube(cube, ax);
    if (!target) continue;
    const moves = solveOne(target);
    if (!moves) continue;
    const orig = ax === 0 ? moves : unrotateMoves(moves, ax);
    if (orig.length < bestLen) {
      best = orig;
      bestLen = orig.length;
      if (bestLen <= STOP_AT) break;
    }
  }
  return best;
}

// ---------------------------------------------------------------- entry point
const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

initTables();
for (const id of readdirSync(INPUT).sort()) {
  const cube = parseFacelets(readFileSync(join(INPUT, id, 'cube.txt'), 'utf8').trim());
  if (!cube) throw new Error(id + '/cube.txt names no cube');
  const moves = wallHit ? null : solveCube(cube); // past the wall: still write an (empty) solution.txt below
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), (moves ?? []).map(moveName).join(' ') + '\n');
}
