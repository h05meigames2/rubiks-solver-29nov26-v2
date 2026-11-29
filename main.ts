// A two-phase Rubik's Cube solver, written from scratch in this session.
//
// Method: Herbert Kociemba's two-phase algorithm. Phase 1 drives a scrambled
// cube into the subgroup <U, D, R2, F2, L2, B2> (corners untwisted, edges
// unflipped, slice edges in the slice); phase 2 finishes inside that subgroup.
// Both phases are IDA* searches guided by pattern-database pruning tables
// that this program builds itself at start-up by breadth-first search.
// The search is budgeted purely by counted nodes, never by the clock, so
// two runs on the same input produce byte-identical output.
//
// Budgeting: every cube first gets a quick first solution (at most 22 moves,
// as short as the search order finds), then the remaining node budget is
// spent looking for strictly shorter solutions, phase-1 depth by phase-1
// depth, with the phase-2 depth capped so the budget is spent enumerating
// phase-1 positions with cheap shallow phase-2 checks instead of burning it
// on deep phase-2 searches. A cube already solved in 14 moves or fewer is
// left alone: 14 is the smallest possible par, so that is already full marks.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ tuning
// Total search nodes shared by the whole set of 10 cubes (table building
// excluded). Unused nodes of one cube roll over to the later cubes.
const TOTAL_NODE_BUDGET = 90000000;
// In the improvement stage, phase 2 is never searched deeper than this:
// short solutions live at phase-1 depth 8..12 with a short phase 2.
const PHASE2_CAP = 14;
// Improvement stage starts at this phase-1 depth (smaller depths were
// already exhausted by the first-solution stage at a looser cap).
const IMPROVE_D1_MIN = 8;

// ------------------------------------------------------------------ moves
// Faces in Kociemba order. A move is face * 3 + power, power 0 = quarter
// turn clockwise, 1 = half turn, 2 = quarter turn counter-clockwise.
const FACES = 'URFDLB';
const MOVE_NAME = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
// Phase 2's moves only: U, U2, U', R2, F2, D, D2, D', L2, B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IS_P2_MOVE = new Uint8Array(18);
for (const m of MOVES2) IS_P2_MOVE[m] = 1;
// A quarter turn of any face flips corner parity; a half turn does not.
// For phase-2 moves: U, U', D, D' flip it, R2, F2, L2, B2 do not.
const P2_PARITY_FLIP = [1, 0, 1, 0, 0, 1, 0, 1, 0, 0];

// ------------------------------------------------------------------ cube
// Cubie model. Corners 0..7 = URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB.
// Edges 0..11 = UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR.
// cp[i] = which corner sits at position i, co[i] its twist (0..2);
// ep[i] = which edge sits at position i, eo[i] its flip (0..1).
// A quarter turn of face f sends the cubie at CP[f][i] to position i and
// adds CO[f][i] to its twist (edges: EP[f][i] and EO[f][i]).
const CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], // U
  [4, 1, 2, 0, 7, 5, 6, 3], // R
  [1, 5, 2, 3, 0, 4, 6, 7], // F
  [0, 1, 2, 3, 5, 6, 7, 4], // D
  [0, 2, 6, 3, 4, 1, 5, 7], // L
  [0, 1, 3, 7, 4, 5, 2, 6], // B
];
const CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], // U
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], // R
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], // F
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], // D
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], // L
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], // B
];
const EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

type CubeT = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
const identityCube = (): CubeT => ({
  cp: [0, 1, 2, 3, 4, 5, 6, 7],
  co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
});

function applyQuarter(c: CubeT, f: number): void {
  const cp = CP[f], co = CO[f], ep = EP[f], eo = EO[f];
  const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
  for (let i = 0; i < 8; i++) { ncp[i] = c.cp[cp[i]]; nco[i] = (c.co[cp[i]] + co[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = c.ep[ep[i]]; neo[i] = (c.eo[ep[i]] + eo[i]) % 2; }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
}

function applyMove(c: CubeT, m: number): void {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) applyQuarter(c, f);
}

function cornerParity(c: CubeT): number {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
}

// ------------------------------------------------------- facelets <-> cubies
// Facelet index = face * 9 + (row-major position 0..8), faces U, R, F, D, L, B.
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

function fromFacelets(s: string): CubeT | null {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  // Whole-cube rotations permute the centres: relabel colours so each
  // face's centre again names its own face, then decode as usual. (A
  // rotated cube is a valid state; without this the rotated copies used
  // by the multi-axis search were rejected and only the UD axis ran.)
  const relabel: Record<string, string> = {};
  for (let i = 0; i < 6; i++) relabel[s[9 * i + 4]] = FACES[i];
  s = s.split('').map((ch) => relabel[ch]).join('');
  const c = identityCube();
  const seenC = new Set<number>();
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
  const seenE = new Set<number>();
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

function toFacelets(c: CubeT): string {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

// ------------------------------------------------------------- combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
function cnk(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1);
  return Math.round(s);
}
// Lehmer code of a permutation of 0..n-1.
function permRank(a: number[]): number {
  let r = 0;
  const n = a.length;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    r = r * (n - i) + smaller;
  }
  return r;
}
function permUnrank(rank: number, n: number): number[] {
  const avail: number[] = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const out = new Array(n);
  for (let i = n; i >= 1; i--) {
    const f = FACT[i - 1];
    const q = (rank / f) | 0;
    rank -= q * f;
    out[n - i] = avail[q];
    avail.splice(q, 1);
  }
  return out;
}
// Rank of a k-subset: positions sorted ascending p[0..k-1] -> sum C(p[i], i+1).
function combRank(pos: number[]): number {
  let r = 0;
  for (let i = 0; i < pos.length; i++) r += cnk(pos[i], i + 1);
  return r;
}
function combUnrank(rank: number, k: number, n: number): number[] {
  const pos = new Array(k);
  let top = n - 1;
  for (let i = k - 1; i >= 0; i--) {
    let p = top;
    while (cnk(p, i + 1) > rank) p--;
    pos[i] = p;
    rank -= cnk(p, i + 1);
    top = p - 1;
  }
  return pos;
}
// Same rank, but counted from the far end of the positions: the combination
// that sits on the last k positions ranks 0. The slice coordinate uses
// this end, because the slice edges live on the last four positions when
// solved; every other subset coordinate uses the start, because its pieces
// live on the first positions when solved. Either way the solved state
// ranks 0, which the pruning tables need.
function combRankFromEnd(pos: number[], n: number): number {
  const k = pos.length;
  let r = 0;
  for (let i = 0; i < k; i++) r += cnk(n - 1 - pos[k - 1 - i], i + 1);
  return r;
}
function combUnrankFromEnd(rank: number, k: number, n: number): number[] {
  const rev = new Array(k);
  for (let i = k - 1; i >= 0; i--) {
    let r = n - 1;
    while (cnk(r, i + 1) > rank) r--;
    rev[i] = r;
    rank -= cnk(r, i + 1);
  }
  const pos = new Array(k);
  for (let i = 0; i < k; i++) pos[i] = n - 1 - rev[k - 1 - i];
  return pos;
}

// Coordinate of a contiguous piece range [lo..hi] inside a permutation
// array of length n: combination rank of their positions times k! plus the
// Lehmer rank of their order. E.g. corners 0..5 among 8 positions: 28*720.
function subsetCoord(perm: number[], lo: number, hi: number, n: number, fromEnd = false): number {
  const k = hi - lo + 1;
  const pos: number[] = [];
  const order: number[] = [];
  for (let i = 0; i < n; i++) {
    const p = perm[i];
    if (p >= lo && p <= hi) { pos.push(i); order.push(p - lo); }
  }
  const comb = fromEnd ? combRankFromEnd(pos, n) : combRank(pos);
  return comb * FACT[k] + permRank(order);
}
// Inverse: an array of length n holding the range pieces at their places
// and -1 elsewhere (used when merging two half-coordinates).
function subsetPlace(coord: number, lo: number, hi: number, n: number, fromEnd = false): number[] {
  const k = hi - lo + 1;
  const comb = (coord / FACT[k]) | 0;
  const pr = coord % FACT[k];
  const pos = fromEnd ? combUnrankFromEnd(comb, k, n) : combUnrank(comb, k, n);
  const order = permUnrank(pr, k);
  const out = new Array(n).fill(-1);
  for (let i = 0; i < k; i++) out[pos[i]] = lo + order[i];
  return out;
}
// Inverse that fills every position: range pieces as placed, all other
// pieces in increasing order on the remaining positions.
function subsetPlaceFull(coord: number, lo: number, hi: number, n: number, fromEnd = false): number[] {
  const out = subsetPlace(coord, lo, hi, n, fromEnd);
  const rest: number[] = [];
  for (let p = 0; p < n; p++) if (p < lo || p > hi) rest.push(p);
  let r = 0;
  for (let i = 0; i < n; i++) if (out[i] === -1) out[i] = rest[r++];
  return out;
}

// -------------------------------------------------------------- coordinates
const getTwist = (c: CubeT): number => {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + c.co[i];
  return v;
};
const getFlip = (c: CubeT): number => {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i];
  return v;
};
const getFRtoBR = (c: CubeT): number => subsetCoord(c.ep, 8, 11, 12, true); // 495 * 24, counted from the end
const getURFtoDLF = (c: CubeT): number => subsetCoord(c.cp, 0, 5, 8); // 28 * 720
const getURtoDF = (c: CubeT): number => subsetCoord(c.ep, 0, 5, 12); // 28 * 720, valid once the slice is solved
const getURtoUL = (c: CubeT): number => subsetCoord(c.ep, 0, 2, 12); // 220 * 6
const getUBtoDF = (c: CubeT): number => subsetCoord(c.ep, 3, 5, 12); // 220 * 6

function setTwist(c: CubeT, t: number): void {
  const id = identityCube();
  c.cp = id.cp; c.co = id.co; c.ep = id.ep; c.eo = id.eo;
  let parity = 0;
  for (let i = 6; i >= 0; i--) { c.co[i] = t % 3; parity += c.co[i]; t = (t / 3) | 0; }
  c.co[7] = (3 - (parity % 3)) % 3;
}
function setFlip(c: CubeT, f: number): void {
  const id = identityCube();
  c.cp = id.cp; c.co = id.co; c.ep = id.ep; c.eo = id.eo;
  let parity = 0;
  for (let i = 10; i >= 0; i--) { c.eo[i] = f % 2; parity += c.eo[i]; f = (f / 2) | 0; }
  c.eo[11] = parity % 2;
}
function setFRtoBR(c: CubeT, x: number): void {
  const id = identityCube();
  c.cp = id.cp; c.co = id.co; c.ep = subsetPlaceFull(x, 8, 11, 12, true); c.eo = id.eo;
}
function setURFtoDLF(c: CubeT, x: number): void {
  const id = identityCube();
  c.cp = subsetPlaceFull(x, 0, 5, 8); c.co = id.co; c.ep = id.ep; c.eo = id.eo;
}
function setURtoDF(c: CubeT, x: number): void {
  const id = identityCube();
  c.cp = id.cp; c.co = id.co; c.ep = subsetPlaceFull(x, 0, 5, 12); c.eo = id.eo;
}
function setURtoUL(c: CubeT, x: number): void {
  const id = identityCube();
  c.cp = id.cp; c.co = id.co; c.ep = subsetPlaceFull(x, 0, 2, 12); c.eo = id.eo;
}
function setUBtoDF(c: CubeT, x: number): void {
  const id = identityCube();
  c.cp = id.cp; c.co = id.co; c.ep = subsetPlaceFull(x, 3, 5, 12); c.eo = id.eo;
}

// ------------------------------------------------------------------- tables
// All tables are built once at start-up by this program itself.
// Sizes: twist 2187, flip 2048, FRtoBR 11880, URFtoDLF 20160, URtoDF 20160,
// URtoUL 1320, UBtoDF 1320. Pruning tables: flip+slice 2048*495,
// twist+slice 2187*495, corner+slice+parity and edge+slice+parity
// 20160*24*2 each. Move tables hold, for every coordinate value and every
// move, the coordinate after that move.

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRTOBR = 11880;
const N_SLICE = 495;
const N_URFTODLF = 20160;
const N_URTODF = 20160;
const N_URTOUL = 1320;
const N_UBTODF = 1320;

let twistMove: Uint16Array;
let flipMove: Uint16Array;
let frtobrMove: Uint16Array;
let urftodlfMove: Uint16Array; // 18 moves
let urftodlfMove2: Uint16Array; // the 10 phase-2 moves
let urtodfMove2: Uint16Array; // the 10 phase-2 moves
let urtoulMove: Uint16Array;
let ubtodfMove: Uint16Array;
let sliceMove: Uint16Array; // slice coordinate (495) under the 18 moves
let slice2Move: Uint16Array; // slice-edge permutation (24) under the 10 phase-2 moves
let flipSlicePrune: Uint8Array;
let twistSlicePrune: Uint8Array;
let cornerSlicePrune: Uint8Array;
let edgeSlicePrune: Uint8Array;
let mergeURtoDF: Int32Array; // [336][336] -> URtoDF coord, or -1

// Move table over all 18 moves: for each coordinate value, reset the cube
// to that coordinate, then turn each face once, twice, three times,
// recording the coordinate after each turn.
function buildMoveTable18(size: number, setFn: (c: CubeT, v: number) => void, getFn: (c: CubeT) => number): Uint16Array {
  const table = new Uint16Array(size * 18);
  const c = identityCube();
  for (let i = 0; i < size; i++) {
    for (let f = 0; f < 6; f++) {
      setFn(c, i);
      for (let k = 0; k < 3; k++) {
        applyQuarter(c, f);
        table[i * 18 + f * 3 + k] = getFn(c);
      }
    }
  }
  return table;
}

// Move table over a given move list: reset, apply the move, record.
function buildMoveTableMoves(size: number, setFn: (c: CubeT, v: number) => void, getFn: (c: CubeT) => number, moves: number[]): Uint16Array {
  const table = new Uint16Array(size * moves.length);
  const c = identityCube();
  for (let i = 0; i < size; i++) {
    for (let mi = 0; mi < moves.length; mi++) {
      setFn(c, i);
      applyMove(c, moves[mi]);
      table[i * moves.length + mi] = getFn(c);
    }
  }
  return table;
}

// Breadth-first pruning table: dist[0] = 0, dist[j] = 1 + min dist[i]
// over moves i -> j. `step(i, mi)` gives the neighbour of i under move mi.
function bfsPrune(size: number, nMoves: number, step: (i: number, mi: number) => number): Uint8Array {
  const dist = new Uint8Array(size).fill(255);
  dist[0] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    for (let mi = 0; mi < nMoves; mi++) {
      const nxt = step(cur, mi);
      if (dist[nxt] === 255) { dist[nxt] = d; queue[tail++] = nxt; }
    }
  }
  for (let i = 0; i < size; i++) if (dist[i] === 255) throw new Error('pruning table has an unreachable state');
  return dist;
}

function buildTables(): void {
  twistMove = buildMoveTable18(N_TWIST, setTwist, getTwist);
  flipMove = buildMoveTable18(N_FLIP, setFlip, getFlip);
  frtobrMove = buildMoveTable18(N_FRTOBR, setFRtoBR, getFRtoBR);
  urftodlfMove = buildMoveTable18(N_URFTODLF, setURFtoDLF, getURFtoDLF);
  urtoulMove = buildMoveTable18(N_URTOUL, setURtoUL, getURtoUL);
  ubtodfMove = buildMoveTable18(N_UBTODF, setUBtoDF, getUBtoDF);
  urtodfMove2 = buildMoveTableMoves(N_URTODF, setURtoDF, getURtoDF, MOVES2);

  // Phase-2 columns of the URFtoDLF table.
  urftodlfMove2 = new Uint16Array(N_URFTODLF * 10);
  for (let i = 0; i < N_URFTODLF; i++) {
    for (let mi = 0; mi < 10; mi++) urftodlfMove2[i * 10 + mi] = urftodlfMove[i * 18 + MOVES2[mi]];
  }
  // Slice coordinate (which positions the slice edges occupy) under a move:
  // take a FRtoBR value with permutation 0 and read back its slice part.
  sliceMove = new Uint16Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    for (let m = 0; m < 18; m++) sliceMove[s * 18 + m] = (frtobrMove[s * 24 * 18 + m] / 24) | 0;
  }
  // Slice-edge permutation (24) under the phase-2 moves: FRtoBR value with
  // slice part 0, read back its permutation part.
  slice2Move = new Uint16Array(24 * 10);
  for (let s = 0; s < 24; s++) {
    for (let mi = 0; mi < 10; mi++) slice2Move[s * 10 + mi] = frtobrMove[s * 18 + MOVES2[mi]] % 24;
  }
  // Merge the two half edge coordinates into the phase-2 edge coordinate.
  // At a phase-1 leaf the pieces 0..2 and 3..5 sit on UD positions, so their
  // coordinates are below 336 each (28 combinations of 8 positions times 6
  // permutations is not the bound; the bound is what the combination rank
  // over 8 positions gives: positions among the first 8 only).
  mergeURtoDF = new Int32Array(336 * 336);
  {
    const a = identityCube();
    const b = identityCube();
    for (let x = 0; x < 336; x++) {
      const pa = subsetPlace(x, 0, 2, 12);
      for (let y = 0; y < 336; y++) {
        const pb = subsetPlace(y, 3, 5, 12);
        const ep = new Array(12).fill(-1);
        let bad = false;
        for (let i = 0; i < 12; i++) {
          if (pa[i] !== -1) ep[i] = pa[i];
          if (pb[i] !== -1) {
            if (ep[i] !== -1) { bad = true; break; }
            ep[i] = pb[i];
          }
        }
        mergeURtoDF[x * 336 + y] = bad ? -1 : subsetCoord(ep, 0, 5, 12);
      }
    }
    void a; void b;
  }
  // Phase-1 pruning: flip+slice and twist+slice.
  flipSlicePrune = bfsPrune(N_FLIP * N_SLICE, 18, (i, m) => {
    const flip = (i / N_SLICE) | 0;
    const slice = i % N_SLICE;
    return flipMove[flip * 18 + m] * N_SLICE + sliceMove[slice * 18 + m];
  });
  twistSlicePrune = bfsPrune(N_TWIST * N_SLICE, 18, (i, m) => {
    const twist = (i / N_SLICE) | 0;
    const slice = i % N_SLICE;
    return twistMove[twist * 18 + m] * N_SLICE + sliceMove[slice * 18 + m];
  });
  // Phase-2 pruning: corner+slice+parity and edge+slice+parity.
  cornerSlicePrune = bfsPrune(N_URFTODLF * 24 * 2, 10, (i, mi) => {
    const parity = i % 2;
    const rest = (i / 2) | 0;
    const slice2 = rest % 24;
    const urf = (rest / 24) | 0;
    return (urftodlfMove2[urf * 10 + mi] * 24 + slice2Move[slice2 * 10 + mi]) * 2 + (parity ^ P2_PARITY_FLIP[mi]);
  });
  edgeSlicePrune = bfsPrune(N_URTODF * 24 * 2, 10, (i, mi) => {
    const parity = i % 2;
    const rest = (i / 2) | 0;
    const slice2 = rest % 24;
    const urtodf = (rest / 24) | 0;
    return (urtodfMove2[urtodf * 10 + mi] * 24 + slice2Move[slice2 * 10 + mi]) * 2 + (parity ^ P2_PARITY_FLIP[mi]);
  });
}

// ------------------------------------------------------------------- search
// Node-counted IDA* over the two phases. Candidate moves are tried in
// order of increasing heuristic (ties: lower move number), which finds the
// first solution quickly and, under a node cap, tries the most promising
// phase-1 positions first. Candidate lists live in per-depth slots so the
// recursion never allocates while searching.

const pathArr = new Int8Array(32);
// Phase-1 candidate slots, per search depth: the move, its heuristic, and
// the child coordinates after that move, so the apply loop never recomputes
// them. C1I holds the slot indices sorted by (heuristic, move).
const C1H = new Int8Array(64 * 18);
const C1M = new Int8Array(64 * 18);
const C1F = new Int32Array(64 * 18);
const C1T = new Int32Array(64 * 18);
const C1S = new Int32Array(64 * 18);
const C1I = new Int8Array(64 * 18);
// Phase-2 candidate slots, per search depth: the move index into MOVES2,
// its heuristic, and the child coordinates after that move.
const C2H = new Int8Array(64 * 10);
const C2M = new Int8Array(64 * 10);
const C2U = new Int32Array(64 * 10);
const C2C = new Int32Array(64 * 10);
const C2S = new Int32Array(64 * 10);
const C2P = new Int8Array(64 * 10);
const C2I = new Int8Array(64 * 10);

let spent = 0;
let limit = 0;
let stopSearch = false;
let firstOnly = true;
let orderCandidates = true;
let dbgP1 = 0;
let dbgP2 = 0;
let dbgLeaves = 0;
let bestMoves: number[] | null = null;
let bestLen = 23;
let firstD1 = 0;
let cubeSpent = 0;

const h1 = (flip: number, twist: number, slice: number): number => {
  const a = flipSlicePrune[flip * N_SLICE + slice];
  const b = twistSlicePrune[twist * N_SLICE + slice];
  return a > b ? a : b;
};
const h2 = (urtodf: number, urf: number, slice2: number, parity: number): number => {
  const a = edgeSlicePrune[(urtodf * 24 + slice2) * 2 + parity];
  const b = cornerSlicePrune[(urf * 24 + slice2) * 2 + parity];
  return a > b ? a : b;
};

// Phase 2: finish inside the subgroup. Searches for a solution of exactly
// `togo` moves (shorter ones are tried at smaller depths by the caller).
function dfs2(depth: number, togo: number, urtodf: number, urf: number, slice2: number, parity: number, lastFace: number): boolean {
  dbgP2++;
  if (++spent > limit) { stopSearch = true; return false; }
  if (togo === 0) return urtodf === 0 && urf === 0 && slice2 === 0 && parity === 0;
  if (h2(urtodf, urf, slice2, parity) > togo) return false;
  const base = depth * 10;
  let nc = 0;
  for (let mi = 0; mi < 10; mi++) {
    const m = MOVES2[mi];
    const face = (m / 3) | 0;
    if (lastFace !== 6 && (face === lastFace || face === lastFace - 3)) continue;
    const nu = urtodfMove2[urtodf * 10 + mi];
    const ncf = urftodlfMove2[urf * 10 + mi];
    const ns = slice2Move[slice2 * 10 + mi];
    const np = parity ^ P2_PARITY_FLIP[mi];
    const hh = h2(nu, ncf, ns, np);
    if (hh > togo - 1) continue;
    C2H[base + nc] = hh;
    C2M[base + nc] = mi;
    C2U[base + nc] = nu;
    C2C[base + nc] = ncf;
    C2S[base + nc] = ns;
    C2P[base + nc] = np;
    C2I[base + nc] = nc;
    nc++;
  }
  for (let a = 1; a < nc; a++) {
    const ix = C2I[base + a];
    const hm = C2H[base + ix], mm = C2M[base + ix];
    let b = a - 1;
    while (b >= 0 && (C2H[base + C2I[base + b]] > hm || (C2H[base + C2I[base + b]] === hm && C2M[base + C2I[base + b]] > mm))) {
      C2I[base + b + 1] = C2I[base + b]; b--;
    }
    C2I[base + b + 1] = ix;
  }
  for (let k = 0; k < nc; k++) {
    const s = base + C2I[base + k];
    const m = MOVES2[C2M[s]];
    pathArr[depth] = m;
    if (dfs2(depth + 1, togo - 1, C2U[s], C2C[s], C2S[s], C2P[s], (m / 3) | 0)) return true;
    if (stopSearch) return false;
  }
  return false;
}

// Called at every phase-1 solution: try phase-2 depths from the heuristic
// minimum up to the cap, keeping the shortest total found.
function tryPhase2(d1: number, urf: number, frtobr: number, parity: number, urtoul: number, ubtodf: number): void {
  const urtodf = mergeURtoDF[urtoul * 336 + ubtodf];
  if (urtodf < 0) return;
  const slice2 = frtobr % 24;
  const lastFace = d1 === 0 ? 6 : (pathArr[d1 - 1] / 3) | 0;
  const d2min = h2(urtodf, urf, slice2, parity);
  const cap = firstOnly ? 22 - d1 : Math.min(bestLen - 1 - d1, PHASE2_CAP);
  for (let d2 = d2min; d2 <= cap; d2++) {
    if (dfs2(d1, d2, urtodf, urf, slice2, parity, lastFace)) {
      bestMoves = Array.from(pathArr.subarray(0, d1 + d2));
      bestLen = d1 + d2;
      if (firstOnly) stopSearch = true;
      return;
    }
    if (stopSearch) return;
  }
}

// Phase 1: enumerate phase-1 solutions of exactly `togo` more moves.
// Only flip/twist/slice travel down the search; the phase-2 coordinates
// are recovered at a leaf by replaying the path from the cube's start
// coordinates (kept in the g* globals), which is far cheaper than
// tracking four more coordinates at every node for the few leaves.
let gUrf0 = 0;
let gFrtoBr0 = 0;
let gParity0 = 0;
let gUrtoul0 = 0;
let gUbtodf0 = 0;
function dfs1(depth: number, togo: number, flip: number, twist: number, slice: number, lastFace: number): void {
  dbgP1++;
  if (++spent > limit) { stopSearch = true; return; }
  if (togo === 0) {
    dbgLeaves++;
    if (h1(flip, twist, slice) === 0 && (depth === 0 || !IS_P2_MOVE[pathArr[depth - 1]])) {
      let urf = gUrf0, frtobr = gFrtoBr0, parity = gParity0, urtoul = gUrtoul0, ubtodf = gUbtodf0;
      for (let i = 0; i < depth; i++) {
        const m = pathArr[i];
        urf = urftodlfMove[urf * 18 + m];
        frtobr = frtobrMove[frtobr * 18 + m];
        parity ^= (m % 3) === 1 ? 0 : 1;
        urtoul = urtoulMove[urtoul * 18 + m];
        ubtodf = ubtodfMove[ubtodf * 18 + m];
      }
      tryPhase2(depth, urf, frtobr, parity, urtoul, ubtodf);
    }
    return;
  }
  if (h1(flip, twist, slice) > togo) return;
  const base = depth * 18;
  let nc = 0;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (lastFace !== 6 && (face === lastFace || face === lastFace - 3)) continue;
    const nf = flipMove[flip * 18 + m];
    const nt = twistMove[twist * 18 + m];
    const ns = sliceMove[slice * 18 + m];
    const hh = h1(nf, nt, ns);
    if (hh > togo - 1) continue;
    C1H[base + nc] = hh;
    C1M[base + nc] = m;
    C1F[base + nc] = nf;
    C1T[base + nc] = nt;
    C1S[base + nc] = ns;
    C1I[base + nc] = nc;
    nc++;
  }
  for (let a = 1; a < nc; a++) {
    const ix = C1I[base + a];
    const hm = C1H[base + ix], mm = C1M[base + ix];
    let b = a - 1;
    while (b >= 0 && (C1H[base + C1I[base + b]] > hm || (C1H[base + C1I[base + b]] === hm && C1M[base + C1I[base + b]] > mm))) {
      C1I[base + b + 1] = C1I[base + b]; b--;
    }
    C1I[base + b + 1] = ix;
  }
  for (let k = 0; k < nc; k++) {
    const s = base + C1I[base + k];
    const m = C1M[s];
    pathArr[depth] = m;
    dfs1(depth + 1, togo - 1, C1F[s], C1T[s], C1S[s], (m / 3) | 0);
    if (stopSearch) return;
  }
}

function solveCube(cube: CubeT, cubeBudget: number): number[] | null {
  const flip0 = getFlip(cube);
  const twist0 = getTwist(cube);
  const frtobr0 = getFRtoBR(cube);
  const slice0 = (frtobr0 / 24) | 0;
  gUrf0 = getURFtoDLF(cube);
  gFrtoBr0 = frtobr0;
  gParity0 = cornerParity(cube);
  gUrtoul0 = getURtoUL(cube);
  gUbtodf0 = getUBtoDF(cube);
  bestMoves = null;
  bestLen = 23;
  firstD1 = 0;
  spent = 0;
  dbgP1 = 0;
  dbgP2 = 0;
  dbgLeaves = 0;
  // Stage 1: first solution of at most 22 moves. The node limit here is
  // effectively unbounded: a first solution must always be produced.
  firstOnly = true;
  limit = 1000000000;
  stopSearch = false;
  for (let d1 = 0; d1 <= 12 && !stopSearch; d1++) {
    dfs1(0, d1, flip0, twist0, slice0, 6);
    if (bestMoves !== null) { firstD1 = d1; break; }
  }
  // Stage 2: spend the cube's remaining budget looking for shorter
  // solutions, phase-1 depth by phase-1 depth from the depth where the
  // first solution was found (smaller depths were already exhausted at a
  // looser cap in stage 1, so they cannot improve on it).
  const stage1Len = bestLen;
  const stage1Spent = spent;
  if (bestMoves !== null && bestLen > 14) {
    firstOnly = false;
    limit = spent + Math.max(0, cubeBudget - spent);
    stopSearch = false;
    for (let d1 = firstD1; d1 <= 12 && !stopSearch && bestLen > 14; d1++) {
      if (d1 >= bestLen) continue;
      dfs1(0, d1, flip0, twist0, slice0, 6);
    }
  }
  cubeSpent = spent;
  if (process.env.SOLVER_DEBUG) console.error(`cube stage1 len=${stage1Len} nodes=${stage1Spent} firstD1=${firstD1} -> best len=${bestLen} nodes=${spent} budget=${cubeBudget} p1=${dbgP1} p2=${dbgP2} leaves=${dbgLeaves}`);
  return bestMoves;
}

// -------------------------------------------------------------------- driver
// Whole-cube rotations, for searching the two-phase algorithm under each
// of the three phase-1 axes. A rotation is a signed permutation of the 3D
// coordinates; a facelet's 3D position follows from its face, row and
// column in the net, and back again. Rotating the facelets of a solved
// cube leaves it solved; a solution of the rotated cube maps back to a
// solution of the original by sending each move's face through the
// inverse rotation (a proper rotation keeps a turn's direction).
// A facelet is a 3D position on the cube's surface plus its outward
// normal: the position alone is ambiguous (a corner sits on three faces).
const FACE_NORMAL: [number, number, number][] = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function faceletPos(f: number, r: number, c: number): [number, number, number, number, number, number] {
  const n = FACE_NORMAL[f];
  switch (f) {
    case 0: return [c - 1, 1, r - 1, n[0], n[1], n[2]]; // U
    case 1: return [1, 1 - r, 1 - c, n[0], n[1], n[2]]; // R
    case 2: return [c - 1, 1 - r, 1, n[0], n[1], n[2]]; // F
    case 3: return [c - 1, -1, 1 - r, n[0], n[1], n[2]]; // D
    case 4: return [-1, 1 - r, c - 1, n[0], n[1], n[2]]; // L
    default: return [1 - c, 1 - r, -1, n[0], n[1], n[2]]; // B
  }
}
// The facelet index for a position with a given outward normal: the face
// comes from the normal, the row/column from the position within it.
function posToFacelet(x: number, y: number, z: number, nx: number, ny: number, nz: number): number {
  if (ny === 1) return (z + 1) * 3 + (x + 1); // U
  if (ny === -1) return 27 + (1 - z) * 3 + (x + 1); // D
  if (nz === 1) return 18 + (1 - y) * 3 + (x + 1); // F
  if (nz === -1) return 45 + (1 - y) * 3 + (1 - x); // B
  if (nx === 1) return 9 + (1 - y) * 3 + (1 - z); // R
  return 36 + (1 - y) * 3 + (z + 1); // L
}
type Rot = (x: number, y: number, z: number) => [number, number, number];
const ROT_ID: Rot = (x, y, z) => [x, y, z];
const ROT_RL: Rot = (x, y, z) => [-y, x, z]; // R axis -> U axis
const ROT_RL_INV: Rot = (x, y, z) => [y, -x, z];
const ROT_FB: Rot = (x, y, z) => [x, z, -y]; // F axis -> U axis
const ROT_FB_INV: Rot = (x, y, z) => [x, -z, y];
function rotateFacelets(s: string, rot: Rot): string {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const f = (i / 9) | 0;
    const r = ((i % 9) / 3) | 0;
    const c = i % 3;
    const [x, y, z, nx, ny, nz] = faceletPos(f, r, c);
    const [x2, y2, z2] = rot(x, y, z);
    const [nx2, ny2, nz2] = rot(nx, ny, nz);
    out[posToFacelet(x2, y2, z2, nx2, ny2, nz2)] = s[i];
  }
  return out.join('');
}
function faceMapFor(inv: Rot): number[] {
  const map = new Array(6);
  for (let f = 0; f < 6; f++) {
    const [nx, ny, nz] = inv(FACE_NORMAL[f][0], FACE_NORMAL[f][1], FACE_NORMAL[f][2]);
    map[f] = FACE_NORMAL.findIndex((n) => n[0] === nx && n[1] === ny && n[2] === nz);
  }
  return map;
}
const AXES = [
  { name: 'UD', rot: ROT_ID, faceMap: [0, 1, 2, 3, 4, 5] },
  { name: 'RL', rot: ROT_RL, faceMap: faceMapFor(ROT_RL_INV) },
  { name: 'FB', rot: ROT_FB, faceMap: faceMapFor(ROT_FB_INV) },
];

// Solve one cube under each phase-1 axis, keeping the shortest solution.
// The cube's node budget is shared across the axes: each axis gets an
// equal share of what is left, and unspent nodes roll to the next axis.
function solveWithAxes(s: string, cubeBudget: number): number[] | null {
  let best: number[] | null = null;
  let bestLen = 23;
  let remainingBudget = cubeBudget;
  let axesLeft = AXES.length;
  let totalSpent = 0;
  for (const ax of AXES) {
    if (bestLen <= 14) break;
    const share = Math.floor(remainingBudget / axesLeft);
    const s2 = ax.name === 'UD' ? s : rotateFacelets(s, ax.rot);
    const cube2 = fromFacelets(s2);
    if (cube2 === null) { axesLeft--; continue; }
    const moves2 = solveCube(cube2, share);
    totalSpent += cubeSpent;
    remainingBudget -= cubeSpent;
    axesLeft--;
    if (moves2 !== null && moves2.length < bestLen) {
      best = moves2.map((m) => ax.faceMap[(m / 3) | 0] * 3 + (m % 3));
      bestLen = moves2.length;
      if (process.env.SOLVER_DEBUG) console.error(`  axis ${ax.name} -> len ${bestLen}`);
    }
  }
  cubeSpent = totalSpent;
  return best;
}

function solvedBy(cube: CubeT, moves: number[]): boolean {
  const c: CubeT = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
  for (const m of moves) applyMove(c, m);
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

buildTables();
if (process.env.SOLVER_SELFTEST) {
  const fail = (msg: string): never => { console.error('SELFTEST FAIL: ' + msg); process.exit(1); };
  // coord round-trips
  const chk = (name: string, size: number, setFn: (c: CubeT, v: number) => void, getFn: (c: CubeT) => number): void => {
    const c = identityCube();
    for (let i = 0; i < size; i += 1) { setFn(c, i); if (getFn(c) !== i) fail(`${name} round-trip ${i} -> ${getFn(c)}`); }
    console.error(`${name} round-trip ok (${size})`);
  };
  chk('twist', N_TWIST, setTwist, getTwist);
  chk('flip', N_FLIP, setFlip, getFlip);
  chk('frtobr', N_FRTOBR, setFRtoBR, getFRtoBR);
  chk('urftodlf', N_URFTODLF, setURFtoDLF, getURFtoDLF);
  chk('urtodf', N_URTODF, setURtoDF, getURtoDF);
  chk('urtoul', N_URTOUL, setURtoUL, getURtoUL);
  chk('ubtodf', N_UBTODF, setUBtoDF, getUBtoDF);
  // move-table consistency vs the cubie model
  const cubes: CubeT[] = [identityCube()];
  {
    const c = identityCube();
    const seq = [0, 4, 7, 11, 16, 2, 9, 13];
    for (const m of seq) { applyMove(c, m); cubes.push({ cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() }); }
  }
  const pairs: [string, (c: CubeT) => number, Uint16Array, number][] = [
    ['twist', getTwist, twistMove, 18], ['flip', getFlip, flipMove, 18],
    ['frtobr', getFRtoBR, frtobrMove, 18], ['urftodlf', getURFtoDLF, urftodlfMove, 18],
    ['urtoul', getURtoUL, urtoulMove, 18], ['ubtodf', getUBtoDF, ubtodfMove, 18],
  ];
  for (const [name, getFn, table, nm] of pairs) {
    for (const base of cubes) {
      const v0 = getFn(base);
      for (let m = 0; m < nm; m++) {
        const c = { cp: base.cp.slice(), co: base.co.slice(), ep: base.ep.slice(), eo: base.eo.slice() };
        applyMove(c, m);
        const expect = getFn(c);
        const got = table[v0 * nm + m];
        if (got !== expect) fail(`${name} move table: coord ${v0} move ${m} -> ${got}, cubie says ${expect}`);
      }
    }
    console.error(`${name} move table ok`);
  }
  // phase-2 move table for URtoDF (only valid on phase-1 states): use a
  // cube that is already in the subgroup.
  {
    const c = identityCube();
    for (const m of [0, 4, 7, 9, 13, 16]) applyMove(c, m);
    // that cube is not necessarily in the subgroup; instead take a solved
    // cube and apply only phase-2 moves
    const d = identityCube();
    for (const m of [0, 1, 4, 9, 10, 16]) applyMove(d, m);
    if (getFlip(d) !== 0 || getTwist(d) !== 0 || (getFRtoBR(d) / 24 | 0) !== 0) fail('test cube not in subgroup');
    const v0 = getURtoDF(d);
    for (let mi = 0; mi < 10; mi++) {
      const e = { cp: d.cp.slice(), co: d.co.slice(), ep: d.ep.slice(), eo: d.eo.slice() };
      applyMove(e, MOVES2[mi]);
      if (urtodfMove2[v0 * 10 + mi] !== getURtoDF(e)) fail('urtodfMove2 mismatch');
    }
    console.error('urtodfMove2 ok');
  }
  // pruning sanity: solved state distance 0, one move away <= 1
  if (flipSlicePrune[0] !== 0 || twistSlicePrune[0] !== 0) fail('prune[0] != 0');
  {
    const c = identityCube();
    applyMove(c, 3); // R
    const d1 = h1(getFlip(c), getTwist(c), (getFRtoBR(c) / 24) | 0);
    if (d1 !== 1) fail('h1 after one move = ' + d1);
    console.error('pruning sanity ok');
  }
  // facelet round-trip on practice inputs
  for (const id of ['i001', 'i002', 'i003', 'i004', 'i005', 'i006', 'i007', 'i008', 'i009', 'i010']) {
    const s = readFileSync(`/home/hatch/workspace/makefun/rubiks-cube-solver-01-run-20261129-kit/practice/input/${id}/cube.txt`, 'utf8').trim();
    const c = fromFacelets(s);
    if (!c) fail('fromFacelets null for ' + id);
    if (toFacelets(c) !== s) fail('round-trip mismatch ' + id);
  }
  console.error('facelet round-trip ok');
  // merge table: for a phase-1 state, merged URtoDF must equal direct coord
  {
    const c = identityCube();
    for (const m of [0, 3, 6, 9, 12, 15, 1, 4]) applyMove(c, m); // arbitrary scramble, not subgroup
    // build a genuine phase-1 state: apply moves then solve phase 1 with a tiny search? Instead verify merge on all
    // (x,y) pairs that arise from subgroup states: take subgroup cubes from phase-2 moves only
    const d = identityCube();
    for (const m of [0, 4, 9, 13, 2, 7, 11, 16]) applyMove(d, m);
    if (getFlip(d) !== 0 || getTwist(d) !== 0 || (getFRtoBR(d) / 24 | 0) !== 0) fail('merge test cube not in subgroup');
    const merged = mergeURtoDF[getURtoUL(d) * 336 + getUBtoDF(d)];
    if (merged !== getURtoDF(d)) fail(`merge ${merged} != direct ${getURtoDF(d)}`);
    console.error('merge ok');
  }
  // rotations: a rotated solved cube is a different string (its centres
  // permute), but it must still decode to the identity cube; rotating by
  // an axis and back by its inverse restores the string.
  {
    const solved = 'UUUUUUUUURRRRRRRRRFFFFFFFFFDDDDDDDDDLLLLLLLLLBBBBBBBBB';
    for (const ax of AXES) {
      const rc = fromFacelets(rotateFacelets(solved, ax.rot));
      if (rc === null || !solvedBy(rc, [])) fail('rotation of solved cube not solved for ' + ax.name);
    }
    const invs: Record<string, Rot> = { UD: ROT_ID, RL: ROT_RL_INV, FB: ROT_FB_INV };
    for (const id of ['i001', 'i005', 'i010']) {
      const s = readFileSync(`/home/hatch/workspace/makefun/rubiks-cube-solver-01-run-20261129-kit/practice/input/${id}/cube.txt`, 'utf8').trim();
      for (const ax of AXES) {
        if (rotateFacelets(rotateFacelets(s, ax.rot), invs[ax.name]) !== s) fail('rotation round-trip failed ' + id + ' ' + ax.name);
      }
    }
    console.error('rotations ok');
  }
  console.error('SELFTEST ALL OK');
  process.exit(0);
}
const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const IDS = readdirSync(IN_DIR).sort();
let pool = TOTAL_NODE_BUDGET;
let remaining = IDS.length;
for (const id of IDS) {
  const text = readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(text);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const share = Math.floor(pool / remaining);
  const moves = solveWithAxes(text, share);
  pool -= cubeSpent;
  remaining--;
  const ok = moves !== null && solvedBy(cube, moves);
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), ok ? (moves as number[]).map(MOVE_NAME).join(' ') + '\n' : '\n');
}
