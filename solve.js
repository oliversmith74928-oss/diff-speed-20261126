// Faster drop-in for makefun-diff 1.0.0 (make.fun's own line diff).
//
// Same patch, same edit script: lines cut after every '\n' only, common prefix
// then common suffix kept, then Myers's greedy search keeping on each diagonal
// the furthest-reaching path, deletion preferred over insertion on ties, no
// edge-diagonal pruning, every snake followed to the end, first path to reach
// both ends wins. The patch format (header, hunks, 3 lines of context, runs of
// changes with deletions before insertions, '%' after a line with no newline)
// is reproduced exactly.
//
// Speed comes from representation and from a provably exact restriction of the
// search, not a different algorithm:
//  - each distinct line is hashed once to an integer id (Myers and the snakes
//    compare ints, not strings);
//  - a cheap greedy alignment first produces a valid script, hence an upper
//    bound U on the edit distance (forced moves for lines that never occur
//    again in the other text, then a nearest resync whose following run is at
//    least 2 lines); U is >= the true distance on every input, because the
//    greedy alignment is a real script;
//  - the search is then restricted to the diamond |k| <= d and |K - k| <= U - d
//    (K the final diagonal): any path of length <= U stays inside it, and the
//    true optimum is <= U, so the first path the restricted search finds is
//    the same first path the unrestricted search finds, with the same
//    tie-break. If the bound ever failed, the search is retried unrestricted;
//  - V is one flat Int32Array, row d starting at d*(d+3) so the two guard
//    slots around every row read 0 and no per-step bounds test is needed, and
//    the id arrays carry a sentinel past each middle region's end so the snake
//    needs no bounds test either; the script is recovered by backtracking the
//    stored rows. No per-step objects, no per-line string building during the
//    search; the patch is built with one array join.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** Row d of V starts here: row d holds diagonals -d..d, with guard slots around it. */
function rowStart(d) { return d * (d + 3); }

/** Reusable LCS rows for segmentDistance (single-threaded use only). */
let segPrev = new Int32Array(64);
let segCur = new Int32Array(64);

/**
 * The exact edit distance (insertions + deletions) of the small region
 * a[i1..i2) into b[j1..j2), as N + M - 2 * LCS.
 */
function segmentDistance(a, b, i1, i2, j1, j2) {
  const N = i2 - i1;
  const M = j2 - j1;
  if (N === 0) return M;
  if (M === 0) return N;
  if (segPrev.length < M + 1) {
    segPrev = new Int32Array(M + 1);
    segCur = new Int32Array(M + 1);
  }
  segPrev.fill(0, 0, M + 1);
  for (let x = 0; x < N; x++) {
    const av = a[i1 + x];
    segCur[0] = 0;
    for (let y = 0; y < M; y++) {
      segCur[y + 1] = av === b[j1 + y] ? segPrev[y] + 1 : (segPrev[y + 1] > segCur[y] ? segPrev[y + 1] : segCur[y]);
    }
    const t = segPrev;
    segPrev = segCur;
    segCur = t;
  }
  return N + M - 2 * segPrev[M];
}

/**
 * A valid script's length, hence an upper bound on the edit distance, for the
 * middle region a[a0..a1) into b[b0..b1). lastNew[id] is the last position of
 * that line in b[b0..b1) (-1 when absent), lastOld the same for a.
 *
 * The walk is greedy (forced moves for lines that never occur again in the
 * other text, then a nearest resync whose following run is at least 2 lines),
 * but the bound is tightened gap by gap: between two runs of kept lines the
 * walk's cost is replaced by the gap's exact distance, which can only lower
 * the total. The concatenation (kept runs, exact gap scripts) is itself a
 * valid script, so the total stays an upper bound on the true distance.
 */
function heuristicBound(a, b, a0, a1, b0, b1, lastNew, lastOld) {
  const L = 64;
  const TH = 2;
  const RCAP = 6;
  let i = a0;
  let j = b0;
  let U = 0;
  let gi = -1;
  let gj = -1;
  let gcost = 0;
  const runLen = (x, y) => {
    let r = 0;
    while (r < RCAP && x + r < a1 && y + r < b1 && a[x + r] === b[y + r]) r++;
    return r;
  };
  while (i < a1 && j < b1) {
    if (a[i] === b[j]) {
      if (gi >= 0) {
        const N = i - gi;
        const M = j - gj;
        U += (N <= 32 && M <= 32) ? segmentDistance(a, b, gi, i, gj, j) : gcost;
        gi = -1;
        gj = -1;
        gcost = 0;
      }
      i++;
      j++;
      continue;
    }
    if (gi < 0) { gi = i; gj = j; }
    if (lastNew[a[i]] < j) { i++; gcost++; continue; } // a[i] never comes back: must delete
    if (lastOld[b[j]] < i) { j++; gcost++; continue; } // b[j] never comes back: must insert
    let bestD = -1;
    let bestI = -1;
    for (let t = 1; t <= L && i + t < a1; t++) {
      if (a[i + t] === b[j] && runLen(i + t, j) >= TH) { bestD = t; break; }
    }
    for (let s = 1; s <= L && j + s < b1; s++) {
      if (b[j + s] === a[i] && runLen(i, j + s) >= TH) { bestI = s; break; }
    }
    if (bestD < 0 && bestI < 0) { i++; j++; gcost += 2; }
    else if (bestI < 0 || (bestD >= 0 && bestD <= bestI)) { i += bestD; gcost += bestD; }
    else { j += bestI; gcost += bestI; }
  }
  if (gi >= 0) {
    const N = i - gi;
    const M = j - gj;
    U += (N <= 32 && M <= 32) ? segmentDistance(a, b, gi, i, gj, j) : gcost;
  }
  U += (a1 - i) + (b1 - j); // one side exhausted: the rest is forced
  return U;
}

/**
 * Myers edit runs for the middle region a[a0..a1) into b[b0..b1), restricted to
 * paths of at most U edits. Returns the runs, or null when no path of <= U
 * edits reaches both ends. The id arrays carry a sentinel at a1 and b1 (two
 * distinct negative values), so a snake may read a[a0+N] / b[b0+M].
 */
function myersRuns(a, b, a0, a1, b0, b1, U) {
  const N = a1 - a0;
  const M = b1 - b0;
  if (N === 0) return M === 0 ? [] : [{ k: INSERT, c: M }];
  if (M === 0) return [{ k: DELETE, c: N }];
  const K = N - M;
  const absK = K < 0 ? -K : K;
  // Views over the middle regions, so the snake compares aa[xx] with bb[yy].
  const aa = a.subarray(a0, a1 + 1);
  const bb = b.subarray(b0, b1 + 1);

  // Flat V: row d at rowStart(d), diagonal k at + (k+d); value x+1, 0 = no path.
  // Pre-sized for the bound U (capped, so a wild bound cannot blow up the
  // allocation); ensure() still grows it if the search runs past that.
  let V = new Int32Array(Math.min(rowStart(U) + 2 * U + 1, 1 << 24));
  const ensure = (need) => {
    if (need <= V.length) return;
    let ncap = V.length;
    while (ncap < need) ncap *= 2;
    const nv = new Int32Array(ncap);
    nv.set(V);
    V = nv;
  };

  // d = 0: the snake from (0, 0).
  let x = 0;
  let y = 0;
  while (aa[x] === bb[y]) { x++; y++; }
  V[0] = x + 1;
  if (x === N && y === M) return x === 0 ? [] : [{ k: KEEP, c: x }];

  let D = -1;
  outer:
  for (let d = 1; d <= U; d++) {
    const base = rowStart(d);
    const prev = rowStart(d - 1);
    ensure(base + 2 * d + 1);
    // The diamond: diagonals that can still finish within U edits.
    let kLo = -d;
    const loBound = K - (U - d);
    if (loBound > kLo) kLo = loBound;
    let kHi = d;
    const hiBound = K + (U - d);
    if (hiBound < kHi) kHi = hiBound;
    if (((kLo - d) & 1) !== 0) kLo++;
    if (((kHi - d) & 1) !== 0) kHi--;
    let w = base + (kLo + d);
    let pi = prev + (kLo + 1) + (d - 1);
    // This step's vm is the previous step's vp (the diagonals step by 2, so
    // the k+1 slot of one step is the k-1 slot of the next): one V load a step.
    let vm = V[prev + (kLo - 1) + (d - 1)];
    for (let k = kLo; k <= kHi; k += 2, w += 2, pi += 2) {
      const vp = V[pi];
      const xm = vm - 1;
      const xp = vp - 1;
      // A move past either text's end is no candidate.
      const canRemove = (xm >>> 0) < N;
      const canAdd = xp >= 0 && (xp - k - 1) < M;
      if (!canRemove && !canAdd) { V[w] = 0; vm = vp; continue; }
      // Furthest into the old text wins; deletion wins a tie.
      let xx = (canRemove && (!canAdd || xm >= xp - 1)) ? xm + 1 : xp;
      let yy = xx - k;
      while (aa[xx] === bb[yy]) { xx++; yy++; }
      V[w] = xx + 1;
      vm = vp;
    }
    // Only the final diagonal can have reached both ends.
    if (d >= absK && V[base + K + d] === N + 1) { D = d; break outer; }
  }
  if (D < 0) return null;

  // Backtrack from (D, K), replaying the same choice at every step.
  const rev = [];
  let cx = N;
  let ck = K;
  for (let d = D; d >= 1; d--) {
    const prev = rowStart(d - 1);
    const vm = V[prev + (ck - 1) + (d - 1)];
    const vp = V[prev + (ck + 1) + (d - 1)];
    const xm = vm - 1;
    const xp = vp - 1;
    const canRemove = xm >= 0 && xm < N;
    const canAdd = xp >= 0 && (xp - ck - 1) < M;
    const byDel = canRemove ? xm : -2;
    const byIns = canAdd ? xp - 1 : -2;
    let kind;
    let stepX;
    if (byDel >= byIns) { kind = DELETE; stepX = xm + 1; } else { kind = INSERT; stepX = xp; }
    const snake = cx - stepX;
    if (snake > 0) rev.push({ k: KEEP, c: snake });
    rev.push({ k: kind, c: 1 });
    if (kind === DELETE) { ck = ck - 1; cx = xm; } else { ck = ck + 1; cx = xp; }
  }
  const x0 = V[0] - 1;
  if (x0 > 0) rev.push({ k: KEEP, c: x0 });

  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const r = rev[i];
    const last = runs.length === 0 ? undefined : runs[runs.length - 1];
    if (last !== undefined && last.k === r.k) last.c += r.c;
    else runs.push({ k: r.k, c: r.c });
  }
  return runs;
}

/** One patch line's chunks: the op, the line, a newline, and '%' when it had none. */
function pushLine(out, op, parts, i, last) {
  if (i < last) out.push(op, parts[i], '\n');
  else out.push(op, parts[i], '\n%\n');
}

/** The patch for runs over the tokenized texts (parts arrays, n/m line counts). */
function buildPatch(runs, aParts, bParts, n, m) {
  const aLast = aParts.length - 1;
  const bLast = bParts.length - 1;
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.k === KEEP) { o += r.c; p += r.c; continue; }
    let c = changes.length === 0 ? undefined : changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.k === DELETE) { c.dels += r.c; o += r.c; deleted += r.c; }
    else { c.ins += r.c; p += r.c; inserted += r.c; }
  }

  const hunks = [];
  for (const c of changes) {
    const h = hunks.length === 0 ? undefined : hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * 3) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) pushLine(out, '=', aParts, at, aLast);
      for (let i = 0; i < c.dels; i++) pushLine(out, '-', aParts, c.o + i, aLast);
      for (let i = 0; i < c.ins; i++) pushLine(out, '+', bParts, c.p + i, bLast);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) pushLine(out, '=', aParts, at, aLast);
  }
  return out.join('');
}

/** makefun-diff 1.0.0's answer for one case's input: its patch of { old, new }. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldText = input.old;
  const newText = input.new;
  const aParts = oldText.split('\n');
  const bParts = newText.split('\n');
  const aLast = aParts.length - 1;
  const bLast = bParts.length - 1;
  const n = aParts[aLast] === '' ? aLast : aParts.length;
  const m = bParts[bLast] === '' ? bLast : bParts.length;
  if (oldText === newText) return `makefun-diff/1 old=${n} new=${m} hunks=0 deleted=0 inserted=0\n`;

  // Hash each distinct line to an integer id once: lines with a trailing '\n'
  // and the one last line without it live in separate maps, so "abc\n" and a
  // final "abc" never share an id. One spare slot each holds the snake sentinel.
  const mapT = new Map();
  const mapU = new Map();
  let nextId = 0;
  const aIds = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    const part = aParts[i];
    if (i < aLast) {
      let id = mapT.get(part);
      if (id === undefined) { id = nextId++; mapT.set(part, id); }
      aIds[i] = id;
    } else {
      let id = mapU.get(part);
      if (id === undefined) { id = nextId++; mapU.set(part, id); }
      aIds[i] = id;
    }
  }
  const bIds = new Int32Array(m + 1);
  for (let i = 0; i < m; i++) {
    const part = bParts[i];
    if (i < bLast) {
      let id = mapT.get(part);
      if (id === undefined) { id = nextId++; mapT.set(part, id); }
      bIds[i] = id;
    } else {
      let id = mapU.get(part);
      if (id === undefined) { id = nextId++; mapU.set(part, id); }
      bIds[i] = id;
    }
  }

  // Common prefix, then common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;
  const a0 = prefix;
  const a1 = n - suffix;
  const b0 = prefix;
  const b1 = m - suffix;

  // An upper bound on the edit distance, from a greedy script.
  const lastNew = new Int32Array(nextId).fill(-1);
  const lastOld = new Int32Array(nextId).fill(-1);
  for (let k = b0; k < b1; k++) lastNew[bIds[k]] = k;
  for (let k = a0; k < a1; k++) lastOld[aIds[k]] = k;
  const U = heuristicBound(aIds, bIds, a0, a1, b0, b1, lastNew, lastOld);

  // Sentinels past each middle region's end (distinct, and no real id is negative).
  aIds[a1] = -1;
  bIds[b1] = -2;

  let runs = myersRuns(aIds, bIds, a0, a1, b0, b1, U);
  if (runs === null) runs = myersRuns(aIds, bIds, a0, a1, b0, b1, (a1 - a0) + (b1 - b0));
  if (runs === null) throw new Error('makefun-diff: the search ended without reaching both ends');

  const all = [];
  if (prefix > 0) all.push({ k: KEEP, c: prefix });
  all.push(...runs);
  if (suffix > 0) all.push({ k: KEEP, c: suffix });
  return buildPatch(all, aParts, bParts, n, m);
}
