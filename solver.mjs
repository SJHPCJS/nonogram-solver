// Nonogram solver engine — written from scratch for the make.fun
// "Build the best nonogram solver" bounty (nonogram-solver-01-run-20261202).
//
// Algorithm: exact line solving by dynamic programming (forward/backward
// tables give, per cell, whether it can be filled / can be empty across
// every placement consistent with the known cells), constraint propagation
// to a fixed point over rows and columns with a work queue, and, when
// propagation stalls, deterministic backtracking that branches on the
// line with the fewest remaining placements (falling back to single-cell
// branching when every line still has many placements).
//
// The solver is fully deterministic: fixed iteration order, no randomness,
// no wall-clock reads. A deterministic node budget (counted search nodes,
// never time) is the only cutoff, so two runs on the same input always
// produce the same bytes.
//
// Cell states: 0 = unknown, 1 = filled, 2 = empty.

export const UNKNOWN = 0;
export const FILLED = 1;
export const EMPTY = 2;

// Cap for placement counting: anything above this is just "very many".
const COUNT_CAP = 1_000_000;
// Do not enumerate placements for branching on a line with more than this many.
const ENUM_CAP = 4096;

// Reusable scratch for analyseLine. The DP tables are allocated once and
// zeroed per call instead of re-allocated: a probe-heavy run makes tens of
// thousands of analyseLine calls, and the per-call allocation of ~10
// (n+1)x(k+1) tables was ~90% of the cost (measured ~350-500us/call on
// 60-70-cell lines, most of it allocation/GC). Single-threaded and no
// reentrancy (analyseLine never calls itself), so one shared scratch is
// safe. Rows are 128 wide; a line needing more blocks falls back to fresh
// arrays (cannot happen for n<=100, kept for safety).
const _alScratch = {
  A: [], B: [], C: [], Ac: [], Bc: [],
  emptyPref: new Int32Array(256),
};
function _alEnsure(n, k) {
  const rows = n + 2;
  const cols = k + 1;
  if (cols > 128) return null; // fall back to fresh allocation
  const lists = [
    [_alScratch.A, Uint8Array], [_alScratch.B, Uint8Array], [_alScratch.C, Uint8Array],
    [_alScratch.Ac, Float64Array], [_alScratch.Bc, Float64Array],
  ];
  for (const [arr, Ctor] of lists) {
    while (arr.length < rows) arr.push(new Ctor(128));
    for (let i = 0; i < rows; i++) if (arr[i].length < cols) arr[i] = new Ctor(cols);
  }
  if (_alScratch.emptyPref.length < n + 1) _alScratch.emptyPref = new Int32Array(n + 1);
  return _alScratch;
}

/**
 * Analyse one line.
 * @param {number} n line length
 * @param {number[]} blocks block lengths
 * @param {Int8Array} known known cells (0 unknown, 1 filled, 2 empty)
 * @returns {{ contradiction: boolean, forced: Int8Array, count: number }}
 *   forced: per cell 0 = still unknown, 1 = filled in every placement,
 *   2 = empty in every placement. count: number of consistent placements
 *   (capped at COUNT_CAP).
 */
export function analyseLine(n, blocks, known) {
  const k = blocks.length;
  // A[i][j]: first i cells covered by first j blocks, cell i-1 empty (i==0 ok).
  // B[i][j]: first i cells covered by first j blocks (cell i-1 anything).
  // Acnt/Bcnt: same, counting placements (capped).
  const S = _alEnsure(n, k);
  let A; let B; let Ac; let Bc; let C; let emptyPref;
  if (S) {
    A = S.A; B = S.B; Ac = S.Ac; Bc = S.Bc; C = S.C; emptyPref = S.emptyPref;
    for (let i = 0; i <= n + 1; i++) {
      A[i].fill(0, 0, k + 1);
      B[i].fill(0, 0, k + 1);
      Ac[i].fill(0, 0, k + 1);
      Bc[i].fill(0, 0, k + 1);
      C[i].fill(0, 0, k + 1);
    }
  } else {
    A = new Array(n + 1);
    B = new Array(n + 1);
    Ac = new Array(n + 1);
    Bc = new Array(n + 1);
    for (let i = 0; i <= n; i++) {
      A[i] = new Uint8Array(k + 1);
      B[i] = new Uint8Array(k + 1);
      Ac[i] = new Float64Array(k + 1);
      Bc[i] = new Float64Array(k + 1);
    }
    C = new Array(n + 2);
    for (let i = 0; i <= n + 1; i++) C[i] = new Uint8Array(k + 1);
    emptyPref = new Int32Array(n + 1);
  }
  A[0][0] = 1;
  B[0][0] = 1;
  Ac[0][0] = 1;
  Bc[0][0] = 1;
  // blockFit[i][j]: block j (0-based) can start at i (cells i..i+len-1 not EMPTY).
  // Precompute prefix sums of "cell is EMPTY" for O(1) range checks.
  for (let i = 0; i < n; i++) emptyPref[i + 1] = emptyPref[i] + (known[i] === EMPTY ? 1 : 0);
  const blockFits = (start, len) => emptyPref[start + len] - emptyPref[start] === 0;

  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      // Cell i-1 empty: carry B[i-1][j] into A[i][j].
      if (known[i - 1] !== FILLED && B[i - 1][j]) A[i][j] = 1;
      if (known[i - 1] !== FILLED) Ac[i][j] = Bc[i - 1][j];
      // Block j-1 ends at i-1.
      if (j > 0) {
        const len = blocks[j - 1];
        if (i >= len && blockFits(i - len, len) && A[i - len][j - 1]) {
          B[i][j] = 1;
          Bc[i][j] = Math.min(COUNT_CAP, Bc[i][j] + Ac[i - len][j - 1]);
        }
      }
      if (A[i][j]) B[i][j] = 1;
      if (Ac[i][j] > 0) Bc[i][j] = Math.min(COUNT_CAP, Bc[i][j] + Ac[i][j]);
    }
  }
  if (!B[n][k]) return { contradiction: true, forced: new Int8Array(n), count: 0 };

  // Suffix table C[i][j]: cells i..n-1 coverable by blocks j..k-1.
  C[n][k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k; j >= 0; j--) {
      // Cell i empty.
      if (known[i] !== FILLED && C[i + 1][j]) C[i][j] = 1;
      // Block j starts at i.
      if (j < k) {
        const len = blocks[j];
        if (i + len <= n && blockFits(i, len)) {
          if (i + len === n) {
            if (j + 1 === k) C[i][j] = 1;
          } else if (known[i + len] !== FILLED && C[i + len + 1][j + 1]) {
            C[i][j] = 1;
          }
        }
      }
    }
  }

  const forced = new Int8Array(n);
  let contradiction = false;
  for (let p = 0; p < n; p++) {
    // Can cell p be empty? First p cells by j blocks (the last block may
    // end exactly at p-1, with p itself as its separator), cell p empty,
    // suffix from p+1 by blocks j..k-1. Note B, not A: A would wrongly
    // require cell p-1 empty too.
    let canEmpty = false;
    if (known[p] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (B[p][j] && C[p + 1][j]) { canEmpty = true; break; }
      }
    }
    // Can cell p be filled? Some block j covers p: starts at s<=p<s+len.
    let canFill = false;
    for (let j = 0; j < k && !canFill; j++) {
      const len = blocks[j];
      const sMin = Math.max(0, p - len + 1);
      const sMax = Math.min(p, n - len);
      for (let s = sMin; s <= sMax; s++) {
        if (!A[s][j]) continue;
        if (!blockFits(s, len)) continue;
        if (s + len === n) {
          if (j + 1 === k) { canFill = true; break; }
        } else if (known[s + len] !== FILLED && C[s + len + 1][j + 1]) {
          canFill = true; break;
        }
      }
    }
    if (!canEmpty && !canFill) { contradiction = true; break; }
    if (canFill && !canEmpty) forced[p] = FILLED;
    else if (canEmpty && !canFill) forced[p] = EMPTY;
  }
  return { contradiction, forced, count: Bc[n][k] };
}

/**
 * Enumerate every placement of a line consistent with `known`, in
 * deterministic order (block starts ascending). Each placement is an
 * Int8Array of length n (1 filled, 2 empty). Returns at most `limit`
 * placements; if there are more, returns null (caller should not branch
 * on this line).
 */
export function enumeratePlacements(n, blocks, known, limit = ENUM_CAP) {
  const k = blocks.length;
  const out = [];
  const line = new Int8Array(n).fill(EMPTY);
  // Precompute for each block the earliest/latest feasible start.
  function rec(j, minStart) {
    if (out.length >= limit) return false; // over limit
    if (j === k) {
      // Remaining cells must not be known-filled.
      for (let i = minStart; i < n; i++) if (known[i] === FILLED) return true;
      out.push(line.slice());
      return true;
    }
    const len = blocks[j];
    // Latest start: leave room for remaining blocks (each needs len+1 except last).
    let rest = 0;
    for (let t = j + 1; t < k; t++) rest += blocks[t] + 1;
    const maxStart = n - len - rest;
    for (let s = minStart; s <= maxStart; s++) {
      // Block cells must not be known-empty.
      let ok = true;
      for (let i = s; i < s + len; i++) if (known[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      // Cells before the block (from minStart to s-1) must not be known-filled.
      for (let i = minStart; i < s; i++) if (known[i] === FILLED) { ok = false; break; }
      if (!ok) continue;
      for (let i = s; i < s + len; i++) line[i] = FILLED;
      if (!rec(j + 1, s + len + 1)) return false;
      for (let i = s; i < s + len; i++) line[i] = EMPTY;
      if (out.length >= limit) return false;
    }
    return true;
  }
  const complete = rec(0, 0);
  if (!complete || out.length >= limit) return null;
  return out;
}

/**
 * Propagate line solving to a fixed point over rows and columns with a
 * work queue. `g` is mutated in place. initRows/initCols name the lines
 * that start dirty (null = all lines); callers that changed only one line
 * pass just its perpendicular lines, which keeps a probe cheap instead of
 * re-solving every line. Returns 'ok' or 'contradiction'.
 * `trace` is an optional collector { events: [] }.
 */
export function propagateGrid(width, height, rows, cols, g, initRows = null, initCols = null, trace = null) {
  const dirtyRow = new Uint8Array(height);
  const dirtyCol = new Uint8Array(width);
  const rowQueue = [];
  const colQueue = [];
  const startRows = initRows ?? [...Array(height).keys()];
  const startCols = initCols ?? [...Array(width).keys()];
  for (const r of startRows) { if (!dirtyRow[r]) { dirtyRow[r] = 1; rowQueue.push(r); } }
  for (const c of startCols) { if (!dirtyCol[c]) { dirtyCol[c] = 1; colQueue.push(c); } }
  let round = 0;
  while (rowQueue.length > 0 || colQueue.length > 0) {
    round++;
    const changedCells = trace ? [] : null;
    while (rowQueue.length > 0) {
      const r = rowQueue.pop();
      dirtyRow[r] = 0;
      const known = new Int8Array(width);
      for (let c = 0; c < width; c++) known[c] = g[r * width + c];
      const { contradiction, forced } = analyseLine(width, rows[r], known);
      if (contradiction) return 'contradiction';
      for (let c = 0; c < width; c++) {
        if (forced[c] !== UNKNOWN && g[r * width + c] === UNKNOWN) {
          g[r * width + c] = forced[c];
          if (changedCells) changedCells.push([c, r, forced[c]]);
          if (!dirtyCol[c]) { dirtyCol[c] = 1; colQueue.push(c); }
        }
      }
    }
    while (colQueue.length > 0) {
      const c = colQueue.pop();
      dirtyCol[c] = 0;
      const known = new Int8Array(height);
      for (let r = 0; r < height; r++) known[r] = g[r * width + c];
      const { contradiction, forced } = analyseLine(height, cols[c], known);
      if (contradiction) return 'contradiction';
      for (let r = 0; r < height; r++) {
        if (forced[r] !== UNKNOWN && g[r * width + c] === UNKNOWN) {
          g[r * width + c] = forced[r];
          if (changedCells) changedCells.push([c, r, forced[r]]);
          if (!dirtyRow[r]) { dirtyRow[r] = 1; rowQueue.push(r); }
        }
      }
    }
    if (trace && changedCells && changedCells.length > 0) {
      trace.events.push({ type: 'propagate', round, cells: changedCells });
    }
  }
  return 'ok';
}

/**
 * Single-cell probing (depth 1) on a partially solved grid: for every
 * unknown cell, try both values with incremental propagation; if one value
 * contradicts, the cell is forced to the other, and the forced value can
 * cascade through propagation. Repeats sweeps until a fixpoint, the probe
 * budget is hit, or the puzzle stops responding (a sweep that barely moves
 * the unknown count, or a still-huge unknown fraction after two sweeps).
 * Deterministic: fixed cell order, counted probe budget, no clock.
 * @returns {{ grid: Int8Array, probes: number, sweeps: number, forced: number, budgetHit: boolean }}
 */
export function probeSweeps(width, height, rows, cols, grid, opts = {}) {
  const maxProbes = opts.maxProbes ?? 30000;
  const maxSweeps = opts.maxSweeps ?? 12;
  const minDropFrac = opts.minDropFrac ?? 0.03;
  const maxUnknownFrac = opts.maxUnknownFrac ?? 0.88;
  const g = grid.slice();
  const nCells = width * height;
  const countUnknown = () => {
    let n = 0;
    for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) n++;
    return n;
  };
  let probes = 0;
  let sweeps = 0;
  let forcedTotal = 0;
  let prevUnknown = countUnknown();
  let lowDropStreak = 0;
  for (let sweep = 0; sweep < maxSweeps; sweep++) {
    sweeps++;
    let forced = 0;
    let budgetHit = false;
    for (let r = 0; r < height && !budgetHit; r++) {
      for (let c = 0; c < width; c++) {
        if (g[r * width + c] !== UNKNOWN) continue;
        if (probes >= maxProbes) { budgetHit = true; break; }
        const gF = g.slice();
        gF[r * width + c] = FILLED;
        probes++;
        if (propagateGrid(width, height, rows, cols, gF, [r], [c]) === 'contradiction') {
          g[r * width + c] = EMPTY;
          propagateGrid(width, height, rows, cols, g, [r], [c]);
          forced++;
          continue;
        }
        if (probes >= maxProbes) { budgetHit = true; break; }
        const gE = g.slice();
        gE[r * width + c] = EMPTY;
        probes++;
        if (propagateGrid(width, height, rows, cols, gE, [r], [c]) === 'contradiction') {
          g[r * width + c] = FILLED;
          propagateGrid(width, height, rows, cols, g, [r], [c]);
          forced++;
        }
      }
    }
    forcedTotal += forced;
    const unk = countUnknown();
    if (budgetHit) return { grid: g, probes, sweeps, forced: forcedTotal, budgetHit: true };
    if (forced === 0) break;
    // After the first sweep, a tiny drop means depth-1 probing will not
    // crack this puzzle: every puzzle it ever cracked dropped >=16% on
    // sweep 1 (gen1/fresh sets), while the 60-70 tier drops <=4%. Cut the
    // loss here instead of paying for a second sweep.
    if (sweep === 0 && prevUnknown > 0 && (prevUnknown - unk) / prevUnknown < (opts.minFirstSweepDropFrac ?? 0.08)) break;
    // Stop wasting probes on a puzzle that barely responds: after the
    // second sweep, a still-huge unknown fraction means depth-1 probing
    // will not crack it (observed: crackable puzzles collapse well below
    // this line, hopeless ones stay above 90%).
    if (sweep >= 1 && unk / nCells > maxUnknownFrac) break;
    // A single slow sweep does not prove hopelessness (a collapse can
    // follow a dip), so only two consecutive slow sweeps abandon.
    if (sweep >= 1 && prevUnknown > 0 && (prevUnknown - unk) / prevUnknown < minDropFrac) {
      lowDropStreak++;
      if (lowDropStreak >= 2) break;
    } else {
      lowDropStreak = 0;
    }
    prevUnknown = unk;
  }
  return { grid: g, probes, sweeps, forced: forcedTotal, budgetHit: false };
}

/**
 * Solve one puzzle.
 * @param {number} width
 * @param {number} height
 * @param {number[][]} rows row clues (top to bottom)
 * @param {number[][]} cols column clues (left to right)
 * @param {object} [opts]
 * @param {number} [opts.nodeBudget=200000] deterministic cap on search nodes
 * @param {object} [opts.trace] optional trace collector { events: [] } — when
 *   present, propagation rounds and guesses are recorded for animation.
 * @returns {{ solved: boolean, grid: Int8Array, nodes: number, aborted: boolean }}
 *   grid: 0 unknown (written as empty by callers), 1 filled, 2 empty.
 */
export function solvePuzzle(width, height, rows, cols, opts = {}) {
  const nodeBudget = opts.nodeBudget ?? 200000;
  const trace = opts.trace ?? null;
  const grid = new Int8Array(width * height);
  const state = { nodes: 0, aborted: false };

  // Propagation with a work queue; see propagateGrid above.
  function propagate(g, initRows = null, initCols = null) {
    return propagateGrid(width, height, rows, cols, g, initRows, initCols, trace);
  }

  function isSolved(g) {
    for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) return false;
    return true;
  }

  function search(g, dirtyRows = null, dirtyCols = null, cap = nodeBudget) {
    if (state.aborted) return null;
    state.nodes++;
    if (state.nodes > cap) { state.aborted = true; return null; }
    const status = propagate(g, dirtyRows, dirtyCols);
    if (status === 'contradiction') return null;
    if (isSolved(g)) return g;

    // Choose the branching line: fewest placements (>1) among lines with unknowns.
    let best = null; // { isRow, index, count, known }
    for (let r = 0; r < height; r++) {
      let hasUnknown = false;
      const known = new Int8Array(width);
      for (let c = 0; c < width; c++) { known[c] = g[r * width + c]; if (known[c] === UNKNOWN) hasUnknown = true; }
      if (!hasUnknown) continue;
      const { count } = analyseLine(width, rows[r], known);
      if (count <= 1) continue; // should not happen after propagation
      if (!best || count < best.count) best = { isRow: true, index: r, count, known };
      if (count === 2) break;
    }
    if (!best || best.count > 2) {
      for (let c = 0; c < width; c++) {
        let hasUnknown = false;
        const known = new Int8Array(height);
        for (let r = 0; r < height; r++) { known[r] = g[r * width + c]; if (known[r] === UNKNOWN) hasUnknown = true; }
        if (!hasUnknown) continue;
        const { count } = analyseLine(height, cols[c], known);
        if (count <= 1) continue;
        if (!best || count < best.count) best = { isRow: false, index: c, count, known };
        if (count === 2) break;
      }
    }
    if (!best) return null; // no line to branch on but not solved: inconsistent

    const { isRow, index, known } = best;
    const n = isRow ? width : height;
    const blocks = isRow ? rows[index] : cols[index];
    const placements = enumeratePlacements(n, blocks, known);
    if (placements) {
      for (const placement of placements) {
        const child = g.slice();
        if (isRow) {
          for (let c = 0; c < width; c++) child[index * width + c] = placement[c];
        } else {
          for (let r = 0; r < height; r++) child[r * width + index] = placement[r];
        }
        if (trace) trace.events.push({ type: 'guess', isRow, index, placement: Array.from(placement) });
        // Only the lines crossing the set line can have changed.
        const solved = isRow
          ? search(child, [], [...Array(width).keys()], cap)
          : search(child, [...Array(height).keys()], [], cap);
        if (solved) return solved;
        if (state.aborted) return null;
      }
      return null;
    }
    // Too many placements: branch on a single cell of this line instead.
    let cell = -1;
    for (let i = 0; i < n; i++) if (known[i] === UNKNOWN) { cell = i; break; }
    for (const value of [FILLED, EMPTY]) {
      const child = g.slice();
      if (isRow) child[index * width + cell] = value;
      else child[cell * width + index] = value;
      if (trace) trace.events.push({ type: 'guess', isRow, index, cell, value });
      const r = isRow ? index : cell;
      const c = isRow ? cell : index;
      const solved = search(child, [r], [c], cap);
      if (solved) return solved;
      if (state.aborted) return null;
    }
    return null;
  }

  // First, propagate once to see how much line solving settles.
  const firstStatus = propagate(grid);
  if (firstStatus === 'contradiction') {
    return { solved: false, grid, nodes: 0, aborted: false };
  }
  if (isSolved(grid)) return { solved: true, grid, nodes: 0, aborted: false };
  let unknown = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) unknown++;
  if (unknown / grid.length > 0.25) {
    // Sparse puzzle: line solving settles almost nothing and every line has
    // hundreds of thousands of placements, so exact backtracking wanders.
    // First try depth-1 probing: on the 40-50 tier it collapses the puzzle
    // to a handful of unknowns, and exact DFS finishes it from there.
    // If probing stalls (the 60-70 tier), fall back to iterated local
    // search below.
    const probeOpts = opts.hard?.probe ?? {};
    const probed = probeSweeps(width, height, rows, cols, grid, probeOpts);
    let pUnknown = 0;
    for (let i = 0; i < probed.grid.length; i++) if (probed.grid[i] === UNKNOWN) pUnknown++;
    // A probe-DFS node costs ~16 ms (it re-analyses every line with
    // unknowns to pick the branch), so the cap must stay small: every
    // puzzle this ever closed needed <= 12 nodes, and a 50k cap could
    // blow the 60 s wall on a pathological one. 1000 is 80x headroom.
    const probeDfsCap = opts.hard?.probeDfsNodes ?? 1000;
    const probeDfsMaxUnknown = opts.hard?.probeDfsMaxUnknown ?? 256;
    if (pUnknown <= probeDfsMaxUnknown) {
      const solved = search(probed.grid, [], [], probeDfsCap);
      if (solved) return { solved: true, grid: solved, nodes: state.nodes, aborted: false };
      state.aborted = false; // DFS hit its cap or exhausted; local search next.
    }
    const hard = solvePuzzleHard(width, height, rows, cols, opts.hard ?? {});
    return {
      solved: hard.solved,
      grid: hard.grid,
      nodes: state.nodes,
      aborted: !hard.solved,
      hardEnergy: hard.energy,
      hardRounds: hard.rounds,
    };
  }
  const solved = search(grid, [], []); // grid is already at a fixed point
  if (solved) return { solved: true, grid: solved, nodes: state.nodes, aborted: false };
  return { solved: false, grid, nodes: state.nodes, aborted: state.aborted };
}

// ---------------------------------------------------------------------------
// Simulated-annealing solver for sparse puzzles.
//
// Why this exists: on the 40-70 tier the clues are so weak that line solving
// settles almost nothing (99-100% of cells stay unknown) and every line has
// hundreds of thousands of placements, so exact backtracking wanders. Those
// puzzles still have astronomically many solutions, so a local search that
// minimises "how many cell flips would fix every line" finds one fast.
// Energy = sum over rows and columns of the minimum flips needed to satisfy
// that line's clue (0 exactly when the grid is a solution). Moves flip one
// cell; a fixed-seed PRNG and a fixed step budget make the whole thing
// deterministic: same input, same bytes out, no clock reads.
// ---------------------------------------------------------------------------

/** Deterministic PRNG (mulberry32). */
export function makeSeededRng(seed) {
  let a = seed >>> 0;
  return function next() {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/**
 * Minimum cell flips to make one line satisfy its clue.
 * E[i][j]: first i cells by first j blocks, cell i-1 empty (i==0 ok).
 * F[i][j]: first i cells by first j blocks (cell i-1 anything).
 * @param {number} n line length
 * @param {number[]} blocks
 * @param {Int8Array|number[]} values per-cell 1 filled / 0 or 2 empty
 * @param {Float64Array} scratch at least 2*(n+1)*(k+1) + (n+1) entries
 */
export function lineMinFlips(n, blocks, values, scratch) {
  const k = blocks.length;
  const W = k + 1;
  const E = scratch;
  const F = scratch.subarray((n + 1) * W);
  const INF = 1e9;
  for (let i = 0; i <= n; i++) for (let j = 0; j <= k; j++) { E[i * W + j] = INF; F[i * W + j] = INF; }
  E[0] = 0;
  F[0] = 0;
  // pref[i]: number of currently-empty cells in [0, i) (cost to fill them).
  const pref = scratch.subarray(2 * (n + 1) * W, 2 * (n + 1) * W + n + 1);
  pref[0] = 0;
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (values[i] === FILLED ? 0 : 1);
  for (let i = 1; i <= n; i++) {
    const emptyCost = values[i - 1] === FILLED ? 1 : 0;
    for (let j = 0; j <= k; j++) {
      // Cell i-1 empty.
      const e = F[(i - 1) * W + j] + emptyCost;
      E[i * W + j] = e;
      let best = e;
      // Block j-1 ends at i-1.
      if (j > 0) {
        const len = blocks[j - 1];
        if (i >= len) {
          const cand = E[(i - len) * W + (j - 1)] + (pref[i] - pref[i - len]);
          if (cand < best) best = cand;
        }
      }
      F[i * W + j] = best;
    }
  }
  return F[n * W + k];
}

/**
 * Sample one uniformly-ish random placement of `blocks` on a line of length
 * n: distribute the slack cells at random among the gaps (internal gaps get
 * at least one cell). Returns an Int8Array (1 filled, 2 empty).
 */
export function samplePlacement(n, blocks, rng) {
  const line = new Int8Array(n).fill(EMPTY);
  const k = blocks.length;
  const filled = blocks.reduce((a, b) => a + b, 0);
  const slack = n - filled - (k > 0 ? k - 1 : 0);
  // Gaps: k+1 of them (before, between, after); internal ones start at 1.
  const gaps = new Array(k + 1).fill(0);
  for (let t = 1; t < k; t++) gaps[t] = 1;
  let rest = slack;
  for (let s = 0; s < rest; s++) {
    gaps[Math.floor(rng() * (k + 1))]++;
  }
  let pos = gaps[0];
  for (let j = 0; j < k; j++) {
    for (let i = 0; i < blocks[j]; i++) line[pos + i] = FILLED;
    pos += blocks[j] + gaps[j + 1];
  }
  return line;
}

/**
 * Simulated-annealing solve. Starts from a grid whose rows each satisfy
 * their clue, then flips single cells to drive the total min-flip energy
 * (rows + columns) to zero.
 * @returns {{ solved: boolean, grid: Int8Array, energy: number, stepsUsed: number }}
 */
export function solvePuzzleSA(width, height, rows, cols, opts = {}) {
  const steps = opts.steps ?? 200000;
  const seed = opts.seed ?? 0x9e3779b9;
  const stallLimit = opts.stallLimit ?? 40000;
  const initGrid = opts.initGrid ?? null;
  const rng = makeSeededRng(seed);
  const nCells = width * height;
  const maxK = Math.max(...rows.map((r) => r.length), ...cols.map((c) => c.length));
  const maxN = Math.max(width, height);
  const scratch = new Float64Array(2 * (maxN + 1) * (maxK + 1) + (maxN + 1));
  const lineBuf = new Int8Array(maxN);

  const rowCostOf = (grid, r, flipC = -1, flipV = 0) => {
    for (let c = 0; c < width; c++) lineBuf[c] = grid[r * width + c];
    if (flipC >= 0) lineBuf[flipC] = flipV;
    return lineMinFlips(width, rows[r], lineBuf, scratch);
  };
  const colCostOf = (grid, c, flipR = -1, flipV = 0) => {
    for (let r = 0; r < height; r++) lineBuf[r] = grid[r * width + c];
    if (flipR >= 0) lineBuf[flipR] = flipV;
    return lineMinFlips(height, cols[c], lineBuf, scratch);
  };

  let grid = new Int8Array(nCells);
  let rowCost = new Float64Array(height);
  let colCost = new Float64Array(width);
  let energy = 0;
  let bestGrid = null;
  let bestEnergy = Infinity;
  let stepsUsed = 0;
  let sinceImprovement = 0;

  function init() {
    if (initGrid && !init.done) {
      init.done = true;
      grid.set(initGrid);
      energy = 0;
      for (let r = 0; r < height; r++) { rowCost[r] = rowCostOf(grid, r); energy += rowCost[r]; }
      for (let c = 0; c < width; c++) { colCost[c] = colCostOf(grid, c); energy += colCost[c]; }
      if (energy < bestEnergy) { bestEnergy = energy; bestGrid = grid.slice(); }
      sinceImprovement = 0;
      return;
    }
    for (let r = 0; r < height; r++) {
      const placement = samplePlacement(width, rows[r], rng);
      for (let c = 0; c < width; c++) grid[r * width + c] = placement[c];
    }
    energy = 0;
    for (let r = 0; r < height; r++) { rowCost[r] = 0; }
    for (let c = 0; c < width; c++) { colCost[c] = colCostOf(grid, c); energy += colCost[c]; }
    if (energy < bestEnergy) { bestEnergy = energy; bestGrid = grid.slice(); }
    sinceImprovement = 0;
  }

  init();
  if (energy === 0) return { solved: true, grid, energy: 0, stepsUsed: 0 };
  const T0 = 2.0;
  const T1 = 0.02;
  for (let step = 0; step < steps; step++) {
    stepsUsed = step + 1;
    if (sinceImprovement >= stallLimit) {
      init();
      if (energy === 0) return { solved: true, grid, energy: 0, stepsUsed };
      continue;
    }
    const T = T0 * Math.pow(T1 / T0, step / steps);
    // Pick a cell: 70% from a violated line, else anywhere.
    let r;
    let c;
    if (rng() < 0.7) {
      if (rng() < 0.5) {
        // Random violated row.
        let tries = 0;
        do { r = Math.floor(rng() * height); tries++; } while (rowCost[r] === 0 && tries < 20);
        if (rowCost[r] === 0) { r = Math.floor(rng() * height); c = Math.floor(rng() * width); }
        else c = Math.floor(rng() * width);
      } else {
        let tries = 0;
        do { c = Math.floor(rng() * width); tries++; } while (colCost[c] === 0 && tries < 20);
        if (colCost[c] === 0) { r = Math.floor(rng() * height); c = Math.floor(rng() * width); }
        else r = Math.floor(rng() * height);
      }
    } else {
      r = Math.floor(rng() * height);
      c = Math.floor(rng() * width);
    }
    const idx = r * width + c;
    const oldV = grid[idx];
    const newV = oldV === FILLED ? EMPTY : FILLED;
    const oldR = rowCost[r];
    const oldC = colCost[c];
    const newR = rowCostOf(grid, r, c, newV);
    const newC = colCostOf(grid, c, r, newV);
    const delta = newR + newC - oldR - oldC;
    if (delta <= 0 || rng() < Math.exp(-delta / T)) {
      grid[idx] = newV;
      rowCost[r] = newR;
      colCost[c] = newC;
      energy += delta;
      if (energy < bestEnergy) {
        bestEnergy = energy;
        bestGrid = grid.slice();
        sinceImprovement = 0;
        if (energy === 0) return { solved: true, grid: grid.slice(), energy: 0, stepsUsed };
      } else {
        sinceImprovement++;
      }
    } else {
      sinceImprovement++;
    }
  }
  return { solved: false, grid: bestGrid ?? grid, energy: bestEnergy, stepsUsed };
}

/**
 * The placement of `blocks` on a line of length n minimising the sum of
 * per-cell costs (fillCost[c] if cell c is filled, emptyCost[c] if empty).
 * Returns { placement: Int8Array, cost: number }. Exact DP with backtrack.
 */
export function optimizeRowPlacement(n, blocks, fillCost, emptyCost) {
  const k = blocks.length;
  const Ew = k + 1;
  const E = new Float64Array((n + 1) * Ew).fill(Infinity);
  const F = new Float64Array((n + 1) * Ew).fill(Infinity);
  const choice = new Int8Array((n + 1) * Ew);
  E[0] = 0;
  F[0] = 0;
  const prefFill = new Float64Array(n + 1);
  for (let c = 0; c < n; c++) prefFill[c + 1] = prefFill[c] + fillCost[c];
  for (let i = 1; i <= n; i++) {
    for (let j = 0; j <= k; j++) {
      const e = F[(i - 1) * Ew + j] + emptyCost[i - 1];
      E[i * Ew + j] = e;
      let best = e;
      let ch = 0;
      if (j > 0) {
        const len = blocks[j - 1];
        if (i >= len) {
          const cand = E[(i - len) * Ew + (j - 1)] + (prefFill[i] - prefFill[i - len]);
          if (cand < best) { best = cand; ch = 1; }
        }
      }
      F[i * Ew + j] = best;
      choice[i * Ew + j] = ch;
    }
  }
  const placement = new Int8Array(n).fill(EMPTY);
  let i = n;
  let j = k;
  while (i > 0) {
    if (choice[i * Ew + j] === 1) {
      const len = blocks[j - 1];
      for (let t = i - len; t < i; t++) placement[t] = FILLED;
      i -= len;
      j--;
      // The block was placed via the E-state, which requires the cell just
      // before it to be the mandatory separator: consume it as empty.
      // Without this, two blocks could be placed adjacently and merge
      // into one longer run (e.g. [1,1] reconstructed as ##. instead of #.#).
      if (i > 0) i--;
    } else {
      i--;
    }
  }
  return { placement, cost: F[n * Ew + k] };
}

/**
 * Coordinate descent: keep every row valid and repeatedly replace each row
 * by the placement minimising the total column min-flip cost, until a sweep
 * changes nothing. Fast (~20ms a sweep on 60x70) but lands in a local
 * optimum; the caller perturbs and repeats.
 * @returns {{ solved: boolean, grid: Int8Array, energy: number, sweeps: number }}
 */
export function solvePuzzleCD(width, height, rows, cols, opts = {}) {
  const maxSweeps = opts.maxSweeps ?? 30;
  const seed = opts.seed ?? 0x13579bdf;
  const initGrid = opts.initGrid ?? null;
  const rng = makeSeededRng(seed);
  const maxK = Math.max(...rows.map((r) => r.length), ...cols.map((c) => c.length));
  const maxN = Math.max(width, height);
  const scratch = new Float64Array(2 * (maxN + 1) * (maxK + 1) + (maxN + 1));
  const lineBuf = new Int8Array(maxN);
  const grid = initGrid ? initGrid.slice() : new Int8Array(width * height);
  if (!initGrid) {
    for (let r = 0; r < height; r++) {
      const pl = samplePlacement(width, rows[r], rng);
      for (let c = 0; c < width; c++) grid[r * width + c] = pl[c];
    }
  }
  const colCostOf = (c) => {
    for (let r = 0; r < height; r++) lineBuf[r] = grid[r * width + c];
    return lineMinFlips(height, cols[c], lineBuf, scratch);
  };
  const colCosts = new Float64Array(width);
  let energy = 0;
  for (let c = 0; c < width; c++) { colCosts[c] = colCostOf(c); energy += colCosts[c]; }
  const fillCost = new Float64Array(width);
  const emptyCost = new Float64Array(width);
  let sweeps = 0;
  for (; sweeps < maxSweeps; sweeps++) {
    let changed = 0;
    for (let r = 0; r < height; r++) {
      for (let c = 0; c < width; c++) {
        for (let rr = 0; rr < height; rr++) lineBuf[rr] = grid[rr * width + c];
        lineBuf[r] = FILLED;
        fillCost[c] = lineMinFlips(height, cols[c], lineBuf, scratch);
        lineBuf[r] = EMPTY;
        emptyCost[c] = lineMinFlips(height, cols[c], lineBuf, scratch);
      }
      const { placement } = optimizeRowPlacement(width, rows[r], fillCost, emptyCost);
      for (let c = 0; c < width; c++) {
        if (grid[r * width + c] !== placement[c]) { grid[r * width + c] = placement[c]; changed++; }
      }
    }
    energy = 0;
    for (let c = 0; c < width; c++) { colCosts[c] = colCostOf(c); energy += colCosts[c]; }
    if (energy === 0) return { solved: true, grid, energy: 0, sweeps: sweeps + 1 };
    if (changed === 0) break;
  }
  return { solved: false, grid, energy, sweeps };
}

/**
 * Repair a grid whose rows may be invalid: replace each invalid row by the
 * valid placement closest to its current cells (min Hamming distance).
 * Returns a grid with every row valid.
 */
export function repairRows(width, height, rows, grid) {
  const out = grid.slice();
  const fillCost = new Float64Array(width);
  const emptyCost = new Float64Array(width);
  for (let r = 0; r < height; r++) {
    for (let c = 0; c < width; c++) {
      const v = grid[r * width + c];
      fillCost[c] = v === FILLED ? 0 : 1;
      emptyCost[c] = v === EMPTY ? 0 : 1;
    }
    const { placement } = optimizeRowPlacement(width, rows[r], fillCost, emptyCost);
    for (let c = 0; c < width; c++) out[r * width + c] = placement[c];
  }
  return out;
}

/**
 * Iterated local search for sparse puzzles: coordinate descent to a local
 * optimum, then simulated annealing to escape it, repair the rows, and
 * descend again. Deterministic (fixed seeds, fixed budgets, no clock).
 * @returns {{ solved: boolean, grid: Int8Array, energy: number, rounds: number }}
 */
export function solvePuzzleHard(width, height, rows, cols, opts = {}) {
  const rounds = opts.rounds ?? 12;
  const saSteps = opts.saSteps ?? 60000;
  const baseSeed = opts.seed ?? 0x2468ace0;
  let grid = null;
  let bestEnergy = Infinity;
  let bestGrid = null;
  for (let round = 0; round < rounds; round++) {
    const cd = solvePuzzleCD(width, height, rows, cols, {
      maxSweeps: 30,
      seed: (baseSeed + round * 7919) >>> 0,
      initGrid: grid,
    });
    if (cd.solved) return { solved: true, grid: cd.grid, energy: 0, rounds: round + 1 };
    if (cd.energy < bestEnergy) { bestEnergy = cd.energy; bestGrid = cd.grid.slice(); }
    const sa = solvePuzzleSA(width, height, rows, cols, {
      steps: saSteps,
      seed: (baseSeed + round * 104729 + 13) >>> 0,
      stallLimit: 20000,
      initGrid: cd.grid,
    });
    if (sa.solved) return { solved: true, grid: sa.grid, energy: 0, rounds: round + 1 };
    if (sa.energy < bestEnergy) { bestEnergy = sa.energy; bestGrid = sa.grid.slice(); }
    // Repair the SA's best grid back to valid rows and descend again.
    grid = repairRows(width, height, rows, sa.grid);
  }
  return { solved: false, grid: bestGrid, energy: bestEnergy, rounds };
}

/** Parse puzzle.txt text into { width, height, rows, cols }. */
export function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

/** Render a grid (Int8Array, 0 unknown) as solution.txt text. Unknowns become '.'. */
export function gridText(width, height, grid) {
  const out = [];
  for (let r = 0; r < height; r++) {
    let line = '';
    for (let c = 0; c < width; c++) line += grid[r * width + c] === FILLED ? '#' : '.';
    out.push(line);
  }
  return out.join('\n') + '\n';
}

/** Check a grid against clues; returns { ok, badRows, badCols }. */
export function checkGrid(width, height, rows, cols, grid) {
  const clueOf = (cells) => {
    const out = [];
    let run = 0;
    for (const v of cells) {
      if (v === FILLED) run++;
      else if (run > 0) { out.push(run); run = 0; }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  let badRows = 0;
  let badCols = 0;
  for (let r = 0; r < height; r++) {
    const cells = [];
    for (let c = 0; c < width; c++) cells.push(grid[r * width + c]);
    if (!same(clueOf(cells), rows[r])) badRows++;
  }
  for (let c = 0; c < width; c++) {
    const cells = [];
    for (let r = 0; r < height; r++) cells.push(grid[r * width + c]);
    if (!same(clueOf(cells), cols[c])) badCols++;
  }
  return { ok: badRows === 0 && badCols === 0, badRows, badCols };
}
