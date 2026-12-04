import { EMPTY, FILLED, UNKNOWN, makeSeededRng } from './solver.mjs';

// A line is a deterministic automaton. A filled cell advances through a
// block. An empty cell either advances through a mandatory separator or
// stays at a state that allows extra padding.
function makeLine(blocks, length, start, step) {
  const transitions = [];
  const padding = [0];
  for (const block of blocks) {
    if (transitions.length > 0) {
      transitions.push(EMPTY);
      padding.push(transitions.length);
    }
    for (let cell = 0; cell < block; cell++) transitions.push(FILLED);
  }
  const end = transitions.length;
  padding.push(end);

  const fill = new Uint8Array(end + 1);
  const separator = new Uint8Array(end + 1);
  const wait = new Uint8Array(end + 1);
  const fillMask = new Int32Array(3);
  const separatorMask = new Int32Array(3);
  const waitMask = new Int32Array(3);
  const acceptMask = new Int32Array(3);
  for (let state = 0; state < end; state++) {
    const word = state >>> 5;
    const bit = 1 << (state & 31);
    if (transitions[state] === FILLED) {
      fill[state] = 1;
      fillMask[word] |= bit;
    } else {
      separator[state] = 1;
      separatorMask[word] |= bit;
    }
  }
  for (const state of padding) {
    wait[state] = 1;
    waitMask[state >>> 5] |= 1 << (state & 31);
  }
  acceptMask[end >>> 5] = 1 << (end & 31);
  return { length, start, step, end, fill, separator, wait, fillMask, separatorMask, waitMask, acceptMask };
}

class SparseSearch {
  constructor(width, height, lines, workLimit) {
    this.width = width;
    this.height = height;
    this.lines = lines;
    this.grid = new Int8Array(width * height);
    this.trail = [];
    this.workLimit = workLimit;
    this.sweeps = 0;
    this.lineVisits = 0;
    const side = Math.max(width, height);
    this.reachable = new Int32Array(side * 3);
    this.queued = new Uint8Array(lines.length);
    this.queue = new Int32Array(lines.length + 1);
    this.rowMessages = new Float64Array(this.grid.length);
    this.columnMessages = new Float64Array(this.grid.length);
    this.prefix = new Float64Array((side + 1) ** 2);
    this.suffix = new Float64Array(side + 1);
    this.fillWeights = new Float64Array(side);
  }

  undo(mark) {
    while (this.trail.length > mark) this.grid[this.trail.pop()] = UNKNOWN;
  }

  assign(cell, value) {
    this.grid[cell] = value;
    this.trail.push(cell);
    return this.propagate(cell);
  }

  // Exact support filtering. Each position uses three 32-bit words for the
  // reachable automaton states. Intersect forward and backward transitions
  // to decide whether that cell can be filled or empty.
  propagate(dirty = -1) {
    const { width, height, lines, grid, trail, reachable, queued, queue } = this;
    const size = queue.length;
    let head = 0;
    let tail = 0;
    queued.fill(0);
    if (dirty < 0) {
      for (; tail < lines.length; tail++) queue[tail] = tail;
      queued.fill(1);
    } else {
      const row = Math.floor(dirty / width);
      const column = height + dirty % width;
      queue[tail++] = row;
      queue[tail++] = column;
      queued[row] = queued[column] = 1;
    }

    while (head !== tail) {
      const index = queue[head];
      if (++head === size) head = 0;
      queued[index] = 0;
      const { length, start, step, fillMask, separatorMask, waitMask, acceptMask } = lines[index];
      const [f0, f1, f2] = fillMask;
      const [s0, s1, s2] = separatorMask;
      const [w0, w1, w2] = waitMask;
      let low = 1;
      let mid = 0;
      let high = 0;
      for (let position = 0, cell = start, offset = 0; position < length; position++, cell += step, offset += 3) {
        reachable[offset] = low;
        reachable[offset + 1] = mid;
        reachable[offset + 2] = high;
        const allowFill = -(grid[cell] !== EMPTY);
        const allowEmpty = -(grid[cell] !== FILLED);
        const goLow = low & ((f0 & allowFill) | (s0 & allowEmpty));
        const goMid = mid & ((f1 & allowFill) | (s1 & allowEmpty));
        const goHigh = high & ((f2 & allowFill) | (s2 & allowEmpty));
        low = (goLow << 1) | (low & w0 & allowEmpty);
        mid = (goMid << 1) | (goLow >>> 31) | (mid & w1 & allowEmpty);
        high = (goHigh << 1) | (goMid >>> 31) | (high & w2 & allowEmpty);
      }
      this.lineVisits++;
      if (!((low & acceptMask[0]) | (mid & acceptMask[1]) | (high & acceptMask[2]))) return false;

      [low, mid, high] = acceptMask;
      for (let position = length - 1, cell = start + position * step, offset = position * 3;
        position >= 0; position--, cell -= step, offset -= 3) {
        const allowFill = -(grid[cell] !== EMPTY);
        const allowEmpty = -(grid[cell] !== FILLED);
        const prevLow = (low >>> 1) | (mid << 31);
        const prevMid = (mid >>> 1) | (high << 31);
        const prevHigh = high >>> 1;
        const emptyLow = ((prevLow & s0) | (low & w0)) & allowEmpty;
        const emptyMid = ((prevMid & s1) | (mid & w1)) & allowEmpty;
        const emptyHigh = ((prevHigh & s2) | (high & w2)) & allowEmpty;
        const fillLow = prevLow & f0 & allowFill;
        const fillMid = prevMid & f1 & allowFill;
        const fillHigh = prevHigh & f2 & allowFill;
        low = emptyLow | fillLow;
        mid = emptyMid | fillMid;
        high = emptyHigh | fillHigh;
        if (grid[cell] !== UNKNOWN) continue;

        const canFill = (reachable[offset] & fillLow) |
          (reachable[offset + 1] & fillMid) | (reachable[offset + 2] & fillHigh);
        const canEmpty = (reachable[offset] & emptyLow) |
          (reachable[offset + 1] & emptyMid) | (reachable[offset + 2] & emptyHigh);
        if (canFill && canEmpty) continue;
        grid[cell] = canFill ? FILLED : EMPTY;
        trail.push(cell);
        const other = index < height ? height + position : position;
        if (!queued[other]) {
          queued[other] = 1;
          queue[tail] = other;
          if (++tail === size) tail = 0;
        }
      }
    }
    return true;
  }

  // Sum-product messages use the same automaton, weighted by the
  // perpendicular line's messages. Excluding the current cell's weight
  // gives the evidence from the rest of this line as a log-odds ratio.
  updateMessages(damping) {
    const { height, lines, grid, rowMessages, columnMessages, prefix, suffix, fillWeights } = this;
    for (let index = 0; index < lines.length; index++) {
      const { length, start, step, end, fill, separator, wait } = lines[index];
      const incoming = index < height ? columnMessages : rowMessages;
      const outgoing = index < height ? rowMessages : columnMessages;
      const states = end + 1;
      prefix.fill(0, 0, states);
      prefix[0] = 1;
      for (let position = 0, cell = start; position < length; position++, cell += step) {
        const value = grid[cell];
        const filled = value === UNKNOWN ? 1 / (1 + Math.exp(-incoming[cell])) : Number(value === FILLED);
        const empty = 1 - filled;
        fillWeights[position] = filled;
        const offset = position * states;
        const next = offset + states;
        prefix[next] = prefix[offset] * empty;
        for (let state = 1; state < states; state++) {
          prefix[next + state] = prefix[offset + state] * wait[state] * empty +
            prefix[offset + state - 1] * (fill[state - 1] * filled + separator[state - 1] * empty);
        }
      }

      suffix.fill(0, 0, states);
      suffix[end] = 1;
      for (let position = length - 1, cell = start + position * step; position >= 0; position--, cell -= step) {
        const offset = position * states;
        const filled = fillWeights[position];
        const empty = 1 - filled;
        let fillSupport = 0;
        let emptySupport = 0;
        for (let state = 0; state < end; state++) {
          const fillTail = suffix[state + 1] * fill[state];
          const emptyTail = suffix[state] * wait[state] + suffix[state + 1] * separator[state];
          suffix[state] = fillTail * filled + emptyTail * empty;
          fillSupport += prefix[offset + state] * fillTail;
          emptySupport += prefix[offset + state] * emptyTail;
        }
        emptySupport += prefix[offset + end] * suffix[end];
        suffix[end] *= empty;
        if (grid[cell] === UNKNOWN) {
          // Damping and clamping keep the feedback between lines stable.
          const logOdds = Math.log((fillSupport + 1e-100) / (emptySupport + 1e-100));
          outgoing[cell] = damping * outgoing[cell] + (1 - damping) * Math.max(-12, Math.min(12, logOdds));
        }
      }
    }
    this.sweeps++;
  }

  decimate(rng, { damping, sweeps, batchSize }) {
    const { grid, trail, rowMessages, columnMessages, workLimit } = this;
    while (trail.length < grid.length) {
      if (this.sweeps + sweeps > workLimit || this.lineVisits >= 400_000) return false;
      for (let sweep = 0; sweep < sweeps; sweep++) this.updateMessages(damping);
      const choices = [];
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        const bias = rowMessages[cell] + columnMessages[cell];
        choices.push({ cell, value: bias > 0 ? FILLED : EMPTY, score: Math.abs(bias) + rng() * 0.2 });
      }
      choices.sort((a, b) => b.score - a.score);
      let decisions = 0;
      for (const { cell, value } of choices) {
        if (grid[cell] !== UNKNOWN) continue;
        const mark = trail.length;
        if (!this.assign(cell, value)) {
          this.undo(mark);
          if (!this.assign(cell, FILLED + EMPTY - value)) return false;
        }
        if (++decisions === batchSize) break;
      }
    }
    return true;
  }

  solve() {
    if (!this.propagate()) return null;
    const root = this.trail.length;
    const rng = makeSeededRng(1);
    const configs = [
      { damping: 0.52, sweeps: 4, batchSize: 10 },
      { damping: 0.35, sweeps: 6, batchSize: 6 },
      { damping: 0.62, sweeps: 8, batchSize: 16 },
    ];
    for (let attempt = 0; attempt < 12; attempt++) {
      if (this.sweeps >= this.workLimit || this.lineVisits >= 400_000) break;
      this.undo(root);
      this.rowMessages.fill(0);
      this.columnMessages.fill(0);
      const config = configs[attempt % configs.length];
      if (this.decimate(rng, config)) return this.grid;
    }
    return null;
  }
}

// The contest's largest line has 70 cells. Check the limit before building
// bit masks, and let the general solver handle other inputs.
export function solveSparse(width, height, rows, cols) {
  if (Math.min(width, height) < 40 || Math.max(width, height) > 70) return null;
  if ([...rows, ...cols].some(clue => clue.some(block => !Number.isInteger(block) || block < 1) ||
    clue.reduce((cells, block) => cells + block + 1, -1) > 70)) return null;
  const lines = [
    ...rows.map((blocks, row) => makeLine(blocks, width, row * width, 1)),
    ...cols.map((blocks, column) => makeLine(blocks, height, column, width)),
  ];
  return new SparseSearch(width, height, lines, Math.min(width, height) >= 60 ? 2400 : 600).solve();
}
