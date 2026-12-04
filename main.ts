// Entry point for the make.fun "Build the best nonogram solver" bounty.
// Node 22 runs this file as `node /bot/main.ts` (type stripping, erasable
// syntax only). It reads every instance under $MAKEFUN_INPUT_DIR/<id>/
// (default /input) and writes $MAKEFUN_OUTPUT_DIR/<id>/solution.txt
// (default /output): one line a row, '#' filled, '.' empty.
//
// Deterministic by construction: instances in sorted order, fixed
// iteration order inside the solver, fixed PRNG seeds, no wall-clock reads.
// Work limits keep output byte-identical across runs on the same input.
import { mkdirSync, readdirSync, readFileSync, writeFileSync, chmodSync } from 'node:fs';
import { join } from 'node:path';
import { solvePuzzle, parsePuzzle, gridText, checkGrid } from './solver.mjs';
import { solveSparse } from './sparse.mjs';

const I: string = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O: string = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Total deterministic node budget shared by the whole set (10 instances).
// Search limits are measured in work units to keep runs deterministic.
const TOTAL_NODE_BUDGET = 600_000;

// Retain the original probing, exact search and local-search fallback
// when the bounded belief-propagation search has no verified solution.
const HARD_OPTS = { rounds: 1, saSteps: 10_000 };

const ids: string[] = readdirSync(I).sort();
let remaining = TOTAL_NODE_BUDGET;
for (const id of ids) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const cells = puzzle.width * puzzle.height;
  // Reserve a fair share for the instances still to come, weighted by size.
  const rest = ids.slice(ids.indexOf(id) + 1);
  let restCells = 0;
  for (const r of rest) {
    const p = parsePuzzle(readFileSync(join(I, r, 'puzzle.txt'), 'utf8'));
    restCells += p.width * p.height;
  }
  const share = restCells > 0
    ? Math.max(2000, Math.floor((remaining * cells) / (cells + restCells)))
    : remaining;
  const budget = Math.min(remaining, share);
  const { width, height, rows, cols } = puzzle;
  const candidate = solveSparse(width, height, rows, cols);
  const result = candidate && checkGrid(width, height, rows, cols, candidate).ok
    ? { grid: candidate, nodes: 0 }
    : solvePuzzle(width, height, rows, cols, { nodeBudget: budget, hard: HARD_OPTS });
  remaining -= result.nodes;
  if (remaining < 0) remaining = 0;
  const dir = join(O, id);
  mkdirSync(dir, { recursive: true });
  chmodSync(dir, 0o755);
  const file = join(dir, 'solution.txt');
  writeFileSync(file, gridText(puzzle.width, puzzle.height, result.grid));
  chmodSync(file, 0o644);
}
