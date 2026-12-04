# Nonogram solver

Entry for make.fun's **“Build the best nonogram solver, 2 December 2026”**
(`nonogram-solver-01-run-20261202`, $150, 50 paid places).

## What it is

One program, `main.ts` (Node 22), that answers a whole set of 10 nonograms
in a single run. It reads `$MAKEFUN_INPUT_DIR/<id>/puzzle.txt` for each
instance and writes `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (`#` filled,
`.` empty, one line a row).

## How it solves

- **Exact line solver** — dynamic programming over each line (forward /
  backward tables) gives, per cell, whether it can be filled / can be empty
  across every placement consistent with the known cells.
- **Propagation** — rows and columns solved to a fixed point with a work
  queue; incremental in the search (only the lines crossing the last change
  are re-solved).
- **Backtracking** — when propagation stalls, it branches on the line with
  the fewest remaining placements (enumerating them when few, else a single
  cell), in fixed order.
- **Sparse puzzles** — the CLI uses belief propagation on the 40–70 tiers.
  A weighted line automaton passes fill/empty evidence between rows and
  columns. The search tries the strongest biases first in small batches and
  uses exact bitset propagation after each assignment. If a preferred value
  contradicts the clues, it tries the other value. If both contradict, it
  restarts within fixed sweep and line-processing budgets. A full clue check
  guards the result, and the original solver handles unsuccessful searches.

Everything is deterministic: fixed iteration order, no randomness in the
exact path, no wall-clock reads. Two runs on the same input write
byte-identical outputs.

## Results

The CLI ran twice per set on Node 22.23.5 on a Mac with Apple silicon.
Scores use the kit's checker. Both runs produced byte-identical output for
each set. The time shown is the slower of its two runs.

| Set | Previous score | Score | 60–70 tier solved | Wall time |
| --- | ---: | ---: | ---: | ---: |
| `gen1` | 600,000 | 800,000 | 2/4 | 13.18 s |
| `fresh-a` | 500,000 | 1,000,000 | 4/4 | 1.55 s |
| `fresh-b` | 600,000 | 1,000,000 | 4/4 | 3.64 s |
| `fresh-c` | 500,000 | 900,000 | 3/4 | 12.64 s |

The mean rose from 550,000 to 925,000, with all 16 small puzzles solved.
The official kit practice set scored 900,000.

## Files

- `main.ts` — entry point (Node 22, erasable-syntax TypeScript only).
- `solver.mjs` — line DP, probing, backtracking and local search, shared
  with the demo page.
- `sparse.mjs` — the CLI's bounded belief-propagation search.
- `web/` — a self-contained demo page (`index.html`, built from
  `index.template.html` by `web/build.mjs`): enter/edit clues, load
  built-in examples (Heart, Space Invader, practice i001/i003/i005),
  solve with an animated step-by-step replay, import/export `puzzle.txt`.

## Demo

Open `web/index.html` directly in a browser (no server, no network).

## Licence

MIT — see `LICENSE`.
