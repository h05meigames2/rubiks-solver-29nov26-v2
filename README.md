# rubiks-solver-29nov26-v2

[![make.fun · rubiks-cube-solver-01-run-20261129](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/h05meigames2/rubiks-solver-29nov26-v2/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/h05meigames2/rubiks-solver-29nov26-v2/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261129)

**A from-scratch Rubik's Cube solver for [rubiks-cube-solver-01-run-20261129](https://make.fun/bounty/rubiks-cube-solver-01-run-20261129)** — one program that answers a set of ten scrambled 3×3×3 cubes with short move strings in the half-turn metric. No public solver code is used: the two-phase search, its pruning tables, and the cube model were all written for this entry.

## Method

Herbert Kociemba's two-phase algorithm, implemented from the algorithm's description:

- **Phase 1** drives a scrambled cube into the subgroup `<U, D, R2, F2, L2, B2>` (corners untwisted, edges unflipped, slice edges in the slice); **phase 2** finishes inside that subgroup. Both phases are IDA\* searches guided by pattern-database pruning tables that the program builds itself at start-up by breadth-first search (flip+slice, twist+slice, corner+slice+parity, edge+slice+parity).
- **Three axes:** the search runs under each of the three phase-1 axes (UD, RL, FB — whole-cube rotations of the input), keeping the shortest solution found. The axis whose subgroup the scramble is closest to usually wins by 1–3 moves.
- **Improvement pass:** every cube first gets a quick solution of at most 22 moves, then the remaining node budget is spent looking for strictly shorter solutions, phase-1 depth by phase-1 depth.
- **Deterministic by construction:** the search is budgeted purely by counted nodes (90,000,000 shared across the set, unused nodes roll over to later cubes), never by the clock, so two runs on the same input produce byte-identical output — as the bounty requires (one 60-second wall budget for the whole set of ten cubes).

## Practice-set results

Measured locally on the kit's practice set (10 cubes, scramble lengths 16–18, par = scramble length − 2), with the kit's own scorer:

| cube | moves | par | points |
|------|-------|-----|--------|
| i001 | 16 | 14 | 812.5 |
| i002 | 19 | 15 | 698.6 |
| i003 | 16 | 14 | 812.5 |
| i004 | 20 | 14 | 592.0 |
| i005 | 17 | 16 | 908.7 |
| i006 | 20 | 14 | 592.0 |
| i007 | 20 | 14 | 592.0 |
| i008 | 19 | 15 | 698.6 |
| i009 | 20 | 16 | 712.0 |
| i010 | 19 | 15 | 698.6 |

**Total score 711,750 / 1,000,000 (mean 711.75 per cube), all 10 cubes solved, in 26.3 s wall for the whole set** — inside the 60-second budget. A built-in self-test (`SOLVER_SELFTEST=1 node main.ts`) checks the move tables, pruning tables, coordinate round-trips, and rotations.

## Run

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `<input>/<id>/cube.txt` (54-letter facelet string, Kociemba order U, R, F, D, L, B) and writes `<output>/<id>/solution.txt` (moves separated by spaces, e.g. `R U R' U2`). Node 22, standard library only, nothing to install.
