# Fastest Python Maze Shortest-Path Solver

[![make.fun](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)
[![rank](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447/indra260/maze-solver-1218/rank.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)
[![reward](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447/indra260/maze-solver-1218/reward.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)

Entry for the make.fun bounty "Fastest Python 3.13 Maze Shortest-Path
Solver": for every maze in a test file, print the number of moves in a
shortest 4-direction path from `S` to `E`, or `-1` when unreachable.

## How it works

The solver first tries to prove the answer is at (or near) the Manhattan
bound without touching most of the grid:

- Straight and L-shaped monotone shortcuts, checked with C-speed byte
  scans.
- An away-step bitmask sweep: a path of length `manhattan + 2k` has
  exactly `k` steps that increase the distance to `E`. The set of cells
  reachable with at most `k` away steps is the toward-closure of the
  previous set dilated by one away step, computed with per-row integer
  bitmasks and doubling jumps, restricted to the S-E rectangle expanded
  by the away-step budget.

When structure does not allow that proof (perfect mazes, dense walls),
it falls back to a bidirectional BFS that always expands the smaller
frontier over a flat padded grid, with a lean corridor walk when a
frontier is a single cell. Depth-coded visit marks keep first-contact
answers exact even when one side races down a corridor.

A small budgeted BFS probe runs before the sweep on denser grids so
enclosed endpoints and tiny components resolve immediately, and its
state is resumed if the sweep is inconclusive.

## Run

`main.py` at the repository root, Python 3.13, standard library only.
It reads the single `.in` file from `MAKEFUN_INPUT_DIR` (fallback
`/input`) and writes answers to `MAKEFUN_OUTPUT_DIR` (fallback
`/output`), one integer per maze.
