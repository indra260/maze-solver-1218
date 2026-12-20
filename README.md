# Fastest Python Maze Shortest-Path Solver

[![make.fun](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)
[![rank](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447/indra260/maze-solver-1218/rank.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)
[![reward](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447/indra260/maze-solver-1218/reward.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)

Entry for the make.fun bounty "Fastest Python 3.13 Maze Shortest-Path
Solver": for every maze in a test file, print the number of moves in a
shortest 4-direction path from `S` to `E`, or `-1` when unreachable.

## How it works

The solver proves the answer at or near the Manhattan bound without
touching most of the grid whenever the structure allows it, and only
falls back to search when it must:

- Straight and L-shaped monotone shortcuts, checked with C-speed byte
  scans.
- An away-step bitmask sweep: a path of length `manhattan + 2k` has
  exactly `k` steps that increase the distance to `E`. The set of cells
  reachable with at most `k` away steps is the toward-closure of the
  previous set dilated by one away step, computed with per-row integer
  bitmasks and doubling jumps inside the S-E rectangle expanded by the
  away-step budget. A stable set proves there is no path.
- Interval-portal Dijkstra for mazes whose rows hold few open runs
  (serpentines, wall lines, sparse connectors): portals sit at run
  ends and overlap boundaries between neighbouring rows.
- A room-graph bidirectional BFS for verified lattice mazes (perfect
  and looped mazes): rooms are nodes, open corridors are edges of
  length two, and a lone frontier walks corridors instead of queueing.
- A budgeted BFS probe for dense grids, so enclosed endpoints and
  tiny components resolve immediately.
- A lean bidirectional BFS over a flat padded byte grid, expanding
  the smaller frontier and walking single-cell frontiers down
  corridors, as the exact fallback for everything else.

## Run

`main.py` at the repository root, Python 3.13, standard library only.
It reads the single `.in` file from `MAKEFUN_INPUT_DIR` (fallback
`/input`) and writes answers to `MAKEFUN_OUTPUT_DIR` (fallback
`/output`), one integer per maze.
