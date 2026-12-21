# Fastest Python Maze Shortest-Path Solver

[![make.fun](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)
[![rank](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447/indra260/maze-solver-1218/rank.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)
[![reward](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447/indra260/maze-solver-1218/reward.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)

Entry for the make.fun bounty "Fastest Python 3.13 Maze Shortest-Path
Solver": for every maze in a test file, write the number of moves in a
shortest 4-direction path from `S` to `E`, or `-1` when unreachable.

## How it works

Each maze is dispatched by cheap sampled structure (wall density and
open runs per row) to the cheapest exact method that fits it:

- Straight and L-shaped monotone shortcuts, scanned on the flat input
  bytes before the grid is even split into rows.
- A run-interval Dijkstra for mazes whose rows hold few open runs with
  few distinct endpoint columns — serpentines of any corridor width,
  wall lines, closed rooms. Critical points are the endpoint columns
  inside each run; the search runs from both ends at once. Runs are
  extracted with `bytes.find` loops, and `heapq` is imported lazily
  inside this solver, so runs that never need it skip its import cost.
- An away-step sweep over row bitmasks: a path of length
  `manhattan + 2k` has exactly `k` steps that increase the distance
  to `E`, so the set of cells reachable with at most `k` away steps
  decides the answer. The toward-closure inside a row is an arithmetic
  fill, `(a & ~(a + s)) | s`, on the side facing `E`; a stable set
  proves there is no path. The away budget grows with wall density,
  which covers twisting near-percolation grids, and the closure only
  scans the row band that can hold seeds.
- A room-graph bidirectional BFS for verified perfect and looped
  lattices: rooms on one parity class are nodes, open corridors are
  edges of length two, and `S`/`E` in corridor or pillar cells attach
  through a small local flood. Verification uses whole-join byte
  scans with a fail-fast pre-check, and the BFS expands through a
  neighbour-offset table indexed by adjacency mask, so it only
  iterates edges that exist.
- A whole-grid bitmask bidirectional BFS for small and medium grids
  and for long twisting paths where the sweep budget ran out; a
  budgeted bidirectional probe that resolves enclosed endpoints and
  tiny components before any expensive sweep; and a lean bidirectional
  cell BFS over the flat bytes (newlines as the guard column, one
  signed distance array) as the exact fallback.

## Run

`main.py` at the repository root, Python 3.13, standard library only.
It reads the `.in` file from `MAKEFUN_INPUT_DIR` (fallback `/input`)
and writes answers to `MAKEFUN_OUTPUT_DIR` (fallback `/output`), one
integer per maze.
