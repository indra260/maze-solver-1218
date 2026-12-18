# Maze Shortest-Path Solver — monotone sweep, corridor walk, smaller-frontier bidirectional BFS

[![make.fun](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)
[![rank](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447/indra260/maze-solver-1218/rank.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)
[![reward](https://make.fun/badge/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447/indra260/maze-solver-1218/reward.svg)](https://make.fun/bounty/u-anhtan7d123-fastest-python-3-13-maze-shortest-path-8cffe447)

A Python 3.13 program (`main.py`, standard library only) that reads the
mazes in `/input/<id>.in` and writes one shortest-path length per maze
to `/output/<id>.out` (`-1` when the exit is unreachable).

How it stays fast, in the order the checks run per maze:

1. **Straight / L-shaped runs** — a wall-free straight or L-shaped route
   has Manhattan length, so it is optimal; found with C-speed `bytes`
   scans over at most twice the Manhattan distance. This settles open
   grids and pillar lattices without touching the rest of the maze.
2. **Monotone bitmask sweep** — on sparse large mazes a
   Manhattan-length path usually exists. Reachability under moves that
   only head toward the goal is propagated row by row as a column
   bitmask, with the within-row spread computed by doubling steps that
   never jump a wall. A hit proves the Manhattan length optimal for a
   small fraction of a cell-by-cell search.
3. **Smaller-frontier bidirectional BFS** — the general solver expands
   one whole level at a time from whichever side's frontier is smaller
   (the first contact is provably a shortest path), so an enclosed
   start or goal exhausts its region quickly instead of flooding the
   grid. A single-cell frontier switches to a corridor walk that
   follows the unique open neighbour without building frontier lists —
   the common case in serpentines and perfect mazes. The grid is flat
   with wall padding, so neighbour steps need no bounds checks.
