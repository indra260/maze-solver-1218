"""Fastest Python maze shortest-path solver.

Strategy, per maze, cheapest exact proof first:
  1. Straight / L-shaped monotone shortcuts scanned on the flat bytes.
  2. Run-interval Dijkstra when rows hold few open runs whose endpoints
     use few distinct columns (serpentines, wall lines, closed rooms).
  3. Away-step sweep over row bitmasks: A_k is the set of cells reachable
     with at most k steps that increase the Manhattan distance to E.
     E in A_k proves the answer is manh + 2k; a stable A_k proves -1.
     The toward-closure inside a row uses the arithmetic fill
     (a & ~(a + s)) | s on the side facing E.
  4. Room-graph bidirectional BFS for verified perfect/looped lattices
     (rooms on one parity class, pillars walled on the other).
  5. A budgeted bidirectional probe for small components, then lean
     bidirectional cell BFS as the exact fallback.
"""

import bisect
import heapq
import os
import re

_RUN = re.compile(rb"[^#]+")
_table = bytearray(range(256))
_table[35] = 48   # '#' -> '0'
_table[46] = 49   # '.' -> '1'
_table[83] = 49   # 'S' -> '1'
_table[69] = 49   # 'E' -> '1'
_TAB01 = bytes(_table)
_TAB_BIN = bytes.maketrans(b"#.", b"\x00\x01")


# --------------------------------------------------------------------------
# Bidirectional BFS over cells on a wall-padded grid. With a budget it
# acts as a probe: returns None when the visited cap is exceeded before
# the answer is proven (small components finish inside the budget).
# --------------------------------------------------------------------------

def _bidir_cell(rows, sr, sc, er, ec, budget=None):
    R = len(rows)
    C = len(rows[0])
    W = C + 2
    grid = bytearray(b"#" * (W * (R + 2)))
    for i, row in enumerate(rows):
        grid[(i + 1) * W + 1:(i + 1) * W + 1 + C] = row
    s = (sr + 1) * W + sc + 1
    e = (er + 1) * W + ec + 1
    N = len(grid)
    dist_a = [-1] * N
    dist_b = [-1] * N
    dist_a[s] = 0
    dist_b[e] = 0
    front_a = [s]
    front_b = [e]
    da = db = 0
    best = None
    visited = 2
    while front_a and front_b:
        if best is not None and da + db >= best:
            break
        if budget is not None and visited > budget:
            return None
        if len(front_a) <= len(front_b):
            front, dist, other, depth = front_a, dist_a, dist_b, da
            da += 1
            side_a = True
        else:
            front, dist, other, depth = front_b, dist_b, dist_a, db
            db += 1
            side_a = False
        nd = depth + 1
        nxt = []
        append = nxt.append
        for u in front:
            v = u + 1
            if grid[v] != 35:
                ov = other[v]
                if ov >= 0:
                    cand = nd + ov
                    if best is None or cand < best:
                        best = cand
                if dist[v] < 0:
                    dist[v] = nd
                    append(v)
                    visited += 1
            v = u - 1
            if grid[v] != 35:
                ov = other[v]
                if ov >= 0:
                    cand = nd + ov
                    if best is None or cand < best:
                        best = cand
                if dist[v] < 0:
                    dist[v] = nd
                    append(v)
                    visited += 1
            v = u + W
            if grid[v] != 35:
                ov = other[v]
                if ov >= 0:
                    cand = nd + ov
                    if best is None or cand < best:
                        best = cand
                if dist[v] < 0:
                    dist[v] = nd
                    append(v)
                    visited += 1
            v = u - W
            if grid[v] != 35:
                ov = other[v]
                if ov >= 0:
                    cand = nd + ov
                    if best is None or cand < best:
                        best = cand
                if dist[v] < 0:
                    dist[v] = nd
                    append(v)
                    visited += 1
        if side_a:
            front_a = nxt
        else:
            front_b = nxt
    return best if best is not None else -1


# --------------------------------------------------------------------------
# Run-interval Dijkstra.
# Let G be the set of all run endpoint columns plus the S and E columns.
# The critical points of a run are G intersected with the run: every
# optimal path can be slid so its vertical moves happen at such columns,
# and extra points are harmless real cells. Horizontal edges join
# neighbouring points of a run (weight = column gap); vertical edges
# join equal columns in adjacent rows (weight 1). A* with the
# Manhattan heuristic. Returns None when the run structure is too rich.
# --------------------------------------------------------------------------

def _interval(rows, sr, sc, er, ec, cells):
    R = len(rows)
    runs = []
    endpoints = set()
    total_runs = 0
    for row in rows:
        rr = [(m.start(), m.end() - 1) for m in _RUN.finditer(row)]
        total_runs += len(rr)
        for lo, hi in rr:
            endpoints.add(lo)
            endpoints.add(hi)
        runs.append(rr)
    if total_runs > 9000 or total_runs * 6 > cells or len(endpoints) > 48:
        return None
    endpoints.add(sc)
    endpoints.add(ec)
    G = sorted(endpoints)
    run_los = [[lo for lo, hi in rr] for rr in runs]
    # Flatten points and precompute adjacency + heuristic.
    adj = []
    row_run_off = []
    run_pt_off = []
    run_index = []
    run_pts = []
    for r in range(R):
        row_run_off.append(len(run_pt_off))
        for lo, hi in runs[r]:
            pts = G[bisect.bisect_left(G, lo):bisect.bisect_right(G, hi)]
            run_pts.append(pts)
            base = len(adj)
            run_pt_off.append(base)
            run_index.append({x: j for j, x in enumerate(pts)})
            for j, x in enumerate(pts):
                edges = []
                if j > 0:
                    edges.append((base + j - 1, x - pts[j - 1]))
                if j + 1 < len(pts):
                    edges.append((base + j + 1, pts[j + 1] - x))
                adj.append(edges)
    # Vertical edges.
    gid = 0
    for r in range(R):
        for lo, hi in runs[r]:
            pts = run_pts[gid]
            base = run_pt_off[gid]
            for j, x in enumerate(pts):
                edges = adj[base + j]
                for rr in (r - 1, r + 1):
                    if 0 <= rr < R:
                        k = bisect.bisect_right(run_los[rr], x) - 1
                        if k >= 0 and runs[rr][k][0] <= x <= runs[rr][k][1]:
                            g2 = row_run_off[rr] + k
                            edges.append((run_pt_off[g2] + run_index[g2][x], 1))
            gid += 1

    def locate(r, c):
        i = bisect.bisect_right(run_los[r], c) - 1
        g = row_run_off[r] + i
        return run_pt_off[g] + run_index[g][c]

    s_pt = locate(sr, sc)
    e_pt = locate(er, ec)
    INF = 1 << 60
    dist_a = [INF] * len(adj)
    dist_b = [INF] * len(adj)
    dist_a[s_pt] = 0
    dist_b[e_pt] = 0
    heap_a = [(0, s_pt)]
    heap_b = [(0, e_pt)]
    push = heapq.heappush
    pop = heapq.heappop
    best = INF
    while heap_a and heap_b:
        if heap_a[0][0] + heap_b[0][0] >= best:
            break
        if heap_a[0][0] <= heap_b[0][0]:
            heap, dist, other = heap_a, dist_a, dist_b
        else:
            heap, dist, other = heap_b, dist_b, dist_a
        d, pid = pop(heap)
        if d != dist[pid]:
            continue
        if other[pid] < INF and d + other[pid] < best:
            best = d + other[pid]
        for nb, w in adj[pid]:
            nd = d + w
            if nd < dist[nb]:
                dist[nb] = nd
                push(heap, (nd, nb))
                if other[nb] < INF and nd + other[nb] < best:
                    best = nd + other[nb]
    return best if best < INF else -1


# --------------------------------------------------------------------------
# Away-step sweep over row bitmasks.
# Columns are oriented so sc <= ec; bit c of a row int is column c.
# --------------------------------------------------------------------------

def _sweep(rows, sr, sc, er, ec, kmax):
    R = len(rows)
    C = len(rows[0])
    if sc > ec:
        open_ = [int(r.translate(_TAB01), 2) for r in rows]
        sc, ec = C - 1 - sc, C - 1 - ec
    else:
        open_ = [int(r.translate(_TAB01)[::-1], 2) for r in rows]
    LM = (1 << (ec + 1)) - 1
    RM = ((1 << C) - 1) ^ ((1 << ec) - 1)
    masks = [None] * R
    X = [0] * R
    manh = abs(sr - er) + abs(sc - ec)
    ebit = 1 << ec

    def closure(seeds):
        for r in range(0, er + 1):
            new = seeds[r]
            if not new:
                continue
            new &= ~X[r]
            if not new:
                continue
            o = open_[r]
            xl = new & LM
            if xl:
                a = o & LM
                xl = (a & ~(a + xl)) | xl
            xr = new & RM
            if xr:
                om = o & RM
                for _ in range(10):
                    y = xr | ((xr >> 1) & om)
                    if y == xr:
                        break
                    xr = y
                else:
                    m = masks[r]
                    if m is None:
                        m = []
                        cur = o
                        s = 1
                        while s <= C:
                            m.append((s, cur))
                            cur = cur & (cur >> s)
                            s <<= 1
                        masks[r] = m
                    for s, mm in m:
                        xr |= (xr >> s) & mm & RM
            filled = (xl | xr) & ~X[r]
            if filled:
                X[r] |= filled
                if r < er:
                    seeds[r + 1] |= filled & open_[r + 1]
        for r in range(R - 1, er - 1, -1):
            new = seeds[r]
            if not new:
                continue
            new &= ~X[r]
            if not new:
                continue
            o = open_[r]
            xl = new & LM
            if xl:
                a = o & LM
                xl = (a & ~(a + xl)) | xl
            xr = new & RM
            if xr:
                om = o & RM
                for _ in range(10):
                    y = xr | ((xr >> 1) & om)
                    if y == xr:
                        break
                    xr = y
                else:
                    m = masks[r]
                    if m is None:
                        m = []
                        cur = o
                        s = 1
                        while s <= C:
                            m.append((s, cur))
                            cur = cur & (cur >> s)
                            s <<= 1
                        masks[r] = m
                    for s, mm in m:
                        xr |= (xr >> s) & mm & RM
            filled = (xl | xr) & ~X[r]
            if filled:
                X[r] |= filled
                if r > er:
                    seeds[r - 1] |= filled & open_[r - 1]

    seeds = [0] * R
    seeds[sr] = 1 << sc
    closure(seeds)
    if X[er] & ebit:
        return manh
    lo = min(sr, er)
    hi = max(sr, er)
    for k in range(1, kmax + 1):
        seeds = [0] * R
        rlo = lo - k
        if rlo < 0:
            rlo = 0
        rhi = hi + k
        if rhi > R - 1:
            rhi = R - 1
        any_seed = False
        for r in range(rlo, rhi + 1):
            x = X[r]
            if not x:
                continue
            cand = (((x & LM) >> 1) | ((x & RM) << 1)) & open_[r] & ~x
            if cand:
                seeds[r] |= cand
                any_seed = True
            if r >= er and r + 1 < R:
                cand = x & open_[r + 1] & ~X[r + 1]
                if cand:
                    seeds[r + 1] |= cand
                    any_seed = True
            if r <= er and r - 1 >= 0:
                cand = x & open_[r - 1] & ~X[r - 1]
                if cand:
                    seeds[r - 1] |= cand
                    any_seed = True
        if not any_seed:
            return -1
        closure(seeds)
        if X[er] & ebit:
            return manh + 2 * k
    return None


def _sweep_maybe_transposed(block, rows, sr, sc, er, ec, kmax):
    R = len(rows)
    C = len(rows[0])
    if R > C:
        trows = [block[c::C + 1] for c in range(C)]
        return _sweep(trows, sc, sr, ec, er, kmax)
    return _sweep(rows, sr, sc, er, ec, kmax)


# --------------------------------------------------------------------------
# Room-graph solver for perfect / looped lattices.
# Rooms sit on one parity class (pr, pc); pillar cells on the opposite
# class must be walls; corridor cells join neighbouring rooms.
# --------------------------------------------------------------------------

def _lattice_setup(rows):
    R = len(rows)
    C = len(rows[0])
    for pr in (1, 0):
        for pc in (1, 0):
            RH = (R - pr + 1) // 2
            RW = (C - pc + 1) // 2
            if RH < 2 or RW < 2:
                continue
            ok = True
            for i in range(RH):
                if b"#" in rows[pr + 2 * i][pc::2]:
                    ok = False
                    break
            if not ok:
                continue
            for r in range(pr ^ 1, R, 2):
                seg = rows[r][pc ^ 1::2].replace(b"S", b"#").replace(b"E", b"#")
                if seg.count(35) != len(seg):
                    ok = False
                    break
            if not ok:
                continue
            # Open edge cells beyond the outermost rooms would form an
            # outer ring the room graph does not model; reject those.
            for i in range(RH):
                r = pr + 2 * i
                if pc > 0 and rows[r][pc - 1] not in (35, 83, 69):
                    ok = False
                    break
                rc = pc + 2 * RW - 1
                if rc < C and rows[r][rc] not in (35, 83, 69):
                    ok = False
                    break
            if not ok:
                continue
            for j in range(RW):
                c = pc + 2 * j
                if pr > 0 and rows[pr - 1][c] not in (35, 83, 69):
                    ok = False
                    break
                rr = pr + 2 * RH - 1
                if rr < R and rows[rr][c] not in (35, 83, 69):
                    ok = False
                    break
            if not ok:
                continue
            adj = bytearray(RH * RW)
            south_rows = []
            for i in range(RH - 1):
                seg = rows[pr + 2 * i + 1][pc::2].translate(_TAB_BIN)
                south_rows.append(seg.replace(b"S", b"\x01").replace(b"E", b"\x01"))
            zeros = bytes(RW)
            for i in range(RH):
                seg = rows[pr + 2 * i][pc + 1::2][:RW - 1].translate(_TAB_BIN)
                east_raw = seg.replace(b"S", b"\x01").replace(b"E", b"\x01")
                east = east_raw + b"\x00"
                west = b"\x00" + east_raw
                south = south_rows[i] if i < RH - 1 else zeros
                north = south_rows[i - 1] if i > 0 else zeros
                v = (int.from_bytes(east, "little")
                     | (int.from_bytes(west, "little") << 1)
                     | (int.from_bytes(north, "little") << 2)
                     | (int.from_bytes(south, "little") << 3))
                adj[i * RW:(i + 1) * RW] = v.to_bytes(RW, "little")
            return pr, pc, RH, RW, adj
    return None


def _attach(rows, pr, pc, RW, tr, tc, or_, oc):
    """Flood from (tr, tc) through non-room cells to nearby rooms.

    Returns (dict room_id -> steps, direct_answer_or_None); the dict is
    None when the flood spreads too far for the lattice model.
    """
    R = len(rows)
    C = len(rows[0])

    def is_room(r, c):
        return r % 2 == pr and c % 2 == pc

    if is_room(tr, tc):
        return {((tr - pr) // 2) * RW + (tc - pc) // 2: 0}, None
    seen = {(tr, tc): 0}
    frontier = [(tr, tc)]
    rooms = {}
    while frontier:
        nxt = []
        for r, c in frontier:
            d = seen[(r, c)]
            for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                nr, nc = r + dr, c + dc
                if not (0 <= nr < R and 0 <= nc < C):
                    continue
                if rows[nr][nc] == 35 or (nr, nc) in seen:
                    continue
                if (nr, nc) == (or_, oc):
                    return rooms, d + 1
                seen[(nr, nc)] = d + 1
                if is_room(nr, nc):
                    rid = ((nr - pr) // 2) * RW + (nc - pc) // 2
                    if rid not in rooms or d + 1 < rooms[rid]:
                        rooms[rid] = d + 1
                else:
                    nxt.append((nr, nc))
        frontier = nxt
        if len(seen) > 64:
            return None, None
    return rooms, None


def _room_solve(rows, sr, sc, er, ec):
    setup = _lattice_setup(rows)
    if setup is None:
        return None
    pr, pc, RH, RW, adj = setup
    a_rooms, direct = _attach(rows, pr, pc, RW, sr, sc, er, ec)
    if direct is not None:
        return direct
    if a_rooms is None:
        return None
    b_rooms, direct = _attach(rows, pr, pc, RW, er, ec, sr, sc)
    if direct is not None:
        return direct
    if b_rooms is None:
        return None
    N = RH * RW
    dist_a = [-1] * N
    dist_b = [-1] * N
    front_a = {}
    front_b = {}
    best = None
    for rid, d in a_rooms.items():
        dist_a[rid] = d
        front_a.setdefault(d, []).append(rid)
    for rid, d in b_rooms.items():
        dist_b[rid] = d
        front_b.setdefault(d, []).append(rid)
        if dist_a[rid] >= 0:
            cand = dist_a[rid] + d
            if best is None or cand < best:
                best = cand

    def expand(front, dist, other, depth):
        nonlocal best
        cur = front.pop(depth)
        nd = depth + 2
        nxt = front.setdefault(nd, [])
        append = nxt.append
        for u in cur:
            mask = adj[u]
            if mask & 1:
                v = u + 1
                ov = other[v]
                if ov >= 0:
                    cand = nd + ov
                    if best is None or cand < best:
                        best = cand
                if dist[v] < 0:
                    dist[v] = nd
                    append(v)
            if mask & 2:
                v = u - 1
                ov = other[v]
                if ov >= 0:
                    cand = nd + ov
                    if best is None or cand < best:
                        best = cand
                if dist[v] < 0:
                    dist[v] = nd
                    append(v)
            if mask & 4:
                v = u - RW
                ov = other[v]
                if ov >= 0:
                    cand = nd + ov
                    if best is None or cand < best:
                        best = cand
                if dist[v] < 0:
                    dist[v] = nd
                    append(v)
            if mask & 8:
                v = u + RW
                ov = other[v]
                if ov >= 0:
                    cand = nd + ov
                    if best is None or cand < best:
                        best = cand
                if dist[v] < 0:
                    dist[v] = nd
                    append(v)
        if not nxt:
            del front[nd]

    da = min(front_a) if front_a else 1 << 60
    db = min(front_b) if front_b else 1 << 60
    while front_a or front_b:
        if best is not None and da + db >= best:
            break
        fa = len(front_a[da]) if front_a else 1 << 60
        fb = len(front_b[db]) if front_b else 1 << 60
        if fa <= fb:
            expand(front_a, dist_a, dist_b, da)
            da += 2
            while front_a and da not in front_a:
                da += 1
        else:
            expand(front_b, dist_b, dist_a, db)
            db += 2
            while front_b and db not in front_b:
                db += 1
    return best if best is not None else -1


# --------------------------------------------------------------------------
# Per-maze dispatch.
# --------------------------------------------------------------------------

def solve(block):
    nl = block.find(b"\n")
    C = nl if nl >= 0 else len(block)
    R = (len(block) + 1) // (C + 1)
    s = block.index(83)
    e = block.index(69)
    sr, sc = s // (C + 1), s % (C + 1)
    er, ec = e // (C + 1), e % (C + 1)
    manh = abs(sr - er) + abs(sc - ec)
    if manh == 1:
        return 1
    if R == 1:
        lo, hi = min(sc, ec), max(sc, ec)
        return manh if b"#" not in block[lo:hi + 1] else -1
    if C == 1:
        lo, hi = min(sr, er), max(sr, er)
        return manh if b"#" not in block[0::2][lo:hi + 1] else -1
    # L-shaped monotone shortcuts on the flat bytes.
    lo_c, hi_c = min(sc, ec), max(sc, ec)
    lo_r, hi_r = min(sr, er), max(sr, er)
    if b"#" not in block[sr * (C + 1) + lo_c:sr * (C + 1) + hi_c + 1]:
        if b"#" not in block[ec::C + 1][lo_r:hi_r + 1]:
            return manh
    if b"#" not in block[er * (C + 1) + lo_c:er * (C + 1) + hi_c + 1]:
        if b"#" not in block[sc::C + 1][lo_r:hi_r + 1]:
            return manh
    cells = R * C
    rows = None
    if cells <= 2500 or min(R, C) <= 4:
        rows = block.split(b"\n")
        if cells <= 2500:
            return _bidir_cell(rows, sr, sc, er, ec)
        ans = _bidir_cell(rows, sr, sc, er, ec, budget=1600)
        if ans is not None:
            return ans
        return _bidir_cell(rows, sr, sc, er, ec)
    # Sample rows (parity-mixed) for density / run structure.
    walls = 0
    run_count = 0
    nsample = 0
    sample_idx = []
    for i in range(4):
        base = ((2 * i + 1) * R) // 8
        sample_idx.append(base if base % 2 == 0 else base + 1)
        sample_idx.append(base + 1 if base % 2 == 0 else base)
    for r in sample_idx:
        r = min(max(r, 1), R - 2)
        row = block[r * (C + 1):r * (C + 1) + C]
        nsample += 1
        walls += row.count(35)
        run_count += (row.count(b"#.") + row.count(b"#S") + row.count(b"#E")
                      + (row[0] != 35))
    dens = walls / (nsample * C)
    runs_per_row = run_count / nsample
    # Interval graph when rows are run-sparse with few endpoint columns.
    if runs_per_row <= 8:
        endpoints = set()
        for r in sample_idx:
            r = min(max(r, 1), R - 2)
            row = block[r * (C + 1):r * (C + 1) + C]
            for m in _RUN.finditer(row):
                endpoints.add(m.start())
                endpoints.add(m.end() - 1)
        if len(endpoints) > 14:
            endpoints = None
    else:
        endpoints = None
    if endpoints is not None:
        rows = block.split(b"\n")
        if dens <= 0.08:
            ans = _sweep_maybe_transposed(block, rows, sr, sc, er, ec, 2)
            if ans is not None:
                return ans
        ans = _interval(rows, sr, sc, er, ec, cells)
        if ans is not None:
            return ans
    elif dens < 0.36:
        # Possibly a transposed serpentine / wall structure.
        col_runs = 0
        ncols = 0
        col_idx = []
        for i in range(4):
            base = ((2 * i + 1) * C) // 8
            col_idx.append(base if base % 2 == 0 else base + 1)
            col_idx.append(base + 1 if base % 2 == 0 else base)
        for c in col_idx:
            c = min(max(c, 1), C - 2)
            ncols += 1
            col = block[c::C + 1]
            col_runs += (col.count(b"#.") + col.count(b"#S") + col.count(b"#E")
                         + (col[0] != 35))
        col_endpoints = set()
        if col_runs / ncols <= 8:
            for c in col_idx:
                c = min(max(c, 1), C - 2)
                col = block[c::C + 1]
                for m in _RUN.finditer(col):
                    col_endpoints.add(m.start())
                    col_endpoints.add(m.end() - 1)
        if col_runs / ncols <= 8 and len(col_endpoints) <= 14:
            trows = [block[c::C + 1] for c in range(C)]
            ans = _interval(trows, sc, sr, ec, er, cells)
            if ans is not None:
                return ans
    if rows is None:
        rows = block.split(b"\n")
    # Perfect / looped lattice.
    if 0.36 <= dens <= 0.57 and runs_per_row > 8:
        if dens < 0.485:
            kmax_lat = 6 if dens < 0.46 else 3
            ans = _sweep_maybe_transposed(block, rows, sr, sc, er, ec, kmax_lat)
            if ans is not None:
                return ans
        ans = _room_solve(rows, sr, sc, er, ec)
        if ans is not None:
            return ans
    # Small-component probe before an expensive sweep.
    if dens >= 0.30:
        ans = _bidir_cell(rows, sr, sc, er, ec, budget=1600)
        if ans is not None:
            return ans
    # Away-step sweep with a density-tuned away budget.
    if dens <= 0.20:
        kmax = 8
    elif dens <= 0.27:
        kmax = 10
    elif dens <= 0.31:
        kmax = 16
    elif dens <= 0.38:
        kmax = 28
    elif dens <= 0.46:
        kmax = 4
    elif dens <= 0.52:
        kmax = 2
    else:
        kmax = 6
    ans = _sweep_maybe_transposed(block, rows, sr, sc, er, ec, kmax)
    if ans is not None:
        return ans
    return _bidir_cell(rows, sr, sc, er, ec)


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    names = [n for n in os.listdir(in_dir) if n.endswith(".in")]
    names.sort()
    for name in names:
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read()
        blocks = [b for b in data.rstrip(b"\n").split(b"\n\n") if b]
        answers = [str(solve(b)) for b in blocks]
        out_name = name[:-3] + ".out"
        with open(os.path.join(out_dir, out_name), "w") as fh:
            fh.write("\n".join(answers) + "\n")


if __name__ == "__main__":
    main()
