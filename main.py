"""Fastest Python maze shortest-path solver (v7).

Per maze, cheapest exact proof first:
  1. Straight / L-shaped monotone shortcuts on the flat bytes.
  2. Run-interval Dijkstra when rows hold few open runs whose endpoints
     use few distinct columns (serpentines, wall lines, closed rooms).
  3. Away-step sweep over row bitmasks: A_k is the set of cells reachable
     with at most k steps that increase the Manhattan distance to E.
     E in A_k proves the answer is manh + 2k; a stable A_k proves -1.
  4. Room-graph bidirectional BFS for verified perfect/looped lattices,
     expanding through a per-mask neighbour-offset table.
  5. Whole-grid bitmask bidirectional BFS for small/medium grids and
     long twisting paths; a budgeted dict probe for tiny components;
     lean bidirectional cell BFS as the exact fallback.
Only `os` is imported up front; `heapq` loads lazily inside the interval
solver so runs that never need it do not pay its import cost.
"""

import os

# Translate tables: open cells (. S E) -> '1' / 1, everything else -> '0' / 0.
_t = bytearray(b"0" * 256)
for _ch in b".SE":
    _t[_ch] = 49
_TAB01 = bytes(_t)
_t = bytearray(256)
for _ch in b".SE":
    _t[_ch] = 1
_TAB_BIN = bytes(_t)
del _t, _ch


def _runs(row):
    """Open runs of a row as (lo, hi) pairs, via C-speed find loops."""
    t = row.translate(_TAB_BIN)
    out = []
    pos = t.find(b"\x01")
    while pos >= 0:
        end = t.find(b"\x00", pos)
        if end < 0:
            end = len(t)
        out.append((pos, end - 1))
        pos = t.find(b"\x01", end)
    return out


def _runs_plain(row):
    """Runs of a row holding only '#' and '.' (no S/E): find loops on
    the raw bytes, no translate allocation."""
    out = []
    pos = row.find(46)
    while pos >= 0:
        end = row.find(35, pos)
        if end < 0:
            end = len(row)
        out.append((pos, end - 1))
        pos = row.find(46, end)
    return out


# --------------------------------------------------------------------------
# Bidirectional BFS over cells. The flat block with newlines turned into
# walls is already a padded grid: the newline column guards left/right,
# one added wall row guards top and bottom. One signed distance array:
# side A stores depth+1, side B stores -(depth+1), 0 is unvisited.
# --------------------------------------------------------------------------

def _bidir(block, R, C, sr, sc, er, ec):
    W = C + 1
    grid = b"#" * W + block.replace(b"\n", b"#") + b"#" * W
    s = (sr + 1) * W + sc
    e = (er + 1) * W + ec
    dist = [0] * len(grid)
    dist[s] = 1
    dist[e] = -1
    front_a = [s]
    front_b = [e]
    da = db = 0
    best = None
    while front_a and front_b:
        if best is not None and da + db >= best:
            break
        if len(front_a) <= len(front_b):
            front, depth, pos = front_a, da, True
            da += 1
            side_a = True
        else:
            front, depth, pos = front_b, db, False
            db += 1
            side_a = False
        nd = depth + 1
        stamp = nd + 1 if pos else -(nd + 1)
        nxt = []
        append = nxt.append
        for u in front:
            v = u + 1
            if grid[v] != 35:
                dv = dist[v]
                if dv == 0:
                    dist[v] = stamp
                    append(v)
                elif (dv > 0) != pos:
                    cand = nd + abs(dv) - 1
                    if best is None or cand < best:
                        best = cand
            v = u - 1
            if grid[v] != 35:
                dv = dist[v]
                if dv == 0:
                    dist[v] = stamp
                    append(v)
                elif (dv > 0) != pos:
                    cand = nd + abs(dv) - 1
                    if best is None or cand < best:
                        best = cand
            v = u + W
            if grid[v] != 35:
                dv = dist[v]
                if dv == 0:
                    dist[v] = stamp
                    append(v)
                elif (dv > 0) != pos:
                    cand = nd + abs(dv) - 1
                    if best is None or cand < best:
                        best = cand
            v = u - W
            if grid[v] != 35:
                dv = dist[v]
                if dv == 0:
                    dist[v] = stamp
                    append(v)
                elif (dv > 0) != pos:
                    cand = nd + abs(dv) - 1
                    if best is None or cand < best:
                        best = cand
        if side_a:
            front_a = nxt
        else:
            front_b = nxt
    return best if best is not None else -1


def _bit_bidir(block, R, C, sr, sc, er, ec):
    """Bidirectional BFS with whole-grid bitmask frontiers. Bit i of the
    mask is flat cell i (stride C+1); the newline column is a wall guard
    between rows. Cost is levels x grid-bits in C, not visited cells in
    Python, so it wins on small/medium grids and long twisting paths."""
    W = C + 1
    open_mask = int(block.translate(_TAB01)[::-1], 2)
    fa = 1 << (sr * W + sc)
    fb = 1 << (er * W + ec)
    va, vb = fa, fb
    da = db = 0
    while fa and fb:
        fa = ((fa << 1) | (fa >> 1) | (fa << W) | (fa >> W)) & open_mask & ~va
        da += 1
        if fa & vb:
            return da + db
        va |= fa
        if not fa:
            break
        fb = ((fb << 1) | (fb >> 1) | (fb << W) | (fb >> W)) & open_mask & ~vb
        db += 1
        if fb & va:
            return da + db
        vb |= fb
    return -1


def _probe(block, R, C, sr, sc, er, ec, budget):
    """Dict-based bidirectional probe: no big distance array to allocate
    when only a small component will be explored. None past the budget."""
    W = C + 1
    grid = b"#" * W + block.replace(b"\n", b"#") + b"#" * W
    s = (sr + 1) * W + sc
    e = (er + 1) * W + ec
    dist = {s: 1, e: -1}
    get = dist.get
    front_a = [s]
    front_b = [e]
    da = db = 0
    best = None
    while front_a and front_b:
        if best is not None and da + db >= best:
            break
        if len(dist) > budget:
            return None
        if len(front_a) <= len(front_b):
            front, depth, pos = front_a, da, True
            da += 1
            side_a = True
        else:
            front, depth, pos = front_b, db, False
            db += 1
            side_a = False
        nd = depth + 1
        stamp = nd + 1 if pos else -(nd + 1)
        nxt = []
        append = nxt.append
        for u in front:
            v = u + 1
            if grid[v] != 35:
                dv = get(v, 0)
                if dv == 0:
                    dist[v] = stamp
                    append(v)
                elif (dv > 0) != pos:
                    cand = nd + abs(dv) - 1
                    if best is None or cand < best:
                        best = cand
            v = u - 1
            if grid[v] != 35:
                dv = get(v, 0)
                if dv == 0:
                    dist[v] = stamp
                    append(v)
                elif (dv > 0) != pos:
                    cand = nd + abs(dv) - 1
                    if best is None or cand < best:
                        best = cand
            v = u + W
            if grid[v] != 35:
                dv = get(v, 0)
                if dv == 0:
                    dist[v] = stamp
                    append(v)
                elif (dv > 0) != pos:
                    cand = nd + abs(dv) - 1
                    if best is None or cand < best:
                        best = cand
            v = u - W
            if grid[v] != 35:
                dv = get(v, 0)
                if dv == 0:
                    dist[v] = stamp
                    append(v)
                elif (dv > 0) != pos:
                    cand = nd + abs(dv) - 1
                    if best is None or cand < best:
                        best = cand
        if side_a:
            front_a = nxt
        else:
            front_b = nxt
    return best if best is not None else -1


# --------------------------------------------------------------------------
# Run-interval Dijkstra (bidirectional). Critical points of a run are
# the global endpoint columns inside it; horizontal edges join
# neighbouring points (weight = column gap), vertical edges join equal
# columns in adjacent rows (weight 1). None when structure is too rich.
# --------------------------------------------------------------------------

def _interval(rows, sr, sc, er, ec, cells):
    R = len(rows)
    runs = []
    endpoints = set()
    total_runs = 0
    for r, row in enumerate(rows):
        rr = _runs(row) if r == sr or r == er else _runs_plain(row)
        total_runs += len(rr)
        if total_runs > 9000:
            return None
        for lo, hi in rr:
            endpoints.add(lo)
            endpoints.add(hi)
        if len(endpoints) > 48:
            return None
        runs.append(rr)
    if total_runs * 6 > cells:
        return None
    endpoints.add(sc)
    endpoints.add(ec)
    G = sorted(endpoints)
    gidx = {x: i for i, x in enumerate(G)}
    # Flatten points into parallel arrays; vertical links come from the
    # previous row's column map, so no global point dict is needed.
    left_id = []
    left_w = []
    right_id = []
    right_w = []
    up_id = []
    down_id = []
    s_pt = e_pt = -1
    pid = -1
    prev_map = {}
    for r in range(R):
        cur_map = {}
        for lo, hi in runs[r]:
            pts = G[gidx[lo]:gidx[hi] + 1]
            last = len(pts) - 1
            for j, x in enumerate(pts):
                pid += 1
                cur_map[x] = pid
                if j > 0:
                    left_id.append(pid - 1)
                    left_w.append(x - pts[j - 1])
                else:
                    left_id.append(-1)
                    left_w.append(0)
                if j < last:
                    right_id.append(pid + 1)
                    right_w.append(pts[j + 1] - x)
                else:
                    right_id.append(-1)
                    right_w.append(0)
                up = prev_map.get(x, -1)
                up_id.append(up)
                down_id.append(-1)
                if up >= 0:
                    down_id[up] = pid
                if r == sr and x == sc:
                    s_pt = pid
                if r == er and x == ec:
                    e_pt = pid
        prev_map = cur_map
    import heapq
    n = pid + 1
    INF = 1 << 60
    dist_a = [INF] * n
    dist_b = [INF] * n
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
        ov = other[pid]
        if ov < INF and d + ov < best:
            best = d + ov
        nb = left_id[pid]
        if nb >= 0:
            nd = d + left_w[pid]
            if nd < dist[nb]:
                dist[nb] = nd
                push(heap, (nd, nb))
                ov = other[nb]
                if ov < INF and nd + ov < best:
                    best = nd + ov
        nb = right_id[pid]
        if nb >= 0:
            nd = d + right_w[pid]
            if nd < dist[nb]:
                dist[nb] = nd
                push(heap, (nd, nb))
                ov = other[nb]
                if ov < INF and nd + ov < best:
                    best = nd + ov
        nb = up_id[pid]
        if nb >= 0:
            nd = d + 1
            if nd < dist[nb]:
                dist[nb] = nd
                push(heap, (nd, nb))
                ov = other[nb]
                if ov < INF and nd + ov < best:
                    best = nd + ov
        nb = down_id[pid]
        if nb >= 0:
            nd = d + 1
            if nd < dist[nb]:
                dist[nb] = nd
                push(heap, (nd, nb))
                ov = other[nb]
                if ov < INF and nd + ov < best:
                    best = nd + ov
    return best if best < INF else -1


# --------------------------------------------------------------------------
# Away-step sweep over row bitmasks. Columns are oriented so sc <= ec;
# bit c of a row int is column c. The toward-closure fills each row
# toward E (arithmetic fill on the left side, doubling shifts on the
# right) and propagates seeds row by row toward E's row, scanning
# only the row band that can hold seeds at each away budget.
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

    def closure(seeds, rlo, rhi):
        for r in range(rlo, er + 1):
            new = seeds[r]
            if not new:
                continue
            new &= ~X[r]
            if not new:
                continue
            xl = new & LM
            if xl:
                a = open_[r] & LM
                xl = (a & ~(a + xl)) | xl
            xr = new & RM
            if xr:
                om = open_[r] & RM
                for _ in range(8):
                    y = xr | ((xr >> 1) & om)
                    if y == xr:
                        break
                    xr = y
                else:
                    m = masks[r]
                    if m is None:
                        m = []
                        cur = open_[r]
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
        for r in range(rhi, er - 1, -1):
            new = seeds[r]
            if not new:
                continue
            new &= ~X[r]
            if not new:
                continue
            xl = new & LM
            if xl:
                a = open_[r] & LM
                xl = (a & ~(a + xl)) | xl
            xr = new & RM
            if xr:
                om = open_[r] & RM
                for _ in range(8):
                    y = xr | ((xr >> 1) & om)
                    if y == xr:
                        break
                    xr = y
                else:
                    m = masks[r]
                    if m is None:
                        m = []
                        cur = open_[r]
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

    lo = min(sr, er)
    hi = max(sr, er)
    seeds = [0] * R
    seeds[sr] = 1 << sc
    closure(seeds, lo, hi)
    if X[er] & ebit:
        return manh
    for k in range(1, kmax + 1):
        rlo = lo - k
        if rlo < 0:
            rlo = 0
        rhi = hi + k
        if rhi > R - 1:
            rhi = R - 1
        seeds = [0] * R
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
        closure(seeds, rlo, rhi)
        if X[er] & ebit:
            return manh + 2 * k
    return None


def _sweep_t(block, rows, sr, sc, er, ec, kmax):
    R = len(rows)
    C = len(rows[0])
    if R > C:
        trows = [block[c::C + 1] for c in range(C)]
        return _sweep(trows, sc, sr, ec, er, kmax)
    return _sweep(rows, sr, sc, er, ec, kmax)


# --------------------------------------------------------------------------
# Room-graph solver for perfect / looped lattices. Rooms sit on one
# parity class; corridors between them are edges of length two.
# Verification and adjacency use whole-join byte scans, and the BFS
# expands through a neighbour-offset table indexed by adjacency mask,
# so it only iterates edges that exist.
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
            room_rows = rows[pr::2][:RH]
            if any(35 in r[pc::2] for r in room_rows[:4]):
                continue
            if 35 in b"".join(r[pc::2] for r in room_rows):
                continue
            pillar = b"".join(rows[r][pc ^ 1::2] for r in range(pr ^ 1, R, 2))
            if pillar.count(35) + pillar.count(83) + pillar.count(69) != len(pillar):
                continue
            ok = True
            if pc > 0:
                seg = bytes(r[pc - 1] for r in room_rows)
                if seg.count(35) + seg.count(83) + seg.count(69) != len(seg):
                    ok = False
            rc = pc + 2 * RW - 1
            if ok and rc < C:
                seg = bytes(r[rc] for r in room_rows)
                if seg.count(35) + seg.count(83) + seg.count(69) != len(seg):
                    ok = False
            if ok and pr > 0:
                seg = rows[pr - 1][pc::2]
                if seg.count(35) + seg.count(83) + seg.count(69) != len(seg):
                    ok = False
            rr = pr + 2 * RH - 1
            if ok and rr < R:
                seg = rows[rr][pc::2]
                if seg.count(35) + seg.count(83) + seg.count(69) != len(seg):
                    ok = False
            if not ok:
                continue
            east = bytearray()
            south = bytearray()
            for i in range(RH):
                east += rows[pr + 2 * i][pc + 1::2][:RW - 1].translate(_TAB_BIN)
                east += b"\x00"
                if i < RH - 1:
                    south += rows[pr + 2 * i + 1][pc::2].translate(_TAB_BIN)
            south += bytes(RW)
            west = bytearray(RH * RW)
            west[1:] = east[:-1]
            for i in range(RH):
                west[i * RW] = 0
            north = bytearray(RH * RW)
            north[RW:] = south[:-RW]
            v = (int.from_bytes(east, "little")
                 | (int.from_bytes(west, "little") << 1)
                 | (int.from_bytes(north, "little") << 2)
                 | (int.from_bytes(south, "little") << 3))
            adj = bytearray(v.to_bytes(RH * RW, "little"))
            return pr, pc, RH, RW, adj
    return None


def _attach(rows, pr, pc, RW, tr, tc, or_, oc):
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
            for nr, nc in ((r + 1, c), (r - 1, c), (r, c + 1), (r, c - 1)):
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
    # Neighbour offsets per adjacency mask (1=E, 2=W, 4=N, 8=S).
    off_tab = []
    for mask in range(16):
        offs = []
        if mask & 1:
            offs.append(1)
        if mask & 2:
            offs.append(-1)
        if mask & 4:
            offs.append(-RW)
        if mask & 8:
            offs.append(RW)
        off_tab.append(tuple(offs))
    # Fast path: uniform attach depth per side (the usual room/corridor
    # endpoints) -> two-front BFS on one signed distance array.
    da0 = next(iter(a_rooms.values())) if a_rooms else None
    db0 = next(iter(b_rooms.values())) if b_rooms else None
    if (da0 is not None and db0 is not None
            and all(d == da0 for d in a_rooms.values())
            and all(d == db0 for d in b_rooms.values())):
        dist = [0] * (RH * RW)
        front_a = list(a_rooms)
        front_b = list(b_rooms)
        for rid in front_a:
            dist[rid] = da0 + 1
        best = None
        for rid in front_b:
            dv = dist[rid]
            if dv:
                cand = dv - 1 + db0
                if best is None or cand < best:
                    best = cand
            dist[rid] = -(db0 + 1)
        da, db = da0, db0
        while front_a and front_b:
            if best is not None and da + db >= best:
                break
            if len(front_a) <= len(front_b):
                front, depth, pos = front_a, da, True
                da += 2
                side_a = True
            else:
                front, depth, pos = front_b, db, False
                db += 2
                side_a = False
            nd = depth + 2
            stamp = nd + 1 if pos else -(nd + 1)
            nxt = []
            append = nxt.append
            for u in front:
                for off in off_tab[adj[u]]:
                    v = u + off
                    dv = dist[v]
                    if dv == 0:
                        dist[v] = stamp
                        append(v)
                    elif (dv > 0) != pos:
                        cand = nd + abs(dv) - 1
                        if best is None or cand < best:
                            best = cand
            if side_a:
                front_a = nxt
            else:
                front_b = nxt
        return best if best is not None else -1
    N = RH * RW
    dist_a = [-1] * N
    dist_b = [-1] * N
    fronts_a = [[]]
    fronts_b = [[]]
    best = None
    base_a = min(a_rooms.values()) if a_rooms else 0
    base_b = min(b_rooms.values()) if b_rooms else 0
    for rid, d in a_rooms.items():
        dist_a[rid] = d
        step = (d - base_a) // 2
        while len(fronts_a) <= step:
            fronts_a.append([])
        fronts_a[step].append(rid)
    for rid, d in b_rooms.items():
        dist_b[rid] = d
        step = (d - base_b) // 2
        while len(fronts_b) <= step:
            fronts_b.append([])
        fronts_b[step].append(rid)
        if dist_a[rid] >= 0:
            cand = dist_a[rid] + d
            if best is None or cand < best:
                best = cand
    ta = tb = 0
    while ta < len(fronts_a) or tb < len(fronts_b):
        da = base_a + 2 * ta if ta < len(fronts_a) else 1 << 60
        db = base_b + 2 * tb if tb < len(fronts_b) else 1 << 60
        if best is not None and da + db >= best:
            break
        fa = len(fronts_a[ta]) if ta < len(fronts_a) else 1 << 60
        fb = len(fronts_b[tb]) if tb < len(fronts_b) else 1 << 60
        if fa <= fb:
            fronts, dist, other, depth = fronts_a, dist_a, dist_b, da
            step = ta
            ta += 1
        else:
            fronts, dist, other, depth = fronts_b, dist_b, dist_a, db
            step = tb
            tb += 1
        cur = fronts[step]
        if not cur:
            continue
        nd = depth + 2
        while len(fronts) <= step + 1:
            fronts.append([])
        nxt = fronts[step + 1]
        append = nxt.append
        for u in cur:
            for off in off_tab[adj[u]]:
                v = u + off
                ov = other[v]
                if ov >= 0:
                    cand = nd + ov
                    if best is None or cand < best:
                        best = cand
                if dist[v] < 0:
                    dist[v] = nd
                    append(v)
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
    sr, sc = divmod(s, C + 1)
    er, ec = divmod(e, C + 1)
    manh = abs(sr - er) + abs(sc - ec)
    if manh == 1:
        return 1
    if R == 1:
        lo, hi = min(sc, ec), max(sc, ec)
        return manh if b"#" not in block[lo:hi + 1] else -1
    if C == 1:
        lo, hi = min(sr, er), max(sr, er)
        return manh if b"#" not in block[0::2][lo:hi + 1] else -1
    lo_c, hi_c = min(sc, ec), max(sc, ec)
    lo_r, hi_r = min(sr, er), max(sr, er)
    if b"#" not in block[sr * (C + 1) + lo_c:sr * (C + 1) + hi_c + 1]:
        if b"#" not in block[ec::C + 1][lo_r:hi_r + 1]:
            return manh
    if b"#" not in block[er * (C + 1) + lo_c:er * (C + 1) + hi_c + 1]:
        if b"#" not in block[sc::C + 1][lo_r:hi_r + 1]:
            return manh
    cells = R * C
    if cells <= 2500:
        if cells >= 100:
            return _bit_bidir(block, R, C, sr, sc, er, ec)
        return _bidir(block, R, C, sr, sc, er, ec)
    if min(R, C) <= 4:
        ans = _probe(block, R, C, sr, sc, er, ec, 1600)
        if ans is not None:
            return ans
        return _bidir(block, R, C, sr, sc, er, ec)
    # Sample rows (parity-mixed) for density / run structure.
    walls = 0
    run_count = 0
    sample_idx = []
    for i in range(4):
        base = ((2 * i + 1) * R) // 8
        sample_idx.append(base if base % 2 == 0 else base + 1)
        sample_idx.append(base + 1 if base % 2 == 0 else base)
    rows_sample = []
    for r in sample_idx:
        r = min(max(r, 1), R - 2)
        row = block[r * (C + 1):r * (C + 1) + C]
        rows_sample.append(row)
        walls += row.count(35)
        run_count += (row.count(b"#.") + row.count(b"#S") + row.count(b"#E")
                      + (row[0] != 35))
    nsample = len(rows_sample)
    dens = walls / (nsample * C)
    runs_per_row = run_count / nsample
    rows = None
    if runs_per_row <= 8:
        endpoints = set()
        for row in rows_sample:
            for lo, hi in _runs(row):
                endpoints.add(lo)
                endpoints.add(hi)
        if len(endpoints) > 14:
            endpoints = None
    else:
        endpoints = None
    if endpoints is not None:
        rows = block.split(b"\n")
        # Low density: a short sweep often proves the answer (open
        # grids, wall lines, a door on the monotone route) for less
        # than the interval graph build.
        if dens <= 0.08:
            ans = _sweep_t(block, rows, sr, sc, er, ec, 2)
            if ans is not None:
                return ans
        ans = _interval(rows, sr, sc, er, ec, cells)
        if ans is not None:
            return ans
    elif dens < 0.36:
        col_runs = 0
        col_idx = []
        for i in range(4):
            base = ((2 * i + 1) * C) // 8
            col_idx.append(base if base % 2 == 0 else base + 1)
            col_idx.append(base + 1 if base % 2 == 0 else base)
        cols_sample = []
        for c in col_idx:
            c = min(max(c, 1), C - 2)
            col = block[c::C + 1]
            cols_sample.append(col)
            col_runs += (col.count(b"#.") + col.count(b"#S") + col.count(b"#E")
                         + (col[0] != 35))
        if col_runs / len(cols_sample) <= 8:
            col_endpoints = set()
            for col in cols_sample:
                for lo, hi in _runs(col):
                    col_endpoints.add(lo)
                    col_endpoints.add(hi)
            if len(col_endpoints) <= 14:
                trows = [block[c::C + 1] for c in range(C)]
                ans = _interval(trows, sc, sr, ec, er, cells)
                if ans is not None:
                    return ans
    if rows is None:
        rows = block.split(b"\n")
    if 0.36 <= dens <= 0.57 and runs_per_row > 8:
        if dens < 0.485:
            kmax_lat = 10 if dens < 0.42 else 8 if dens < 0.46 else 3
            ans = _sweep_t(block, rows, sr, sc, er, ec, kmax_lat)
            if ans is not None:
                return ans
        ans = _room_solve(rows, sr, sc, er, ec)
        if ans is not None:
            return ans
    # Small-component probe before an expensive sweep: a tiny budget
    # catches enclosed endpoints almost free; dense grids get more.
    if dens >= 0.34:
        ans = _probe(block, R, C, sr, sc, er, ec, 400)
        if ans is not None:
            return ans
    elif dens >= 0.15:
        ans = _probe(block, R, C, sr, sc, er, ec, 64)
        if ans is not None:
            return ans
    if dens <= 0.08:
        kmax = 8
    elif dens <= 0.20:
        kmax = 20
    elif dens <= 0.27:
        kmax = 32
    elif dens <= 0.31:
        kmax = 36
    elif dens <= 0.38:
        kmax = 40
    elif dens <= 0.46:
        kmax = 6
    elif dens <= 0.52:
        kmax = 3
    else:
        kmax = 8
    # Cap by shape: sweep cost per k grows with the smaller side.
    small_side = min(R, C)
    if small_side >= 250 and kmax > 24:
        kmax = 24
    elif small_side >= 150 and kmax > 32:
        kmax = 32
    ans = _sweep_t(block, rows, sr, sc, er, ec, kmax)
    if ans is not None:
        return ans
    # Sweep failed: long twisting path or large separate components.
    # Bitmask frontiers beat per-cell Python there, except on very
    # dense grids whose components are tiny (cell BFS exhausts fast)
    # and corridor mazes with huge level counts (interval/room above).
    if cells >= 6000 and dens <= 0.52 and runs_per_row >= 3:
        return _bit_bidir(block, R, C, sr, sc, er, ec)
    return _bidir(block, R, C, sr, sc, er, ec)


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    names = sorted(n for n in os.listdir(in_dir) if n.endswith(".in"))
    for name in names:
        with open(os.path.join(in_dir, name), "rb") as fh:
            data = fh.read()
        blocks = [b for b in data.rstrip(b"\n").split(b"\n\n") if b]
        answers = [str(solve(b)) for b in blocks]
        with open(os.path.join(out_dir, name[:-3] + ".out"), "w") as fh:
            fh.write("\n".join(answers) + "\n")


if __name__ == "__main__":
    main()
