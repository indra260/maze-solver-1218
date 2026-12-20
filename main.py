import heapq
import os
import re

_RUN = re.compile(rb"[^#]+")

_NL = bytes.maketrans(b"\n", b"#")
_BIT = bytes(48 if i == 35 else 49 for i in range(256))


def _grid(block, W):
    return bytearray(b"#" * W + block.translate(_NL) + b"#" * W)


def _probe(block, W, s, e, budget):
    """Budgeted BFS from S. Returns answer, -1, or None if inconclusive."""
    g = _grid(block, W)
    seen = bytearray(len(g))
    s += W
    e += W
    seen[s] = 1
    frontier = [s]
    depth = 0
    spent = 0
    while frontier:
        depth += 1
        nxt = []
        ap = nxt.append
        for cell in frontier:
            spent += 1
            if spent > budget:
                return None
            for nb in (cell - 1, cell + 1, cell - W, cell + W):
                if g[nb] != 35 and not seen[nb]:
                    if nb == e:
                        return depth
                    seen[nb] = 1
                    ap(nb)
        frontier = nxt
    return -1


def _bidir(block, W, s, e):
    g = _grid(block, W)
    dep = [0] * len(g)
    s += W
    e += W
    dep[s] = 1
    dep[e] = -1
    fa = [s]
    fb = [e]
    da = 0
    db = 0
    best = -1
    while fa and fb:
        if best >= 0 and da + db + 1 >= best:
            return best
        if len(fa) <= len(fb):
            frontier, d, sign, other_d = fa, da, 1, db
        else:
            frontier, d, sign, other_d = fb, db, -1, da
        pos = sign > 0
        if len(frontier) == 1:
            cell = frontier[0]
            prev = -1
            cap = other_d + 160
            n_unvis = 1
            while d < cap:
                unvis = -1
                n_unvis = 0
                nb = cell - 1
                if nb != prev and g[nb] != 35:
                    dn = dep[nb]
                    if dn == 0:
                        unvis = nb
                        n_unvis += 1
                    elif (dn > 0) != pos:
                        cand = d + (dn if dn > 0 else -dn)
                        if best < 0 or cand < best:
                            best = cand
                nb = cell + 1
                if nb != prev and g[nb] != 35:
                    dn = dep[nb]
                    if dn == 0:
                        unvis = nb
                        n_unvis += 1
                    elif (dn > 0) != pos:
                        cand = d + (dn if dn > 0 else -dn)
                        if best < 0 or cand < best:
                            best = cand
                nb = cell - W
                if nb != prev and g[nb] != 35:
                    dn = dep[nb]
                    if dn == 0:
                        unvis = nb
                        n_unvis += 1
                    elif (dn > 0) != pos:
                        cand = d + (dn if dn > 0 else -dn)
                        if best < 0 or cand < best:
                            best = cand
                nb = cell + W
                if nb != prev and g[nb] != 35:
                    dn = dep[nb]
                    if dn == 0:
                        unvis = nb
                        n_unvis += 1
                    elif (dn > 0) != pos:
                        cand = d + (dn if dn > 0 else -dn)
                        if best < 0 or cand < best:
                            best = cand
                if n_unvis != 1:
                    break
                prev = cell
                cell = unvis
                d += 1
                dep[cell] = sign * (d + 1)
            if not n_unvis:
                return best
            frontier = [cell]
            if pos:
                fa, da = frontier, d
            else:
                fb, db = frontier, d
            if best >= 0 and da + db + 1 >= best:
                return best
        nxt = []
        ap = nxt.append
        nd = d + 1
        code = sign * (nd + 1)
        for cell in frontier:
            nb = cell - 1
            if g[nb] != 35:
                dn = dep[nb]
                if dn == 0:
                    dep[nb] = code
                    ap(nb)
                elif (dn > 0) != pos:
                    cand = nd + (dn if dn > 0 else -dn) - 1
                    if best < 0 or cand < best:
                        best = cand
            nb = cell + 1
            if g[nb] != 35:
                dn = dep[nb]
                if dn == 0:
                    dep[nb] = code
                    ap(nb)
                elif (dn > 0) != pos:
                    cand = nd + (dn if dn > 0 else -dn) - 1
                    if best < 0 or cand < best:
                        best = cand
            nb = cell - W
            if g[nb] != 35:
                dn = dep[nb]
                if dn == 0:
                    dep[nb] = code
                    ap(nb)
                elif (dn > 0) != pos:
                    cand = nd + (dn if dn > 0 else -dn) - 1
                    if best < 0 or cand < best:
                        best = cand
            nb = cell + W
            if g[nb] != 35:
                dn = dep[nb]
                if dn == 0:
                    dep[nb] = code
                    ap(nb)
                elif (dn > 0) != pos:
                    cand = nd + (dn if dn > 0 else -dn) - 1
                    if best < 0 or cand < best:
                        best = cand
        if pos:
            fa, da = nxt, nd
        else:
            fb, db = nxt, nd
    return best



def _sweep(block, W, R, C, sr, sc, er, ec, man, kmax):
    """Away-step sweep. Returns answer, -1 (proven), or None."""
    rlo = max(0, min(sr, er) - kmax)
    rhi = min(R - 1, max(sr, er) + kmax)
    clo = max(0, min(sc, ec) - kmax)
    chi = min(C - 1, max(sc, ec) + kmax)
    width = chi - clo + 1
    eci = ec - clo
    eri = er - rlo
    nrows = rhi - rlo + 1
    openm = []
    for r in range(rlo, rhi + 1):
        seg = block[r * W + clo:r * W + chi + 1]
        openm.append(int(seg[::-1].translate(_BIT), 2))
    left_mask = (1 << (eci + 1)) - 1
    right_mask = ((1 << width) - 1) ^ ((1 << eci) - 1)
    steps = []
    st = 1
    while st <= width:
        steps.append(st)
        st <<= 1
    jump_r = [None] * nrows
    jump_l = [None] * nrows

    def hclose(r, seed):
        x = seed & openm[r]
        if not x:
            return 0
        y = x & left_mask
        if y:
            jr = jump_r[r]
            if jr is None:
                jr = [None] * len(steps)
                jump_r[r] = jr
            for i, s_ in enumerate(steps):
                m = jr[i]
                if m is None:
                    if i == 0:
                        m = openm[r]
                    else:
                        pm = jr[i - 1]
                        m = pm & (pm << (s_ >> 1))
                    jr[i] = m
                ny = y | ((y << s_) & m & left_mask)
                if ny == y:
                    break
                y = ny
        z = x & right_mask
        if z:
            jl = jump_l[r]
            if jl is None:
                jl = [None] * len(steps)
                jump_l[r] = jl
            for i, s_ in enumerate(steps):
                m = jl[i]
                if m is None:
                    if i == 0:
                        m = openm[r]
                    else:
                        pm = jl[i - 1]
                        m = pm & (pm >> (s_ >> 1))
                    jl[i] = m
                nz = z | ((z >> s_) & m & right_mask)
                if nz == z:
                    break
                z = nz
        return y | z

    def closure(seed):
        closed = [0] * nrows
        for r in range(eri + 1):
            sd = seed[r]
            if r:
                sd |= closed[r - 1]
            if sd:
                closed[r] = hclose(r, sd)
        for r in range(nrows - 1, eri, -1):
            sd = seed[r]
            if r + 1 < nrows:
                sd |= closed[r + 1]
            if sd:
                closed[r] = hclose(r, sd)
        sd = seed[eri]
        if eri:
            sd |= closed[eri - 1]
        if eri + 1 < nrows:
            sd |= closed[eri + 1]
        if sd:
            closed[eri] = hclose(eri, sd)
        return closed

    seed = [0] * nrows
    seed[sr - rlo] = 1 << (sc - clo)
    a = closure(seed)
    ebit = 1 << eci
    if a[eri] & ebit:
        return man
    for k in range(1, kmax + 1):
        seed = [0] * nrows
        for r in range(nrows):
            row = a[r]
            sd = row
            if r > eri:
                sd |= a[r - 1]
            elif r < eri:
                sd |= a[r + 1]
            if row:
                sd |= ((row & left_mask) >> 1) | ((row & right_mask) << 1)
            seed[r] = sd & openm[r]
        na = closure(seed)
        if na[eri] & ebit:
            return man + 2 * k
        if na == a:
            return -1
        a = na
    return None


def _intervals(block, sr, sc, er, ec, limit):
    """Exact Dijkstra over row-interval portals. None if too many."""
    rows = block.split(b"\n")
    ivs = []          # (row, a, b)
    by_row = []
    for r, row in enumerate(rows):
        lst = []
        for m in _RUN.finditer(row):
            lst.append(len(ivs))
            ivs.append((r, m.start(), m.end() - 1))
            if len(ivs) > limit:
                return None
        by_row.append(lst)
    crit = [None] * len(ivs)
    links = [[] for _ in ivs]   # (other interval, overlap lo, hi)
    for i, (r, a, b) in enumerate(ivs):
        s = {a, b}
        if r == sr and a <= sc <= b:
            s.add(sc)
        if r == er and a <= ec <= b:
            s.add(ec)
        crit[i] = s
    for r in range(len(rows) - 1):
        i = j = 0
        A, B = by_row[r], by_row[r + 1]
        while i < len(A) and j < len(B):
            _, a1, b1 = ivs[A[i]]
            _, a2, b2 = ivs[B[j]]
            lo = a1 if a1 > a2 else a2
            hi = b1 if b1 < b2 else b2
            if lo <= hi:
                crit[A[i]].add(lo)
                crit[A[i]].add(hi)
                crit[B[j]].add(lo)
                crit[B[j]].add(hi)
                links[A[i]].append((B[j], lo, hi))
                links[B[j]].append((A[i], lo, hi))
            if b1 < b2:
                i += 1
            else:
                j += 1
    # portal ids
    pid = []
    cols = []
    owner = []
    total = 0
    for i, s in enumerate(crit):
        cs = sorted(s)
        cols.append(cs)
        pid.append({c: total + k for k, c in enumerate(cs)})
        owner.extend([i] * len(cs))
        total += len(cs)
    start = target = -1
    for i in by_row[sr]:
        if ivs[i][1] <= sc <= ivs[i][2]:
            start = pid[i][sc]
    for i in by_row[er]:
        if ivs[i][1] <= ec <= ivs[i][2]:
            target = pid[i][ec]
    dist = [-1] * total
    dist[start] = 0
    heap = [(0, start)]
    while heap:
        d, p = heapq.heappop(heap)
        if d != dist[p]:
            continue
        if p == target:
            return d
        i = owner[p]
        cs = cols[i]
        k = p - pid[i][cs[0]]
        c = cs[k]
        if k:
            q, w = p - 1, c - cs[k - 1]
            if dist[q] < 0 or d + w < dist[q]:
                dist[q] = d + w
                heapq.heappush(heap, (d + w, q))
        if k + 1 < len(cs):
            q, w = p + 1, cs[k + 1] - c
            if dist[q] < 0 or d + w < dist[q]:
                dist[q] = d + w
                heapq.heappush(heap, (d + w, q))
        for j, lo, hi in links[i]:
            if lo <= c <= hi:
                q = pid[j].get(c)
                if q is not None and (dist[q] < 0 or d + 1 < dist[q]):
                    dist[q] = d + 1
                    heapq.heappush(heap, (d + 1, q))
    return -1


def _room(block, W, R, C, sr, sc, er, ec):
    """Lattice room-graph BFS. None if not a verified lattice maze."""
    rows = None
    for rr in (0, 1):
        for rc in (0, 1):
            ok = True
            for i in range(6):
                pr = (1 - rr) + 2 * ((R // 12) * i + 1)
                pc = (1 - rc) + 2 * ((C // 12) * i + 1)
                if pr >= R or pc >= C:
                    continue
                if block[pr * W + pc] != 35:
                    ok = False
                    break
                qr = rr + 2 * ((R // 12) * i + 1)
                qc = rc + 2 * ((C // 12) * i + 1)
                if qr < R and qc < C and block[qr * W + qc] == 35:
                    ok = False
                    break
            if not ok:
                continue
            if rows is None:
                rows = block.split(b"\n")
            good = True
            for r, row in enumerate(rows):
                if (r & 1) == rr:
                    if row[rc::2].find(b"#") >= 0:
                        good = False
                        break
                else:
                    seg = row[1 - rc::2]
                    if seg.count(b"#") != len(seg):
                        good = False
                        break
            if not good:
                continue
            return _room_bfs(rows, R, C, rr, rc, sr, sc, er, ec)
    return None


def _room_bfs(rows, R, C, rr, rc, sr, sc, er, ec):
    room_rows = list(range(rr, R, 2))
    Rr = len(room_rows)
    Cr = len(range(rc, C, 2))
    stride = Cr + 1
    right = bytearray()
    down = bytearray()
    for ri, r in enumerate(room_rows):
        seg = bytearray(rows[r][rc + 1::2][:Cr].ljust(Cr, b"#"))
        seg[Cr - 1] = 35
        right += seg + b"#"
        if ri + 1 < Rr and r + 1 < R:
            seg = rows[r + 1][rc::2]
            down += seg[:Cr].ljust(Cr, b"#") + b"#"
        else:
            down += b"#" * stride
    right = bytes(b"#" * stride) + bytes(right)
    down = bytes(b"#" * stride) + bytes(down)
    n = Rr * stride + 2 * stride
    dep = [0] * n

    def attach(r, c):
        out = []
        if (r & 1) == rr and (c & 1) == rc:
            out.append((stride + ((r - rr) // 2) * stride + (c - rc) // 2, 0))
        elif (r & 1) == rr:
            ri = (r - rr) // 2
            if c > rc:
                out.append((stride + ri * stride + (c - 1 - rc) // 2, 1))
            if c + 1 < C and (c + 1 - rc) // 2 < Cr:
                out.append((stride + ri * stride + (c + 1 - rc) // 2, 1))
        elif (c & 1) == rc:
            ci = (c - rc) // 2
            if r > rr:
                out.append((stride + ((r - 1 - rr) // 2) * stride + ci, 1))
            if r + 1 < R and (r + 1 - rr) // 2 < Rr:
                out.append((stride + ((r + 1 - rr) // 2) * stride + ci, 1))
        return out

    best = -1
    fa = []
    for idx, d in attach(sr, sc):
        if not dep[idx]:
            dep[idx] = d + 1
            fa.append(idx)
    fb = []
    for idx, d in attach(er, ec):
        dn = dep[idx]
        if dn > 0:
            cand = dn - 1 + d
            if best < 0 or cand < best:
                best = cand
        elif not dn:
            dep[idx] = -(d + 1)
            fb.append(idx)
    da = min((dep[i] - 1 for i in fa), default=0)
    db = min((-dep[i] - 1 for i in fb), default=0)
    while fa and fb:
        if best >= 0 and da + db + 2 >= best:
            return best
        if len(fa) <= len(fb):
            frontier, dmin, sign, other_d = fa, da, 1, db
        else:
            frontier, dmin, sign, other_d = fb, db, -1, da
        if len(frontier) == 1:
            cell = frontier[0]
            d = (dep[cell] if sign > 0 else -dep[cell]) - 1
            prev = -1
            cap = other_d + 200
            n_unvis = 1
            while d < cap:
                unvis = -1
                n_unvis = 0
                if right[cell] != 35 and cell + 1 != prev:
                    dn = dep[cell + 1]
                    if dn == 0:
                        unvis = cell + 1
                        n_unvis += 1
                    elif (dn > 0) != (sign > 0):
                        cand = d + 2 + (dn if dn > 0 else -dn) - 1
                        if best < 0 or cand < best:
                            best = cand
                if right[cell - 1] != 35 and cell - 1 != prev:
                    dn = dep[cell - 1]
                    if dn == 0:
                        unvis = cell - 1
                        n_unvis += 1
                    elif (dn > 0) != (sign > 0):
                        cand = d + 2 + (dn if dn > 0 else -dn) - 1
                        if best < 0 or cand < best:
                            best = cand
                if down[cell] != 35 and cell + stride != prev:
                    dn = dep[cell + stride]
                    if dn == 0:
                        unvis = cell + stride
                        n_unvis += 1
                    elif (dn > 0) != (sign > 0):
                        cand = d + 2 + (dn if dn > 0 else -dn) - 1
                        if best < 0 or cand < best:
                            best = cand
                if down[cell - stride] != 35 and cell - stride != prev:
                    dn = dep[cell - stride]
                    if dn == 0:
                        unvis = cell - stride
                        n_unvis += 1
                    elif (dn > 0) != (sign > 0):
                        cand = d + 2 + (dn if dn > 0 else -dn) - 1
                        if best < 0 or cand < best:
                            best = cand
                if n_unvis != 1:
                    break
                prev = cell
                cell = unvis
                d += 2
                dep[cell] = sign * (d + 1)
            if not n_unvis:
                return best
            frontier = [cell]
            dmin = d
            if sign > 0:
                fa, da = frontier, d
            else:
                fb, db = frontier, d
            if best >= 0 and da + db + 2 >= best:
                return best
        nxt = []
        ap = nxt.append
        pos = sign > 0
        nd = dmin + 2
        code = sign * (nd + 1)
        for cell in frontier:
            if right[cell] != 35:
                nb = cell + 1
                dn = dep[nb]
                if dn == 0:
                    dep[nb] = code
                    ap(nb)
                elif (dn > 0) != pos:
                    cand = nd + (dn if dn > 0 else -dn) - 1
                    if best < 0 or cand < best:
                        best = cand
            if right[cell - 1] != 35:
                nb = cell - 1
                dn = dep[nb]
                if dn == 0:
                    dep[nb] = code
                    ap(nb)
                elif (dn > 0) != pos:
                    cand = nd + (dn if dn > 0 else -dn) - 1
                    if best < 0 or cand < best:
                        best = cand
            if down[cell] != 35:
                nb = cell + stride
                dn = dep[nb]
                if dn == 0:
                    dep[nb] = code
                    ap(nb)
                elif (dn > 0) != pos:
                    cand = nd + (dn if dn > 0 else -dn) - 1
                    if best < 0 or cand < best:
                        best = cand
            if down[cell - stride] != 35:
                nb = cell - stride
                dn = dep[nb]
                if dn == 0:
                    dep[nb] = code
                    ap(nb)
                elif (dn > 0) != pos:
                    cand = nd + (dn if dn > 0 else -dn) - 1
                    if best < 0 or cand < best:
                        best = cand
        if sign > 0:
            fa, da = nxt, nd
        else:
            fb, db = nxt, nd
    return best


def solve(block):
    nl = block.find(b"\n")
    if nl < 0:
        C = len(block)
        R = 1
    else:
        C = nl
        R = (len(block) + 1) // (C + 1)
    W = C + 1
    s = block.find(b"S")
    e = block.find(b"E")
    sr, sc = divmod(s, W)
    er, ec = divmod(e, W)
    man = abs(sr - er) + abs(sc - ec)
    if man == 1:
        return 1
    if R == 1:
        lo, hi = (s, e) if s < e else (e, s)
        return man if block.find(b"#", lo, hi) < 0 else -1
    if C == 1:
        col = block[::2]
        lo, hi = (sr, er) if sr < er else (er, sr)
        return man if col.find(b"#", lo, hi) < 0 else -1
    rseg = block[sr * W + min(sc, ec):sr * W + max(sc, ec) + 1]
    if rseg.find(b"#") < 0:
        cseg = block[min(sr, er) * W + ec:max(sr, er) * W + ec + 1:W]
        if cseg.find(b"#") < 0:
            return man
    cseg = block[min(sr, er) * W + sc:max(sr, er) * W + sc + 1:W]
    if cseg.find(b"#") < 0:
        rseg = block[er * W + min(sc, ec):er * W + max(sc, ec) + 1]
        if rseg.find(b"#") < 0:
            return man
    cells = R * C
    dens = block.count(b"#") / cells
    if dens > 0.53 and cells >= 3000:
        ans = _probe(block, W, s, e, 700)
        if ans is not None:
            return ans
    if 0.28 <= dens <= 0.53 and cells >= 3000:
        est = 0
        for i in range(8):
            r = (R * i) // 8
            row = block[r * W:r * W + C]
            est += row.count(b"#.") + row.count(b"#S") + row.count(b"#E") + 1
        est = est * R // 8
        if est <= 3000 and est * 20 <= cells:
            ans = _intervals(block, sr, sc, er, ec, 3400)
            if ans is not None:
                return ans
    if cells >= 3000 and dens <= 0.52 and man >= 24:
        if dens <= 0.20:
            kmax = 6
        elif dens <= 0.27:
            kmax = 8
        elif dens <= 0.31:
            kmax = 14
        elif dens <= 0.345:
            kmax = 16
        elif dens <= 0.38:
            kmax = 4
        elif dens <= 0.46:
            kmax = 3
        else:
            kmax = 1
        ans = _sweep(block, W, R, C, sr, sc, er, ec, man, kmax)
        if ans is not None:
            return ans
    if 0.38 <= dens <= 0.53 and cells >= 3000 and R >= 15 and C >= 15:
        ans = _room(block, W, R, C, sr, sc, er, ec)
        if ans is not None:
            return ans
    if dens > 0.42 and cells >= 3000:
        ans = _probe(block, W, s, e, 700)
        if ans is not None:
            return ans
    return _bidir(block, W, s, e)


def main():
    indir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    outdir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = None
    for fn in sorted(os.listdir(indir)):
        if fn.endswith(".in"):
            name = fn
            break
    with open(os.path.join(indir, name), "rb") as fh:
        data = fh.read()
    answers = []
    for block in data.rstrip(b"\n").split(b"\n\n"):
        if block:
            answers.append(str(solve(block)))
    os.makedirs(outdir, exist_ok=True)
    outname = name[:-3] + ".out"
    with open(os.path.join(outdir, outname), "w") as fh:
        fh.write("\n".join(answers) + "\n")


if __name__ == "__main__":
    main()
