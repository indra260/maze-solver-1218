import os

# Maze shortest-path solver.
# Strategy: prove the Manhattan bound when structure allows (straight / L
# shortcuts, then a bitmask sweep that counts "away" steps: a path of length
# manhattan + 2k has exactly k steps that increase the distance to E, and the
# set of cells reachable with <= k away steps is a toward-closure of the
# previous set dilated by one away step).  Otherwise fall back to a
# bidirectional BFS that always expands the smaller frontier, with a lean
# corridor walk when a frontier is a single cell.

TAB = bytes(0 if i in (35, 10) else 255 for i in range(256))
T01 = bytes(48 if i == 35 else 49 for i in range(256))


def sweep(m, rows_n, width, sr, sc, er, ec, man, dens):
    """Return exact answer via away-step sweeps, or None if inconclusive."""
    if dens > 0.46:
        return None
    kmax = 8 if 0.30 < dens <= 0.34 else 5
    rows = m.split(b"\n")
    # Reflect so S is above-left of E; toward steps then go down/right
    # except in the margin strips beyond E's row/column.
    if sr > er:
        rows = rows[::-1]
        sr = rows_n - 1 - sr
        er = rows_n - 1 - er
    flip_cols = sc > ec
    if flip_cols:
        sc = width - 1 - sc
        ec = width - 1 - ec
    # A path with <= kmax away steps never leaves the S-E rectangle
    # expanded by kmax, so restrict the sweep to that region.
    r0 = sr - kmax
    if r0 < 0:
        r0 = 0
    r1 = er + kmax
    if r1 > rows_n - 1:
        r1 = rows_n - 1
    c0 = sc - kmax
    if c0 < 0:
        c0 = 0
    c1 = ec + kmax
    if c1 > width - 1:
        c1 = width - 1
    rw = c1 - c0 + 1
    eri = er - r0
    eci = ec - c0
    sri = sr - r0
    sci = sc - c0
    open_masks = []
    jump_r = []
    jump_l = []
    for r in range(r0, r1 + 1):
        seg = rows[r][::-1] if flip_cols else rows[r]
        seg = seg[c0:c1 + 1]
        o = int(seg.translate(T01), 2)
        open_masks.append(o)
        jump_r.append([o])
        jump_l.append([o])
    ecbit = 1 << (rw - 1 - eci)
    left_mask = ((1 << rw) - 1) ^ ((1 << (rw - 1 - eci)) - 1)
    right_mask = (1 << (rw - eci)) - 1
    nrows = r1 - r0 + 1

    def hclose(i, x):
        # Horizontal toward-closure by doubling jumps; jump masks are built
        # on demand per row and cached across away-step iterations.  A jump
        # size that adds nothing proves larger jumps add nothing too.
        x &= open_masks[i]
        left = x & left_mask
        right = x & right_mask
        if left:
            jr = jump_r[i]
            idx = 0
            st = 1
            while st < rw:
                if idx == len(jr):
                    jr.append(jr[-1] & (jr[-1] >> (st >> 1)))
                new = (left >> st) & jr[idx]
                if not new & ~left:
                    break
                left |= new
                idx += 1
                st <<= 1
        if right:
            jl = jump_l[i]
            idx = 0
            st = 1
            while st <= kmax:
                if idx == len(jl):
                    jl.append(jl[-1] & (jl[-1] << (st >> 1)))
                new = (right << st) & jl[idx]
                if not new & ~right:
                    break
                right |= new
                idx += 1
                st <<= 1
        return ((left & left_mask) | (right & right_mask)) & open_masks[i]

    def closure(f):
        prev = 0
        for i in range(eri + 1):
            x = f[i] | prev
            if x:
                x = hclose(i, x)
                f[i] = x
                prev = x
            else:
                prev = 0
        prev = 0
        for i in range(nrows - 1, eri, -1):
            x = f[i] | prev
            if x:
                x = hclose(i, x)
                f[i] = x
                prev = x
            else:
                prev = 0
        if prev:
            f[eri] = hclose(eri, f[eri] | prev)

    def away(f):
        g = [0] * nrows
        for i in range(nrows):
            x = f[i]
            if x:
                g[i] = x | ((x & left_mask) << 1) | ((x & right_mask) >> 1) \
                    | ((x & ecbit) << 1) | ((x & ecbit) >> 1)
        h = g[:]
        for i in range(nrows):
            x = f[i]
            if not x:
                continue
            if i < eri:
                if i:
                    h[i - 1] |= x
            elif i > eri:
                if i < nrows - 1:
                    h[i + 1] |= x
            else:
                if i:
                    h[i - 1] |= x
                if i < nrows - 1:
                    h[i + 1] |= x
        return [h[i] & open_masks[i] for i in range(nrows)]

    f = [0] * nrows
    f[sri] = 1 << (rw - 1 - sci)
    for k in range(kmax + 1):
        closure(f)
        if f[eri] & ecbit:
            return man + 2 * k
        if k == kmax:
            break
        g = away(f)
        if g == f:
            return -1
        f = g
    return None


def bidir(m, width, s, e, dens=0.0, budget=None, state=None):
    st = width + 1
    if state is None:
        pad = b"\x00" * st
        raw = pad + m.translate(TAB) + pad
        # Dense mazes usually resolve in a tiny component: skip list build.
        g = bytearray(raw) if dens > 0.52 else list(raw)
        s += st
        e += st
        g[s] = 1
        g[e] = 65
        fa = [s]
        fb = [e]
        da = 0
        db = 0
    else:
        g, fa, fb, da, db = state
        if isinstance(g, bytearray) and len(g) > 30000:
            g = list(g)
    dirs = (1, st, -1, -st)
    expanded = 0
    while fa and fb:
        if budget is not None and (expanded > budget
                                   or min(len(fa), len(fb)) > 600):
            return None, (g, fa, fb, da, db)
        expanded += len(fa) if len(fa) <= len(fb) else len(fb)
        if len(fa) <= len(fb):
            # ---- side A ----
            if len(fa) == 1 and da and len(fb) <= 8:
                x = fa[0]
                prev = -1
                own = 0
                for d in dirs:
                    v = g[x + d]
                    if 0 < v < 65:
                        prev = x + d
                        own += 1
                if own == 1:
                    di = dirs.index(x - prev)
                    d = dirs[di]
                    lft = dirs[(di - 1) & 3]
                    rgt = dirs[(di + 1) & 3]
                    steps = 0
                    while steps < 48:
                        n = x + d
                        v = g[n]
                        a = x + lft
                        va = g[a]
                        b = x + rgt
                        vb = g[b]
                        if v == 255 and not va and not vb:
                            da += 1
                            steps += 1
                            x = n
                            g[x] = 1 + (da & 63)
                            continue
                        if v > 64 and v != 255:
                            return da + 1 + db - ((db - (v - 65)) & 63)
                        if va > 64 and va != 255:
                            return da + 1 + db - ((db - (va - 65)) & 63)
                        if vb > 64 and vb != 255:
                            return da + 1 + db - ((db - (vb - 65)) & 63)
                        cnt = (v == 255) + (va == 255) + (vb == 255)
                        if cnt != 1:
                            break
                        if (0 < v < 65) or (0 < va < 65) or (0 < vb < 65):
                            break
                        da += 1
                        steps += 1
                        if v == 255:
                            x = n
                        elif va == 255:
                            x = a
                            d, lft, rgt = lft, -d, d
                        else:
                            x = b
                            d, lft, rgt = rgt, d, -d
                        g[x] = 1 + (da & 63)
                    else:
                        fa = [x]
                        continue
                    if cnt == 0:
                        return -1
                    fa = [x]
            da += 1
            mark = 1 + (da & 63)
            new = []
            ap = new.append
            for x in fa:
                n = x - 1
                v = g[n]
                if v > 64:
                    if v == 255:
                        g[n] = mark
                        ap(n)
                    else:
                        return da + db
                n = x + 1
                v = g[n]
                if v > 64:
                    if v == 255:
                        g[n] = mark
                        ap(n)
                    else:
                        return da + db
                n = x - st
                v = g[n]
                if v > 64:
                    if v == 255:
                        g[n] = mark
                        ap(n)
                    else:
                        return da + db
                n = x + st
                v = g[n]
                if v > 64:
                    if v == 255:
                        g[n] = mark
                        ap(n)
                    else:
                        return da + db
            fa = new
        else:
            # ---- side B ----
            if len(fb) == 1 and db and len(fa) <= 8:
                x = fb[0]
                prev = -1
                own = 0
                for d in dirs:
                    v = g[x + d]
                    if v > 64 and v != 255:
                        prev = x + d
                        own += 1
                if own == 1:
                    di = dirs.index(x - prev)
                    d = dirs[di]
                    lft = dirs[(di - 1) & 3]
                    rgt = dirs[(di + 1) & 3]
                    steps = 0
                    while steps < 48:
                        n = x + d
                        v = g[n]
                        a = x + lft
                        va = g[a]
                        b = x + rgt
                        vb = g[b]
                        if v == 255 and not va and not vb:
                            db += 1
                            steps += 1
                            x = n
                            g[x] = 65 + (db & 63)
                            continue
                        if 0 < v < 65:
                            return db + 1 + da - ((da - (v - 1)) & 63)
                        if 0 < va < 65:
                            return db + 1 + da - ((da - (va - 1)) & 63)
                        if 0 < vb < 65:
                            return db + 1 + da - ((da - (vb - 1)) & 63)
                        cnt = (v == 255) + (va == 255) + (vb == 255)
                        if cnt != 1:
                            break
                        if (v > 64 and v != 255) or (va > 64 and va != 255) \
                                or (vb > 64 and vb != 255):
                            break
                        db += 1
                        steps += 1
                        if v == 255:
                            x = n
                        elif va == 255:
                            x = a
                            d, lft, rgt = lft, -d, d
                        else:
                            x = b
                            d, lft, rgt = rgt, d, -d
                        g[x] = 65 + (db & 63)
                    else:
                        fb = [x]
                        continue
                    if cnt == 0:
                        return -1
                    fb = [x]
            db += 1
            mark = 65 + (db & 63)
            new = []
            ap = new.append
            for x in fb:
                n = x - 1
                v = g[n]
                if v < 65:
                    if v:
                        return da + db
                elif v == 255:
                    g[n] = mark
                    ap(n)
                n = x + 1
                v = g[n]
                if v < 65:
                    if v:
                        return da + db
                elif v == 255:
                    g[n] = mark
                    ap(n)
                n = x - st
                v = g[n]
                if v < 65:
                    if v:
                        return da + db
                elif v == 255:
                    g[n] = mark
                    ap(n)
                n = x + st
                v = g[n]
                if v < 65:
                    if v:
                        return da + db
                elif v == 255:
                    g[n] = mark
                    ap(n)
            fb = new
    return -1


def solve_maze(m):
    width = m.find(b"\n")
    if width < 0:
        width = len(m)
        rows_n = 1
    else:
        rows_n = (len(m) + 1) // (width + 1)
    s = m.find(83)
    e = m.find(69)
    sr, sc = divmod(s, width + 1)
    er, ec = divmod(e, width + 1)
    man = abs(er - sr) + abs(ec - sc)
    if man == 1:
        return 1
    # L-shaped monotone shortcuts, checked with C-speed byte scans.
    lo_c = sc if sc < ec else ec
    hi_c = ec if sc < ec else sc
    lo_r = sr if sr < er else er
    hi_r = er if sr < er else sr
    stride = width + 1
    row_s = m[sr * stride + lo_c:sr * stride + hi_c + 1]
    row_e = m[er * stride + lo_c:er * stride + hi_c + 1]
    col_s = m[sc + lo_r * stride:sc + (hi_r + 1) * stride:stride]
    col_e = m[ec + lo_r * stride:ec + (hi_r + 1) * stride:stride]
    if (35 not in row_s and 35 not in col_e) or \
            (35 not in col_s and 35 not in row_e):
        return man
    cells = rows_n * width
    dens = 0.0
    if cells >= 12000:
        # Density from contiguous chunks (strided sampling aliases with
        # the alternating wall pattern of perfect mazes).
        chunk = 1000
        total = 0
        walls = 0
        for i in range(8):
            off = (len(m) - chunk) * i // 7
            seg = m[off:off + chunk]
            walls += seg.count(35)
            total += len(seg)
        dens = walls / total
        if man >= 40 and dens <= 0.46:
            if dens > 0.30:
                # Cheap probe first: small components and enclosed
                # endpoints resolve here without paying for a sweep
                # that cannot finish.
                probe = bidir(m, width, s, e, 0.99, budget=800)
                if not isinstance(probe, tuple):
                    return probe
                ans = sweep(m, rows_n, width, sr, sc, er, ec, man, dens)
                if ans is not None:
                    return ans
                return bidir(m, width, s, e, dens, state=probe[1])
            ans = sweep(m, rows_n, width, sr, sc, er, ec, man, dens)
            if ans is not None:
                return ans
    return bidir(m, width, s, e, dens)


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as fh:
        data = fh.read()
    answers = [str(solve_maze(m)) for m in data.rstrip(b"\n").split(b"\n\n")]
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "w") as fh:
        fh.write("\n".join(answers) + "\n")


if __name__ == "__main__":
    main()
