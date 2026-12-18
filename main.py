import os

# Table for bytes.translate when building a row bitmask: '#' becomes the
# character '0' and every other byte becomes '1', so int(row, 2) is a
# bitmask of the row's open cells.
_bits = bytearray(b"1" * 256)
_bits[35] = 48
BIT_TABLE = bytes(_bits)


def monotone(chunk, sr, sc, er, ec, stride, cols):
    """True when a shortest-possible (Manhattan-length) path exists.

    Such a path only ever moves toward the goal row and goal column, so
    reachability can be propagated one row at a time as a bitmask over
    columns (bit cols-1-c stands for column c).  Within a row the
    reachable set spreads in the goal-column direction through open
    cells; that one-directional closure is computed by doubling: after
    the step of size k the set holds every cell reachable within
    2k-1 horizontal moves, where the mask m tracks cells whose k cells
    behind them (against the spread direction) are all open, so a
    doubling step never jumps over a wall.
    """
    right = ec > sc
    reach = 1 << (cols - 1 - sc)
    r = sr
    while True:
        open_mask = int(chunk[r * stride:r * stride + cols].translate(BIT_TABLE), 2)
        x = reach & open_mask
        if not x:
            return False
        m = open_mask
        k = 1
        while k < cols:
            if right:
                x |= m & (x >> k)
                m &= m >> k
            else:
                x |= m & (x << k)
                m &= m << k
            k <<= 1
            if x == open_mask:
                break
        if r == er:
            return (x >> (cols - 1 - ec)) & 1 == 1
        reach = x
        r += 1 if er > sr else -1


def solve(chunk):
    """Shortest S->E path length in one maze (bytes), or -1."""
    start = chunk.find(b"S")
    goal = chunk.find(b"E")
    nl = chunk.find(b"\n")
    cols = nl if nl >= 0 else len(chunk)
    stride = cols + 1
    sr, sc = divmod(start, stride)
    er, ec = divmod(goal, stride)
    manhattan = abs(sr - er) + abs(sc - ec)
    if manhattan == 1:
        return 1

    # Cheap exact shortcuts first: a straight run, or an L made of one
    # horizontal and one vertical run, has Manhattan length and is
    # therefore optimal.  The scans are C memchr over at most
    # 2 * manhattan bytes, and they settle open grids and pillar
    # lattices without touching the rest of the maze.
    if manhattan >= 8:
        lo_c, hi_c = (sc, ec) if sc < ec else (ec, sc)
        lo_r, hi_r = (sr, er) if sr < er else (er, sr)
        h_sr = chunk.find(b"#", sr * stride + lo_c, sr * stride + hi_c + 1) < 0
        if sr == er:
            if h_sr:
                return manhattan
        elif sc == ec:
            if chunk[lo_r * stride + sc:hi_r * stride + sc + 1:stride].find(b"#") < 0:
                return manhattan
        else:
            v_ec = chunk[lo_r * stride + ec:hi_r * stride + ec + 1:stride].find(b"#") < 0
            if h_sr and v_ec:
                return manhattan
            v_sc = chunk[lo_r * stride + sc:hi_r * stride + sc + 1:stride].find(b"#") < 0
            h_er = chunk.find(b"#", er * stride + lo_c, er * stride + hi_c + 1) < 0
            if v_sc and h_er:
                return manhattan

    walls = chunk.count(b"#")
    if not walls:
        return manhattan
    rows = (len(chunk) + 1) // stride
    # On a sparse large maze a monotone path usually exists (it does
    # with high probability up to about a quarter walls), and the
    # bitmask sweep finds it for a small fraction of a cell-by-cell
    # search.  When it does not exist the sweep dies early or costs
    # about a millisecond, and the search below takes over.
    if walls * 3 <= rows * cols and manhattan >= 40 and rows * cols >= 10000:
        if sr != er and sc != ec and monotone(chunk, sr, sc, er, ec, stride, cols):
            return manhattan

    # Flat grid with a padding row of walls above and below.  The
    # newline ending each row is itself a blocked cell, so stepping
    # +-1 or +-stride from any cell never wraps around an edge and
    # never leaves the list: no bounds checks in the search.
    # Cell values: 46 '.' open, 35 '#' / 10 '\n' blocked, 2 reached
    # from S, 3 reached from E.
    grid = bytearray(b"#" * stride)
    grid += chunk
    grid += b"#" * stride
    # A list of ints indexes a little faster than a bytearray, which
    # pays off when the search visits much of a large maze; on a dense
    # maze the reached region is usually tiny and the conversion would
    # cost more than the search, so keep the bytearray there.
    g = list(grid) if rows * cols >= 20000 and walls * 100 <= 52 * rows * cols else grid
    start += stride
    goal += stride
    g[start] = 2
    g[goal] = 3
    front_a = [start]
    front_b = [goal]
    depth_a = 0
    depth_b = 0

    # Bidirectional breadth-first search, one whole level at a time,
    # always expanding the smaller frontier.  After any sequence of
    # level expansions with no contact, the true distance exceeds
    # depth_a + depth_b (a path that short would put one of its cells
    # in both reached regions), so the first step that touches the
    # other side's region completes a shortest path.  Expanding the
    # smaller frontier keeps the work near the smaller side: an
    # enclosed start or goal exhausts its region quickly and proves
    # -1 without flooding the whole grid.
    while front_a and front_b:
        if len(front_a) <= len(front_b):
            front = front_a
            mark = 2
            other = 3
            side_a = True
        else:
            front = front_b
            mark = 3
            other = 2
            side_a = False

        if len(front) == 1:
            # Corridor walk: follow the unique open neighbour without
            # building frontier lists.  This is the common case in
            # serpentines and perfect mazes, where one side's frontier
            # is a single cell for thousands of steps.
            p = front[0]
            depth = depth_a if side_a else depth_b
            other_depth = depth_b if side_a else depth_a
            steps = 0
            nxt = -1
            while steps < 512:
                nxt = -1
                branch = False
                q = p - 1
                v = g[q]
                if v == 46:
                    nxt = q
                elif v == other:
                    return depth + other_depth + 1
                q = p + 1
                v = g[q]
                if v == 46:
                    if nxt >= 0:
                        branch = True
                    else:
                        nxt = q
                elif v == other:
                    return depth + other_depth + 1
                if not branch:
                    q = p - stride
                    v = g[q]
                    if v == 46:
                        if nxt >= 0:
                            branch = True
                        else:
                            nxt = q
                    elif v == other:
                        return depth + other_depth + 1
                if not branch:
                    q = p + stride
                    v = g[q]
                    if v == 46:
                        if nxt >= 0:
                            branch = True
                        else:
                            nxt = q
                    elif v == other:
                        return depth + other_depth + 1
                if branch or nxt < 0:
                    break
                g[nxt] = mark
                p = nxt
                depth += 1
                steps += 1
            if side_a:
                depth_a = depth
                front_a = [p] if nxt >= 0 else []
            else:
                depth_b = depth
                front_b = [p] if nxt >= 0 else []
            if steps:
                continue
            front = [p]

        # Expand several levels in a row while the frontier stays
        # tiny; the side choice is revisited once it grows.
        steps = 0
        while front and steps < 64:
            if side_a:
                depth_a += 1
            else:
                depth_b += 1
            steps += 1
            nxt = []
            append = nxt.append
            for p in front:
                q = p - 1
                v = g[q]
                if v == 46:
                    g[q] = mark
                    append(q)
                elif v == other:
                    return depth_a + depth_b
                q = p + 1
                v = g[q]
                if v == 46:
                    g[q] = mark
                    append(q)
                elif v == other:
                    return depth_a + depth_b
                q = p - stride
                v = g[q]
                if v == 46:
                    g[q] = mark
                    append(q)
                elif v == other:
                    return depth_a + depth_b
                q = p + stride
                v = g[q]
                if v == 46:
                    g[q] = mark
                    append(q)
                elif v == other:
                    return depth_a + depth_b
            front = nxt
            if len(front) > 4:
                break
        if side_a:
            front_a = front
        else:
            front_b = front
    return -1


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = os.listdir(in_dir)[0]
    with open(in_dir + "/" + name, "rb") as fh:
        data = fh.read()
    answers = [str(solve(chunk)) for chunk in data.split(b"\n\n")]
    with open(out_dir + "/" + name[:-3] + ".out", "w") as fh:
        fh.write("\n".join(answers) + "\n")


main()
