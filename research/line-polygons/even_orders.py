"""Construct extremal simple polygons on any even number of lines >= 4.

Every predicate, including adjacency, intersection order, and side of a line,
uses exact rational arithmetic. Run with a line count or with --check.
"""

import argparse
from fractions import Fraction as Q
from itertools import combinations

# Lines are a*x + b*y + c = 0. Points and directions are rational pairs.
# Vectors for the two rays appear only when checking an open local path.
BASE4 = ([0, 1, 4, 9], [(0, 2), (1, 3)])
THREE = ([24, 46, -14, 46], [(0, 1), (2, 3)])
FIVE = ([31, -16, -15, 34, -9, 21], [(0, 1), (2, 4), (3, 5)])


def instance(spec):
    intercepts, pairs = spec
    lines = {i: (i, -1, b) for i, b in enumerate(intercepts)}
    mates = {i: j for a, b in pairs for i, j in [(a, b), (b, a)]}
    return lines, mates


def crossing(l, r):
    a, b, c = l
    d, e, f = r
    det = a * e - b * d
    if not det:
        raise ValueError("parallel lines")
    return (Q(b * f - c * e, det), Q(c * d - a * f, det))


def inspect(lines, mates, open_line=None):
    """Check simplicity and connectivity and identify every repeatable line."""
    assert set(lines) == set(mates)
    assert all(i != j and mates[j] == i for i, j in mates.items())
    key = lambda i, j: tuple(sorted((i, j)))
    pts = {key(i, j): crossing(lines[i], lines[j]) for i, j in combinations(lines, 2)}
    assert len(set(pts.values())) == len(pts), "three concurrent lines"
    adj = {}
    chosen = {}
    active = {}
    tails = {}
    for i, (a, b, c) in lines.items():
        axis = 0 if b else 1
        row = sorted((j for j in lines if j != i), key=lambda j: pts[key(i, j)][axis])
        rank = row.index(mates[i])
        active[i] = bool(rank % 2) != (i == open_line)
        kept = [key(i, j) for j in row if j != mates[i]]
        if i == open_line:
            lo, hi = ("ray", -1), ("ray", 1)
            direction = (1, Q(-a, b)) if b else (0, 1)
            tails[lo] = tuple(-z for z in direction)
            tails[hi] = direction
            kept = [lo, *kept, hi]
        chosen[i] = list(zip(kept[::2], kept[1::2]))
        for u, v in chosen[i]:
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
    assert all(
        not (active[i] and active[j]) for i, j in mates.items()
    ), "unretained crossing used twice"
    assert all(len(v) == (1 if u in tails else 2) for u, v in adj.items())
    curr = ("ray", -1) if tails else next(iter(adj))
    prev = None
    seen = set()
    traversal = []
    while curr not in seen:
        seen.add(curr)
        traversal.append(curr)
        nxt = [x for x in adj[curr] if x != prev]
        if not nxt:
            break
        prev, curr = curr, nxt[0]
    assert len(seen) == len(adj), "more than one component"
    assert curr == (("ray", 1) if tails else traversal[0])
    repeatable = []
    for i, (a, b, c) in lines.items():
        if i == open_line or active[i] or not active[mates[i]]:
            continue

        def side(v):
            if v in tails:
                dx, dy = tails[v]
                return a * dx + b * dy
            x, y = pts[v]
            return a * x + b * y + c

        def exterior(u, v):
            return next(w for w in adj[u] if w != v)

        if all(side(exterior(u, v)) * side(exterior(v, u)) < 0 for u, v in chosen[i]):
            repeatable.append(i)
    return traversal, repeatable, active, chosen


def base_frame():
    lines, mates = instance(BASE4)
    # X and Y are the affine forms of the matched lines 3 and 1.
    ja, jb, jc = lines[3]
    qa, qb, qc = lines[1]
    det = ja * qb - jb * qa
    out = {}
    for i, (a, b, c) in lines.items():
        A = Q(a * qb - b * qa, det)
        B = Q(b * ja - a * jb, det)
        C = c - A * jc - B * qc
        out[i] = (A, B, C)
    return out, mates, 1, 3


def extend(lines, mates, q, j, spec, eps):
    intercepts, pairs = spec
    a, b, c = lines[q]
    slope, offset = Q(-a, b), Q(-c, b)
    out = {i: l for i, l in lines.items() if i != q}
    new = {0: j, **{t: max(lines) + t for t in range(1, len(intercepts))}}
    for t in range(1, len(intercepts)):
        out[new[t]] = (
            slope + eps / t,
            -1,
            offset + eps**2 * (intercepts[0] - intercepts[t]) / t,
        )
    partners = {i: v for i, v in mates.items() if i != q and i != j}
    for x, y in pairs:
        partners[new[x]] = new[y]
        partners[new[y]] = new[x]
    return out, partners, new[1]


def construct(n):
    if n < 4 or n % 2:
        raise ValueError("choose an even number of lines, at least 4")
    lines, mates, q, j = base_frame()
    eps = Q(1, 100)
    while len(lines) < n:
        spec = THREE if len(lines) + 2 == n else FIVE
        while True:
            candidate, partners, pivot = extend(lines, mates, q, j, spec, eps)
            try:
                _, good, _, _ = inspect(candidate, partners)
                if spec is THREE or pivot in good:
                    break
            except (ValueError, AssertionError):
                pass
            eps /= 10
        lines, mates, q = candidate, partners, pivot
        eps /= 100
    return lines, mates


def check():
    for label, spec, line in [
        ("base 4", BASE4, None),
        ("three-line replacement", THREE, 0),
        ("five-line replacement", FIVE, 0),
    ]:
        path, good, active, _ = inspect(*instance(spec), open_line=line)
        print(
            label,
            len(path) - (2 if line is not None else 0),
            "corners; repeatable",
            good,
            "path",
            path,
            flush=True,
        )
        if spec is FIVE:
            assert 1 in good
        if spec is BASE4:
            assert 1 in good
    for n in [*range(4, 44, 2), 64, 100]:
        path, _, _, _ = inspect(*construct(n))
        assert len(path) == n * (n - 2) // 2
        print(n, len(path), flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("n", type=int, nargs="?")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    if args.check:
        check()
    elif args.n is not None:
        ls, ms = construct(args.n)
        path, _, _, _ = inspect(ls, ms)
        print("Lines (a,b,c) for a*x+b*y+c=0")
        for i, (a, b, c) in ls.items():
            print(i, a, b, c)
        print("Omitted pairs", [(i, j) for i, j in ms.items() if i < j])
        print("Cyclic corner list", path)
    else:
        ap.error("provide a line count or --check")
