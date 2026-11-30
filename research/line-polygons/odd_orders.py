"""Exact extremal simple polygons on an odd number of supporting lines."""
import argparse
from fractions import Fraction as Q
from itertools import combinations

# (integer intercepts, the support distinguished after replacement)
SAME = ([-8, 3, 24, -12, -17, -15, -7, -1, -5], 1)
OPPOSITE = ([-21, -13, 24, 20, 2, -8, 18, 11, -20], 0)

# ax + by = c. Table 1 of the October 2026 paper on the parity obstruction.
SEVEN = [
    (-6, 17, -74), (0, -19, -95), (-19, 14, -98), (4, -7, 8),
    (-19, 13, -44), (8, 11, 41), (-6, 2, -41),
]
NINE = [
    (-22, 6, -118), (-14, -23, 103), (18, -2, 91), (11, -6, -43),
    (-24, 1, -136), (27, 23, 49), (-3, 8, -149), (14, -2, -14), (16, 21, -33),
]


def key(i, j):
    return (i, j) if i < j else (j, i)


def crossing_rows(lines):
    points = {}
    rows = {i: [] for i in lines}
    for i, j in combinations(lines, 2):
        slope, intercept = lines[i]
        other_slope, other_intercept = lines[j]
        if slope == other_slope:
            raise ValueError("parallel lines")
        x = Q(other_intercept - intercept, slope - other_slope)
        vertex = key(i, j)
        points[vertex] = (x, slope*x + intercept)
        rows[i].append(vertex)
        rows[j].append(vertex)
    if len(set(points.values())) != len(points):
        raise ValueError("concurrent triple")
    return {i: sorted(row, key=lambda v: points[v][0]) for i, row in rows.items()}, points


def trace(rows, start=None, stop=None):
    adjacency = {}
    sides = {}
    for i, row in rows.items():
        assert len(row) % 2 == 0
        sides[i] = list(zip(row[::2], row[1::2]))
        for u, v in sides[i]:
            adjacency.setdefault(u, []).append(v)
            adjacency.setdefault(v, []).append(u)
    assert all(len(neighbors) == (1 if u in (start, stop) else 2)
               for u, neighbors in adjacency.items())
    first = start if start is not None else next(iter(adjacency))
    current, previous = first, None
    seen, walk = set(), []
    while current not in seen:
        seen.add(current)
        walk.append(current)
        options = [v for v in adjacency[current] if v != previous]
        if not options:
            break
        previous, current = current, options[0]
    if len(seen) != len(adjacency) or current != (first if stop is None else stop):
        raise ValueError("more than one component")
    return walk, adjacency, sides


def exterior_heights(slope, intercept, edge, points, adjacency):
    def height(u, v):
        w = next(neighbor for neighbor in adjacency[u] if neighbor != v)
        x, y = points[w]
        return y - slope*x - intercept

    u, v = edge
    result = height(u, v), height(v, u)
    assert all(result)
    return result


def inspect(lines, omitted):
    """Test every crossing and return the possible distinguished sides."""
    ordered, points = crossing_rows(lines)
    retained = {}
    occupied = set()
    for i, row in ordered.items():
        keep = []
        for v in row:
            if v not in omitted:
                keep.append(v)
            elif len(keep) % 2:
                if v in occupied:
                    raise ValueError("both lines occupy an omitted point")
                occupied.add(v)
        retained[i] = keep
    walk, adjacency, sides = trace(retained)
    eligible = {}
    for i, edges in sides.items():
        if any(i in pair for pair in omitted):
            continue
        possible, exceptional = [], []
        for u, v in edges:
            left, right = exterior_heights(*lines[i], (u, v), points, adjacency)
            choice = (u, v, left > 0, right > 0, (points[u][0]+points[v][0])/2)
            possible.append(choice)
            if (left > 0) == (right > 0):
                exceptional.append(choice)
        if len(exceptional) <= 1:
            eligible[i] = exceptional or possible
    return walk, eligible, points


def local_model(same):
    """Return signed heights, sorted rows and the entire 56-point local path."""
    intercepts, pivot = SAME if same else OPPOSITE
    lines = {i: (Q(i), Q(b)) for i, b in enumerate(intercepts)}
    rows, points = crossing_rows(lines)
    for i, b in enumerate(intercepts):
        assert all(-64 < points[v][0] < 64 for v in rows[i])
        points[i, 9] = (-64, -64*i + b)
        points[i, 10] = (64, 64*i + b)
        rows[i] = [(i, 9), *rows[i], (i, 10)]
    start, stop = (11, 0), (11, 1)
    points[start] = (-64, -2000)
    points[stop] = (64, -2000 if same else 2000)
    for bank, end in [(9, start), (10, stop)]:
        rows[bank] = sorted([(i, bank) for i in range(9)] + [end], key=lambda v: points[v][1])
    walk, adjacency, sides = trace(rows, start, stop)
    heights = [exterior_heights(*lines[pivot], edge, points, adjacency) for edge in sides[pivot]]
    assert len(walk) == 56 and sum(a*b > 0 for a, b in heights) == int(same)
    return rows, points, walk, sides[pivot], heights


def seed(n):
    if n in (3, 5):
        b = [0, 1, 4] if n == 3 else [0, 1, -4, -2, -4]
        return {i: (Q(i), Q(v)) for i, v in enumerate(b)}, set()
    data, triangle = (SEVEN, [2, 3, 5]) if n == 7 else (NINE, [0, 1, 8])
    return {i: (Q(-a, b), Q(c, b)) for i, (a, b, c) in enumerate(data)}, set(combinations(triangle, 2))


def replace(lines, pivot, side, scale):
    a, b = lines[pivot]
    _, _, left_above, right_above, center = side
    intercepts, next_pivot = SAME if left_above == right_above else OPPOSITE
    sign = -1 if left_above else 1
    new = {i: line for i, line in lines.items() if i != pivot}
    first = max(lines) + 1
    for i, intercept in enumerate(intercepts):
        new[first+i] = (a + sign*scale*i, b + sign*(scale**2*intercept - scale*i*center))
    return new, first + next_pivot


def construct(n):
    if n < 3 or n % 2 == 0:
        raise ValueError("choose an odd number of lines, at least 3")
    lines, omitted = seed(3 + (n-3) % 8)
    walk, eligible, _ = inspect(lines, omitted)
    pivot = next(iter(eligible))
    scale = Q(1, 1000)
    while len(lines) < n:
        side = eligible[pivot][0]
        while True:
            candidate, chosen = replace(lines, pivot, side, scale)
            try:
                path, choices, _ = inspect(candidate, omitted)
                if chosen in choices:
                    break
            except ValueError:
                pass
            scale /= 10
        lines, pivot, eligible, walk = candidate, chosen, choices, path
        scale /= 100
    return lines, omitted, walk


def maximum(n):
    return n*(n-1)//2 - (3 if n%8 in (1, 7) else 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        for same in [True, False]:
            _, _, path, _, heights = local_model(same)
            print("same" if same else "opposite", "path length", len(path), "exterior heights", heights)
        for n in [*range(3, 60, 2), 65, 81, 99]:
            _, _, walk = construct(n)
            assert len(walk) == maximum(n)
            print(n, len(walk), flush=True)
    elif args.n is not None:
        lines, omitted, walk = construct(args.n)
        print("Lines (slope, intercept)")
        for i, line in lines.items():
            print(i, *(str(a) for a in line))
        print("Omitted pairs", sorted(omitted))
        print("Cyclic corner list", walk)
    else:
        parser.error("provide a line count or --check")
