"""Independently verify the line-polygon witnesses with exact rational arithmetic.

Run with Python 3.8 or later. No external dependencies.
"""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def cross(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_segment(a, b, p):
    return (cross(a, b, p) == 0 and
            all(min(a[i], b[i]) <= p[i] <= max(a[i], b[i]) for i in range(2)))


def intersects(a, b, c, d):
    if any((on_segment(a, b, c), on_segment(a, b, d),
            on_segment(c, d, a), on_segment(c, d, b))):
        return True
    return cross(a, b, c) * cross(a, b, d) < 0 and cross(c, d, a) * cross(c, d, b) < 0


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify(record):
    n, k = record["n"], record["k"]
    lines = record["lines"]
    names = [tuple(v) for v in record["cycle"]]
    require(len(lines) == n and len({m for m, _ in lines}) == n, "line count or slopes")
    require(len(names) == k and k >= 3 and len(set(names)) == k, "cycle length or repetition")
    pairs = set(combinations(range(n), 2))
    require(set(names) <= pairs, "invalid vertex label")
    require(pairs - set(names) == {tuple(v) for v in record["missing"]}, "omitted pairs")
    points = {}
    for i, j in pairs:
        m, b = lines[i]
        mm, bb = lines[j]
        x = Fraction(bb - b, m - mm)
        points[i, j] = (x, m * x + b)
    require(len(set(points.values())) == len(pairs), "triple concurrence")
    v = [points[name] for name in names]
    supports = set()
    for i in range(k):
        shared = set(names[i]) & set(names[(i + 1) % k])
        require(len(shared) == 1, "unassigned side")
        line = shared.pop()
        supports.add(line)
        for x, y in (v[i], v[(i + 1) % k]):
            m, b = lines[line]
            require(y == m * x + b, "incidence")
        require(cross(v[i-1], v[i], v[(i + 1) % k]) != 0, "zero or straight corner")
    require(len(supports) == n, "unused line")
    tests = 0
    for i, j in combinations(range(k), 2):
        if j == i + 1 or (i == 0 and j == k - 1):
            continue
        require(not intersects(v[i], v[(i+1) % k], v[j], v[(j+1) % k]),
                f"nonadjacent sides {i} and {j} intersect")
        tests += 1
    require(2 * tests == k * (k - 3), "missing side comparison")
    return n, k, tests


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("certificates.json").read_text())
    for record in data:
        n, k, tests = verify(record)
        print(f"{n} lines, {k} genuine corners, {tests} nonadjacent pairs disjoint")
