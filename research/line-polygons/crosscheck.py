"""Direct closed-segment intersection test of the rational polygon constructors."""

from itertools import combinations
from math import lcm
from even_orders import construct, crossing, inspect
import odd_orders


def direct(n):
    if n % 2:
        lines, _, corners = odd_orders.construct(n)
        # Recompute every intersection from the two supporting equations.
        eq = {i: (m, -1, b) for i, (m, b) in lines.items()}
        rational = [crossing(eq[a], eq[b]) for a, b in corners]
        expected = odd_orders.maximum(n)
    else:
        lines, mates = construct(n)
        corners, _, _, _ = inspect(lines, mates)
        rational = [crossing(lines[a], lines[b]) for a, b in corners]
        expected = n * (n - 2) // 2
    denominator = lcm(*(r.denominator for p in rational for r in p))
    pts = [(int(x * denominator), int(y * denominator)) for x, y in rational]
    k = len(pts)
    assert k == expected and len(set(pts)) == k

    def cross(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    assert all(cross(pts[i - 1], p, pts[(i + 1) % k]) for i, p in enumerate(pts))
    edges = list(zip(pts, pts[1:] + pts[:1]))
    boxes = [(min(a, c), max(a, c), min(b, d), max(b, d)) for (a, b), (c, d) in edges]
    checked = 0
    for i, j in combinations(range(k), 2):
        if j == i + 1 or (i == 0 and j == k - 1):
            continue
        checked += 1
        x, u, y, v = boxes[i]
        z, w, t, h = boxes[j]
        if u < z or w < x or v < t or h < y:
            continue
        a, b = edges[i]
        c, d = edges[j]
        assert (
            cross(a, b, c) * cross(a, b, d) > 0 or cross(c, d, a) * cross(c, d, b) > 0
        ), (n, i, j)
    print(n, k, checked, flush=True)


if __name__ == "__main__":
    import sys

    for n in map(int, sys.argv[1:]):
        direct(n)
