# Extremal simple polygons on straight lines

For every even $n\ge4$, the maximum is $n(n-2)/2$. A second construction, adding eight lines at a time, attains the odd-order bounds as well. This gives the maximum for every $n\ge3$. [Full written proof](AllOrders.md) · [Even-order construction](EvenOrders.md) · [Public research record](https://lefttosolve.com/p/mo-513798)

## The six earlier Lean-certified cases

A simple polygon whose sides lie on 22 straight lines can have **220 sides**. This is the maximum. The same construction method settles five further even orders.

| Supporting lines | Maximum sides | Nonadjacent pairs checked |
| ---: | ---: | ---: |
| 22 | 220 | 23,870 |
| 24 | 264 | 34,452 |
| 26 | 312 | 48,204 |
| 28 | 364 | 65,702 |
| 30 | 420 | 87,570 |
| 32 | 480 | 114,480 |

Here a simple polygon has one closed boundary, distinct vertices, genuine turns at the vertices, and disjoint nonadjacent closed sides. Different sides may lie on the same straight line. Johnathan Will asked for the maximum number of sides when the number of supporting lines is prescribed. The October 2026 paper *Simple polygons whose sides lie on n lines* disproved the proposed formula at some odd orders and explicitly asked for the even-order maxima. Later Left to Solve desk notes #724076 and #729370 recorded exact even cases through 20 and a general counting proof. Desk notes #749940 and #751677 give reproducible witnesses for the six larger even orders above. A subsequent induction from a four-sided polygon proves the formula for every even order $n\ge4$. [General proof](EvenOrders.md) [Original question](https://mathoverflow.net/questions/513798/what-is-the-maximum-k-for-a-k-gon-inducible-with-an-n-line-arrangement) · [Paper, open questions](https://github.com/alexbers/neuro-articles/blob/main/papers/round1/Simple-polygons-whose-sides-lie-on-n-lines-a-parity-obstruction-and-constructions-October-8-2026/build/sections/limitations.tex) · [Project record](https://lefttosolve.com/p/mo-513798)

![The 220-sided polygon on 22 supporting lines, with a magnified view of its center](polygon-22.png)

## Why these values are upper bounds

Fix one of the supporting lines. Each polygon side on that line uses two distinct corner points. At each corner the polygon turns onto a different supporting line. That other line can supply at most one corner on the fixed line, since two distinct straight lines intersect at most once. Thus, if the fixed line carries $s$ sides, then $2s\le n-1$. Summing over the $n$ lines gives

$$
k\le n\left\lfloor\frac{n-1}{2}\right\rfloor.
$$

For even $n$, this is $n(n-2)/2$. In particular, 22 lines can carry at most 10 sides each. This argument allows vertical, parallel, and concurrent supporting lines. The Lean proof uses the finite counting lemma contributed by **betaww** in desk note #729370 and proves its geometric hypotheses for arbitrary real lines. [Project record](https://lefttosolve.com/p/mo-513798)

## A construction that reaches 220

Number the lines from 0 to 21. Give line $i$ the equation $y=ix+b_i$, using these intercepts in order.

```text
-6823 -6620 14054 -6597 4275 714 6285 -10127 15192 8046 14797
-17028 14513 -17369 -12835 11779 13532 -7569 19711 -2249 -5456 16162
```

Use the intersection of each pair of lines as a vertex except for these eleven pairs.

```text
(0,2) (1,3) (4,6) (5,21) (7,11) (8,12)
(9,13) (10,18) (14,15) (16,20) (17,19)
```

Each line now has 20 retained intersections. On each line, sort them by increasing $x$ and join the first to the second, the third to the fourth, and so on. Every retained intersection meets one segment from each of its two lines. The resulting graph has 220 vertices, each of degree two.

A degree-two graph can consist of several cycles. For these particular intercepts and omissions, tracing successive edges visits all 220 vertices before returning to the start. The certificate lists that cyclic order explicitly. Exact segment tests also establish that no two nonadjacent sides cross, overlap, or touch. Thus the construction yields one simple 220-gon and attains the upper bound.

For each larger order the certificate gives the line equations, the omitted matching, and the cyclically ordered vertices. The search varied a matching by reconnecting two pairs and favored changes that reduced the number of cycles. Correctness follows from the supplied witnesses and the upper bound. [All six certificates](certificates.json)

## Verification

Run the following in the directory containing the files, using Python 3.8 or later.

```sh
python3 verify.py
```

The verifier recomputes every intersection as a rational pair, checks the supporting line and turn at every corner, and checks all 374,278 pairs of nonadjacent closed sides across the six polygons. [Exact verifier](verify.py)

The Lean file defines the competing polygons in the real plane, including vertical support lines. Each of the six theorems states that the displayed number is the **greatest possible** number of sides. Its lower bound gives an explicit real polygon, and its upper bound covers all competing polygons. The integer coordinates used in the certificates represent a common rescaling of each rational drawing. Separating projections prove disjointness for all real points of each pair of sides.

Use Lean 4.33.1 and the Mathlib environment pinned by formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. From that Lake project, run `lake env lean -j1 /path/to/LinePolygons.lean`. On November 30, 2026 the pinned kernel accepted all six maximum theorems. The axiom audit listed only `propext`, `Classical.choice`, and `Quot.sound` for each. The theorem names range from `LinePolygon.N22.maximum` to `LinePolygon.N32.maximum` at even indices. [Lean proof](LinePolygons.lean) · [Pinned environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

The later local constructions are checked in [ReplacementChecks.lean](ReplacementChecks.lean) and [NineLineChecks.lean](NineLineChecks.lean). [ArrangementGeometry.lean](ArrangementGeometry.lean) proves the general upper bound for even orders and a local criterion for a cycle to be geometrically simple in the definitions of the [prospective competition statement](EvenOrderStatement.lean). The statement file has the single proof placeholder required for a proposed statement. The combinatorial and geometric lemmas do not use that declaration.

In the general construction, the rank of a crossing counts the retained points before it on its support. Two crossings on one support are joined when they have ranks $2j$ and $2j+1$. Lean proves that connectivity of these pairs and a parity test at each omission suffice for the sharp maximum. It verifies that the thin line replacement preserves general position, that a copied old side becomes one connected bundle with opposite continuations, and that it attaches to the old exterior segments at the correct ends. The omission test now holds at every crossing of the full replacement. Lean also proves that every retained central crossing lies on one connected path in the enlarged arrangement, and that the new distinguished crossing retains its occupied side and gap. [Omission proof](OmissionSafety.lean) · [Central path](CentralPassage.lean) · [Actual lifted side](LiftedReachability.lean)

The outstanding formalization must identify every interval in the polygon after the replacement, join the bundles with the central path, and carry the matching and distinguished support into the next iteration. [Rank test](CrossingRanks.lean) · [Geometric realization](NormalizedLines.lean) · [Replacement at rational scales](RepeatablePlacement.lean) · [Opposite continuations](PivotContinuations.lean) · [Bundle and exterior segments](LiftingSides.lean) · [Vertical passage](VerticalPassage.lean)

From the pinned Lake project, run `python3 /path/to/line-polygons/verify_replacements.py` to rebuild the formal modules in a fresh temporary directory and audit the named declarations. The proposed statement produces one expected placeholder warning. The audit fails if a checked result depends on that placeholder or any axiom beyond the three allowed by Left to Solve. [Build and audit script](verify_replacements.py)
