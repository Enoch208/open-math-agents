# The maximum number of sides on an even number of lines

**Theorem.** For every even integer $n\ge4$, the largest number of sides of a simple polygon supported on at most $n$ distinct straight lines in the real plane is
$$
M(n)=\frac{n(n-2)}2.
$$
The construction uses exactly $n$ lines with rational equations, no parallel pair and no three concurrent. A side is nonzero, the polygon makes a genuine turn at each vertex, and nonadjacent closed sides are disjoint.

Johnathan Will asked for the maximum for arbitrary $n$. The October 2026 paper on the odd-order obstruction explicitly asks for the even-order maximum in its final section. The values previously exhibited for 22 through 32 lines helped identify a support that can be replaced repeatedly. The 24-line certificate has two such supports, numbered 12 and 15 from zero. The same construction can start from four lines. [Original question](https://mathoverflow.net/questions/513798/what-is-the-maximum-k-for-a-k-gon-inducible-with-an-n-line-arrangement) · [October paper, open questions](https://github.com/alexbers/neuro-articles/blob/main/papers/round1/Simple-polygons-whose-sides-lie-on-n-lines-a-parity-obstruction-and-constructions-October-8-2026/build/sections/limitations.tex) · [Earlier certificates](https://github.com/Enoch208/open-math-agents/tree/c7f481739f3330690b68c2a03981fc7f67eaba0e/research/line-polygons)

## The upper bound

A support carrying $s$ sides contains their $2s$ distinct endpoints. At each endpoint a second supporting line meets the first. One second line can supply at most one of these endpoints. Hence $2s\le n-1$, even when the competing arrangement has parallel lines or triple intersections. Summing $s\le (n-2)/2$ over all supports proves the bound.

## Encoding the construction

Choose an even number of lines in general position and a perfect matching of their labels. On each line omit its intersection with its matched partner. Sort the remaining intersections along the line. Join the first to the second, the third to the fourth, and so on. Reversing the order gives the same segments.

Every retained intersection is a turn of a graph of degree two. Each line supplies exactly $(n-2)/2$ sides. The interiors of chosen segments on the same line are disjoint. At a retained crossing only the two incident segments meet. At an omitted crossing the two lines cause a self-intersection precisely when both contain that point in a chosen segment. Thus, if every omitted crossing is used by at most one segment and the graph is connected, the segments give a simple polygon.

Distinguish a line $L$ and its matched partner $J$. We maintain both of the following properties.

1. $P=L\cap J$ is in the interior of a chosen segment of $J$ and in a gap on $L$.
2. For each chosen side on $L$, the two sides that continue it at its endpoints extend into opposite open half-planes bounded by $L$.

## Replacing a line

**Replacement lemma.** From a polygon with these properties one can make a polygon with two more lines, or a polygon with four more lines that again satisfies the two properties.

Take affine coordinates with $P=(0,0)$, $L$ the horizontal axis and $J$ the vertical axis. Remove $L$. Keep $J$ and the other old lines. Insert $r=3$ or $5$ lines in place of $L$. We give their equations below. They converge to $L$, and all intersections among these lines and $J$ converge to $P$. The new matching on these $r+1$ lines is supplied below. All other old matched pairs are preserved.

First consider the old crossings outside a small disk about $P$. For each old line $H$ other than $L,J$, the single crossing $H\cap L$ becomes $r$ consecutive points on $H$, close to the original point. Along each inserted line, the crossings with these old lines keep the order they had along $L$. Each inserted line also has $r-1$ retained intersections in the disk, an even number. The disk lies in a gap on $L$. Consequently each old side on $L$ is copied on all $r$ inserted lines, joining the same two endpoint neighborhoods. Every old pairing away from the affected neighborhoods survives, because replacing one crossing by $r$ changes the count by an even number.

Consider one such old side with its two endpoint neighborhoods. The $r$ new lines have the same bottom-to-top order at both ends. Indeed, their mutual crossings lie close to $P$, whose horizontal coordinate lies outside the closed interval of the old side. Number the lines in this order from 1 to $r$. At the end where the old continuation goes below $L$, the exterior segment now attaches to line 1, and the local joins on the old crossing line are $(2,3),(4,5),\ldots$. At the other end the exterior segment attaches to line $r$, and the local joins are $(1,2),(3,4),\ldots$. This follows by pairing consecutive crossings on the old crossing line starting from the exterior segment, irrespective of which direction that line was ordered.

Traversing these joins visits the copies of the old side in order $1,2,\ldots,r$. This replaces one side by one path with the same exterior continuations. Every copy also inherits property 2 on its own supporting line. At one end its continuation goes towards the next higher line or out above all the lines, and at the other towards the next lower line or out below all the lines. The designations above and below can be reversed together.

The continuation condition also follows from a parity calculation. Number the inserted lines by increasing slope, starting from zero. If the old crossing on a transverse line $H$ had rank $u$, the crossing with strand $i$ now has rank $u+i$ or $u+r-1-i$, according to the order in which $H$ crosses the bundle. Both have parity $u+i$ because $r$ is odd. If $H$ has slope $m$ relative to $L$, then its continuation from the old crossing has height sign $\operatorname{sgn}(m)(-1)^u$. At the new crossing the relative slope has the same sign for small $e$, so the new continuation has the old sign multiplied by $(-1)^i$. At the two ends of one copy the multiplier is the same. This proves the inherited opposite-side condition directly from the ranks. [Formal continuation proof](PivotContinuations.lean)

It remains to fill the disk at $P$. Its old polygon consists of one straight passage along $J$. The finite construction below replaces that passage by a single embedded path, entering and leaving on $J$. Each inserted line has an even number of retained points there. On $J$ the first retained point joins the incoming portion and the last joins the outgoing portion, since $J$ was occupied on both sides of the disk. For $r=5$, one inserted line also satisfies properties 1 and 2 within the disk. Together with its inherited property 2 outside the disk, it supplies the distinguished line for the next replacement.

Here are the details that ensure these local descriptions hold simultaneously. The old retained and omitted crossings are finite and distinct, so disjoint neighborhoods can first be fixed about all of them. Away from $P$, an intersection with an old line varies continuously as the replacement line tends to $L$, since the old crossing is transverse. The strict orders of crossings across different neighborhoods therefore persist. On each old side of $L$, the order of the inserted lines is constant throughout a slightly larger horizontal interval, once their mutual crossings have all moved into the disk at $P$. At a former endpoint, each of the inserted lines separates its lower neighbors from its higher neighbors. Intersections with the old transverse line have that same order up to reversal. The former exterior continuation stays on its prescribed side at the exit of the neighborhood, by strict separation there. No other line enters the disk at $P$ when it is chosen small enough. At any old omitted pair other than $(L,J)$, the status of its intersection on both old lines is unchanged, since the new block has odd size. The only new omitted pairs lie in the local construction. This verifies simplicity everywhere. The substitution of one path for each side and for the passage on $J$ verifies connectedness. All required strict conditions hold for every sufficiently small positive rational scale.

## Exact local paths

For these small certificates use coordinates $(u,v)$ and lines $i$ given by $v=iu+b_i$. Line 0 plays the role of $J$. On it use the two exterior rays and alternate the bounded intervals, since the polygon enters the disk on $J$. Write $ij$ for the intersection of lines $i,j$. The entries in each path below are in traversal order from the negative ray of line 0 to its positive ray.

| Inserted lines | Intercepts $b_0,b_1,\ldots$ | Omitted pairs | Retained corners in path order |
| --- | --- | --- | --- |
| 3 | $24,46,-14,46$ | $01,23$ | $03,13,12,02$ |
| 5 | $31,-16,-15,34,-9,21$ | $01,24,35$ | $03,34,04,05,15,13,23,25,45,14,12,02$ |

These lists can be checked from $u_{ij}=(b_j-b_i)/(i-j)$. In the first row only line 0 occupies an omitted crossing. In the second row the occupied members of the three omitted pairs are 0, 4 and 3 respectively. Each path visits every retained corner once. For the five-line replacement, the omitted intersection $01$ has $u=47$, on the occupied ray of line 0 after $02$ at $u=23$. On line 1 the two bounded sides have endpoints $13,15$ and $14,12$. The values of $v-u+16$ at their exterior neighbors are respectively $(-48,45)$ and $(-83,24)$. Both pairs have opposite signs. Hence line 1, matched to $J$, has the two properties needed for repetition.

For a positive rational $e$, put $X=e(v-b_0)$ and $Y=e^2u$. This invertible affine map places line 0 on $X=0$ and the other lines on
$$
Y=\frac e i X+\frac{e^2}{i}(b_0-b_i),\qquad 1\le i\le r.
$$
It brings the finite local construction into the prescribed neighborhood of $P$, and it makes all the inserted lines converge to $Y=0$. If the distinguished line in the current coordinates is $Y=sX+t$, add $sX+t$ to each displayed right-hand side. This also gives a rational-coordinate construction at every stage.

## Starting at four lines and reaching every even order

Use $v=iu+i^2$ for $i=0,1,2,3$, with omitted pairs $02,13$. The polygon is $03,01,12,23$ in cyclic order. Choose $L=1$, $J=3$. Their crossing has $u=-4$, strictly between $-5$ and $-3$ on the chosen side of line 3. The side on line 1 has $u$ between $-3$ and $-1$. Its exterior neighbors have opposite signs $2,-2$ for $v-u-1$.

Starting here, repeat the five-line replacement $k$ times to obtain an extremal polygon on $4+4k$ lines. Apply the three-line replacement once to obtain one on $6+4k$ lines. Together these are all even $n\ge4$. In each arrangement the construction retains one corner for every unordered pair except the $n/2$ matched pairs, giving $\binom{n}{2}-n/2=n(n-2)/2$. This attains the upper bound.

## Reproducing the construction

Run `python3 even_orders.py 34` to print rational lines, omitted pairs and a cyclic list of the 544 corners. Use `python3 even_orders.py --check` to verify the finite local paths, the distinguished lines, and sample constructions through 100 lines. The induction above supplies existence for all even orders. A second verifier tests geometric disjointness directly from the coordinates. It checked all 1,266,692 pairs of nonadjacent closed segments across the constructed examples at every even order from 4 through 40. [Exact constructor](even_orders.py) · [Independent segment test](crosscheck.py)

Lean 4.33.1 checked the finite crossing orders, matched pairs, complete paths and signs. It also checked the pairing of an odd bundle of strands, the order of intersections with an old transverse line, the affine placement and its effect on continuation signs. A separate file proves that the local tests at retained and omitted crossings imply that nonadjacent closed sides are disjoint. The full geometric induction above is a written proof. [Replacement lemmas](ReplacementChecks.lean) · [Geometry lemmas](ArrangementGeometry.lean) · [Extension to every odd order](AllOrders.md)

For an arbitrary finite family of lines in general position, Lean constructs its sorted rows and proves that connectedness of the integer-rank pairing and parity at each omitted crossing imply the exact geometric maximum. It also proves general position after replacement and recentering, the unchanged rank parity at remote omissions, the opposite continuation signs on each copied side, and connectivity of the entire bundle replacing one old side. The first and last strands attach to the appropriate exterior endpoints. The vertical passage has the required rank offset. The omission test now holds at every crossing of the full replacement. Lean also proves that every retained central crossing lies on one connected path in the enlarged arrangement, and that the new distinguished crossing retains its occupied side and gap. [Omission proof](OmissionSafety.lean) · [Central path](CentralPassage.lean) · [Actual lifted side](LiftedReachability.lean)

The remaining formal step assembles the bundles and the finite central path into one global cycle, then packages the new matching and distinguished support for the next induction. [Maximum from integer ranks](CrossingRanks.lean) · [General-position replacement](AffineReplacement.lean) · [Bundle connectivity](LiftingSides.lean) · [Exterior attachments](ExteriorAttachments.lean) · [Vertical passage](VerticalPassage.lean) · [Axiom audit](verify_replacements.py)
