# The maximum number of sides of a simple polygon on a prescribed number of lines

Let $M(n)$ be the maximum number of sides of a simple polygon whose sides lie on at most $n$ distinct real affine lines. Every side is nonzero, consecutive sides have different supporting lines, and two nonadjacent closed sides are disjoint. For every $n\ge 3$,
$$
M(n)=
\begin{cases}
n(n-2)/2,& n\text{ even},\\
\binom n2,& n\equiv3,5\pmod 8,\\
\binom n2-3,& n\equiv1,7\pmod 8.
\end{cases}
$$
The construction uses exactly $n$ rational lines in general position. In particular, $M(19)=171$ and $M(21)=210$.

Johnathan Will asked for the maximum in July 2026. The October paper *Simple polygons whose sides lie on n lines: a parity obstruction and constructions* disproved the proposed equality at odd orders $n\equiv\pm1\pmod8$. Its first three open questions ask whether the two odd bounds can always be attained and what happens at every even order. Its parity upper bound and two of its finite starting configurations are used here. [Original question](https://mathoverflow.net/questions/513798/what-is-the-maximum-k-for-a-k-gon-inducible-with-an-n-line-arrangement) · [October paper and verification record](https://proofxiv.org/problems/simple-polygons-with-sides-on-n-lines-maximum-number-of-sides-mathoverflow-513798) · [Open questions in the paper](https://github.com/alexbers/neuro-articles/blob/main/papers/round1/Simple-polygons-whose-sides-lie-on-n-lines-a-parity-obstruction-and-constructions-October-8-2026/build/sections/limitations.tex)

## Upper bounds and even orders

A line carrying $s$ sides has $2s$ distinct polygon vertices on it. Each requires a different second supporting line, so $2s\le n-1$. Summing over the supports gives $M(n)\le n\lfloor(n-1)/2\rfloor$. The October paper proves that at $n\equiv1,7\pmod8$ a simple polygon must lose at least three of the $\binom n2$ possible crossings. Its proof allows arbitrary supporting lines. For even $n$, the accompanying proof constructs equality from four lines by repeatedly replacing one line by five, with a final three-line replacement when needed. [Even-order proof](EvenOrders.md) · [Odd parity theorem](https://github.com/alexbers/neuro-articles/blob/main/papers/round1/Simple-polygons-whose-sides-lie-on-n-lines-a-parity-obstruction-and-constructions-October-8-2026/build/sections/parity.tex) · [Geometric reduction](https://github.com/alexbers/neuro-articles/blob/main/papers/round1/Simple-polygons-whose-sides-lie-on-n-lines-a-parity-obstruction-and-constructions-October-8-2026/build/sections/reduction.tex)

## A replacement for odd orders

In an odd arrangement retain all pairwise intersections, or omit just the three crossings among three specified lines. Each line has an even number of retained points. Pair them consecutively in order along the line. If the resulting segments form one cycle and at most one line covers each omitted point, we have a simple polygon. Every retained crossing then contributes one corner. Indeed, on any one line the chosen closed intervals are disjoint, and two different supporting lines can meet only at their common crossing. At a retained crossing only the two incident sides are present. This proves the criterion, including at omitted points.

Choose a distinguished line $L$ incident with no omitted crossing. On $L$ mark one chosen side $I$. At both ends of every other side of $L$, require that the two exterior continuations go into opposite open half-planes of $L$. The continuations of $I$ may go to the same side or to opposite sides. We call these the two types of $I$. All lines in the constructions below are graphs in the chosen coordinates.

**Lemma.** Such a polygon on $n$ lines gives one on $n+8$ lines with exactly the same omitted pairs and a distinguished side of the same type.

**Proof.** Take a rational point in the interior of $I$, for example its midpoint. Translate it to the origin and subtract the equation of $L$ from the vertical coordinate. Write $I$ horizontally from left to right. Reflect the vertical coordinate if needed so the exterior continuation at the left end goes below $L$. Remove $L$, keep every other old line, and insert the nine lines
$$
y=e i x+e^2 b_i,\qquad i=0,\ldots,8,
$$
for sufficiently small rational $e>0$. The intercepts are given in the table below. In the coordinates $(u,v)=(x/e,y/e^2)$ these nine lines are exactly $v=iu+b_i$. All their mutual crossings concentrate at the chosen interior point of $I$.

Every old crossing with $L$ is retained. It becomes nine consecutive intersections on its old transverse line. Subsequent pairings on that line keep their parity since the block adds eight crossings. On each inserted line the old transverse lines occur in their order along $L$. Its eight intersections with the other inserted lines lie between the two old ends of $I$. No omitted point has changed coverage on an old line. The inserted supports have no omissions.

Consider an unmarked side of $L$. Its two endpoint neighborhoods are on the same side of $x=0$, so the nine transverse heights have the same order at both ends of this side. The exterior continuation attaches to the lowest copy at one end and to the highest at the other. At the low end the local joins are copies $2$ to $3$, $4$ to $5$, and so forth, numbering the heights $1$ through $9$. At the high end they are $1$ to $2$, $3$ to $4$, and so forth. Consequently one path traverses all nine copies from one old continuation to the other. On each copy its two own continuations go to opposite sides. This also covers a reversal of the height order. [Endpoint pairing and stability](EvenOrders.md)

### The marked side

The order reverses across the marked side because all nine lines cross one another inside it. We verify the entire replacement there. In model coordinates let $L_i$ and $R_i$ be the points on line $i$ at $u=-64$ and $u=64$, respectively. Write $ij$ for the intersection of lines $i<j$. Each of the 36 internal crossings is strictly between the two banks. Along each line, pair consecutively its ten points, including both bank endpoints. On the left bank append an exterior endpoint below all nine and pair the ten in height order. Do the same on the right, using an exterior endpoint below for the same-side type and above for the opposite-side type.

| Type of the marked side | $b_0,\ldots,b_8$ | Next distinguished line | Signs on its five sides from left to right |
| --- | --- | ---: | --- |
| Same | $-8,3,24,-12,-17,-15,-7,-1,-5$ | 1 | $+-,\ -+,\ +-,\ --,\ -+$ |
| Opposite | $-21,-13,24,20,2,-8,18,11,-20$ | 0 | $-+,\ +-,\ -+,\ +-,\ -+$ |

Here are the two paths from the left exterior endpoint to the right exterior endpoint, with the exterior endpoints suppressed. Line pairs and bank labels are as just defined.

**Same-side path**
```text
L8 58 57 L7 L6 56 L5 L4 47 67 46 48 38 36 68 08 06 16
18 78 17 01 07 37 L3 L2 12 L1 L0 02 28 R8 R7 27 26 R6
R5 25 24 R4 R3 23 R2 R1 13 34 14 15 35 03 05 45 04 R0
```

**Opposite-side path**
```text
L8 08 R0 R1 18 58 15 17 07 05 57 L7 L6 56 L5 L4 46 06
04 14 16 36 03 01 13 L3 L2 12 L1 L0 02 26 67 27 23 37
47 48 28 25 45 24 R2 R3 34 R4 R5 35 38 68 R6 R7 78 R8
```

These finite certificates can be checked by sorting $u_{ij}=(b_i-b_j)/(j-i)$ and the heights $\pm64i+b_i$ on the banks. Each walk contains all 36 ordinary crossings and all 18 bank endpoints exactly once. Its edges, including the two exterior attachments, are exactly the paired intervals. The last table column records the signs of $v-i u-b_i$ at the exterior neighbors at each end of each marked-line side. For the same-side case the exceptional side is $15$ to $14$ on line 1. In the opposite-side case any of the five sides on line 0 may be marked. The exact verifier includes the sorted rows, both walks, line incidence, and the signed-height tests. [Finite certificates](NineLineChecks.lean) · [Rational reconstruction](odd_orders.py)

It remains to justify using vertical banks at $\pm64$ in place of the two actual old transverse lines. Let their original abscissas on $L$ be $a<0<b$. The intersections of all nine new lines with these old transversals converge respectively to $(a,0)$ and $(b,0)$, since both crossings are transverse. In model coordinates their abscissas therefore tend uniformly to $-\infty$ and $+\infty$. Beyond $|u|=64$ no two model lines cross. The old left transverse crosses the nine graphs in their height order or its reversal, and the exterior portion exits below all of them. To see the order, traverse it from its below end. At each height function $y-e i x-e^2b_i$ its derivative along this transverse has the same nonzero sign for small $e$. A lower graph is therefore crossed before a higher graph. The right transverse obeys the same rule with the specified exterior sign. All joins are thus unchanged.

The sign of a bank neighbor relative to the next distinguished line is unchanged on stretching either bank: it is determined by the fixed order of the nine graphs on that side of the cluster. For a virtual exterior neighbor it is determined by which side the old continuation enters. For an internal neighbor it is the sign at the displayed model crossing, preserved by the affine map up to a common reflection. The exceptional-side designation therefore transfers to the true drawing. Finitely many strict old crossing orders, including the separation of the cluster from all other old vertices, hold simultaneously for all sufficiently small $e$. In particular the arrangement remains in general position.

The marked side has now been replaced by the single path just verified, and every other old side on $L$ by a single path. On the other old supports the remaining intervals connect precisely their former endpoint neighborhoods. Traversing the original boundary consequently traverses the new boundary once, with every retained crossing accounted for. The omitted-crossing criterion proves simplicity. The new distinguished line still avoids every omission, and all its unmarked sides have opposite continuations. This proves the lemma.

## The four initial arrangements

Number the lines from zero. For $n=3$ and $n=5$, use $v=iu+b_i$ with $b=(0,1,4)$ and $b=(0,1,-4,-2,-4)$, respectively. For $n=7$ and $n=9$, use the integer equations in Table 1 of the October paper, in their given order. Its $7$-line polygon omits the triangle on labels $2,3,5$ and its $9$-line polygon the triangle on labels $0,1,8$, after converting to zero-based labels. Pair the remaining crossings consecutively. [Published integer equations](https://github.com/alexbers/neuro-articles/blob/main/papers/round1/Simple-polygons-whose-sides-lie-on-n-lines-a-parity-obstruction-and-constructions-October-8-2026/build/sections/constructions.tex)

| Initial $n$ | Corners | Chosen line | Marked side | Exterior signs on that line, from left to right |
| ---: | ---: | ---: | --- | --- |
| 3 | 3 | 0 | $02$ to $01$ | $--$ |
| 5 | 10 | 0 | $01$ to $03$ | $+-,\ -+$ |
| 7 | 18 | 0 | $05$ to $01$ | $+-,\ -+,\ ++$ |
| 9 | 33 | 2 | $26$ to $12$ | $+-,\ -+,\ +-,\ -+$ |

An exact Lean certificate checks the four base cycles, their crossing orders, the omitted crossings, and the marked-side conditions in the table. [Seed certificates](NineLineChecks.lean)

The four seeds cover all odd residues modulo eight. Repeating the lemma gives a single simple polygon on every odd $n\ge3$ with precisely the seed's zero or three omitted crossings. It has $\binom n2$ or $\binom n2-3$ vertices as asserted. Together with the upper bounds and even-order proof, this proves the formula.

## Reproduction and verification

Run `python3 odd_orders.py 19` or `python3 odd_orders.py 21` for exact supporting lines and the cyclic sequence of all their corners. The constructor selects a positive rational scale and reduces it until all intersection, connectivity and continuation checks pass. The lemma proves termination at each stage. Run `python3 even_orders.py 34` for the corresponding even-order example. The separate segment test checked all 2,450,090 pairs of nonadjacent closed sides in the constructed drawings for every integer $n$ from 3 through 40. [Segment test](crosscheck.py)

The all-orders result above is a written proof. The Lean files certify the general counting bound, the finite even-order witnesses previously exhibited, the local replacements and several general geometry and pairing lemmas. The complete inductive construction and the cited odd parity upper bound still require end-to-end Lean proofs for a kernel-certified all-orders theorem.

For the even construction, Lean turns integer crossing ranks into a genuine simple polygon under the connectivity and omission tests. It proves for arbitrary many old lines that each replaced side becomes a connected bundle, that opposite-side continuations are inherited, and that the exterior intervals join the appropriate strands. A common rational scale preserves general position on the enlarged line family. The omission test now holds at every crossing of the full replacement. Lean also proves that every retained central crossing lies on one connected path in the enlarged arrangement, and that the new distinguished crossing retains its occupied side and gap. [Omission proof](OmissionSafety.lean) · [Central path](CentralPassage.lean) · [Actual lifted side](LiftedReachability.lean)

The final assembly and iteration of these components remain in the written proof. [Geometric maximum criterion](OrientedCrossings.lean) · [General-position placement](RepeatablePlacement.lean) · [Bundle connectivity](LiftingSides.lean) · [Exterior attachments](ExteriorAttachments.lean) · [Rebuild and audit](verify_replacements.py)
