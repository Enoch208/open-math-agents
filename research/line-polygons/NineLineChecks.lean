import Mathlib

/-! Exact paths and signed continuation tests in the nine-line replacement.
All coordinates here are scaled by 840. The two auxiliary vertical banks have
abscissas ±64 and the two terminal markers encode just the exterior directions. -/
namespace OddLineReplacement

abbrev Vertex := ℕ × ℕ
abbrev Edge := Vertex × Vertex

def expected : List Vertex :=
  (List.range 9).flatMap (fun j => (List.range j).map fun i => (i,j)) ++
  (List.range 9).flatMap (fun i => [(i,9),(i,10)]) ++ [(11,0),(11,1)]

def coordinate (b : List ℤ) (same : Bool) (v : Vertex) : ℤ × ℤ :=
  if v.1 = 11 then
    if v.2 = 0 then (-64*840,-2000*840)
    else (64*840, if same then -2000*840 else 2000*840)
  else
    let x : ℤ := if v.2 = 9 then -64*840 else if v.2 = 10 then 64*840 else
      840 * (b[v.1]! - b[v.2]!) / ((v.2 : ℤ) - v.1)
    (x, (v.1 : ℤ)*x+840*b[v.1]!)

def belongs (i : ℕ) (v : Vertex) : Bool :=
  if v.1 = 11 then (v.2=0 && i=9) || (v.2=1 && i=10)
  else v.1 == i || v.2 == i

def incident (b : List ℤ) (i : ℕ) (p : ℤ × ℤ) : Bool :=
  if i = 9 then p.1 == -64*840 else if i = 10 then p.1 == 64*840
  else p.2 == (i : ℤ)*p.1+840*b[i]!

def pairs {α : Type} : List α → List (α × α)
  | x :: y :: xs => (x,y) :: pairs xs
  | _ => []

def un (p : Edge) : Edge :=
  if p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 ≤ p.2.2) then p else (p.2,p.1)

def exterior (path : List Vertex) (v other : Vertex) : Vertex :=
  let i := path.idxOf v
  let prev := path[i-1]!
  if prev = other then path[i+1]! else prev

def valid (b : List ℤ) (same : Bool) (rows : List (List Vertex)) (path : List Vertex)
    (pivot : ℕ) (exception : Option Edge) : Bool :=
  let point := coordinate b same
  let idx := List.range 11
  let height := fun v => (point v).2 - (pivot : ℤ)*(point v).1 - 840*b[pivot]!
  let edges := idx.flatMap fun i => (pairs rows[i]!).map un
  b.length == 9 && rows.length == 11 && pivot < 9 &&
    decide ((expected.map point).Nodup) &&
    (idx.all fun i =>
      let row := rows[i]!
      let axis := fun v => if i < 9 then (point v).1 else (point v).2
      decide (row.Perm (expected.filter (belongs i))) &&
      (row.all fun v => incident b i (point v)) &&
      decide (row.Pairwise fun v w => axis v < axis w)) &&
    path.head? == some (11,0) && path.getLast? == some (11,1) &&
    decide (path.Perm expected) && decide (((path.zip path.tail).map un).Perm edges) &&
    (pairs rows[pivot]!).all fun (v,w) =>
      let side := height (exterior path v w) * height (exterior path w v)
      if some (un (v,w)) = exception then decide (0 < side) else decide (side < 0)

def sameB : List ℤ := [-8, 3, 24, -12, -17, -15, -7, -1, -5]
def sameRows : List (List Vertex) :=
  [[(0,9),(0,2),(0,1),(0,7),(0,8),(0,6),(0,3),(0,5),(0,4),(0,10)],
   [(1,9),(1,2),(0,1),(1,7),(1,8),(1,6),(1,5),(1,4),(1,3),(1,10)],
   [(2,9),(1,2),(0,2),(2,8),(2,7),(2,6),(2,5),(2,4),(2,3),(2,10)],
   [(3,9),(3,7),(3,6),(3,8),(0,3),(3,5),(3,4),(1,3),(2,3),(3,10)],
   [(4,9),(4,7),(4,6),(4,8),(4,5),(0,4),(3,4),(1,4),(2,4),(4,10)],
   [(5,9),(5,6),(5,7),(5,8),(4,5),(0,5),(3,5),(1,5),(2,5),(5,10)],
   [(6,9),(5,6),(6,7),(4,6),(3,6),(6,8),(0,6),(1,6),(2,6),(6,10)],
   [(7,9),(5,7),(6,7),(4,7),(3,7),(0,7),(1,7),(7,8),(2,7),(7,10)],
   [(8,9),(5,8),(4,8),(3,8),(6,8),(0,8),(1,8),(7,8),(2,8),(8,10)],
   [(11,0),(8,9),(7,9),(6,9),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9)],
   [(11,1),(0,10),(1,10),(2,10),(3,10),(4,10),(5,10),(6,10),(7,10),(8,10)]]
def samePath : List Vertex :=
  [(11,0),(8,9),(5,8),(5,7),(7,9),(6,9),(5,6),(5,9),(4,9),(4,7),(6,7),(4,6),(4,8),(3,8),(3,6),(6,8),(0,8),(0,6),(1,6),(1,8),(7,8),(1,7),(0,1),(0,7),(3,7),(3,9),(2,9),(1,2),(1,9),(0,9),(0,2),(2,8),(8,10),(7,10),(2,7),(2,6),(6,10),(5,10),(2,5),(2,4),(4,10),(3,10),(2,3),(2,10),(1,10),(1,3),(3,4),(1,4),(1,5),(3,5),(0,3),(0,5),(4,5),(0,4),(0,10),(11,1)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem same_verified : valid sameB true sameRows samePath 1 (some ((1,4),(1,5))) = true := by
  decide +kernel

def oppositeB : List ℤ := [-21, -13, 24, 20, 2, -8, 18, 11, -20]
def oppositeRows : List (List Vertex) :=
  [[(0,9),(0,2),(0,3),(0,1),(0,6),(0,4),(0,7),(0,5),(0,8),(0,10)],
   [(1,9),(1,2),(1,3),(0,1),(1,6),(1,4),(1,7),(1,5),(1,8),(1,10)],
   [(2,9),(1,2),(0,2),(2,6),(2,7),(2,3),(2,8),(2,5),(2,4),(2,10)],
   [(3,9),(1,3),(0,3),(3,6),(3,7),(2,3),(3,8),(3,5),(3,4),(3,10)],
   [(4,9),(4,6),(0,4),(1,4),(4,7),(4,8),(4,5),(2,4),(3,4),(4,10)],
   [(5,9),(5,6),(5,7),(0,5),(1,5),(5,8),(4,5),(2,5),(3,5),(5,10)],
   [(6,9),(5,6),(4,6),(0,6),(1,6),(3,6),(2,6),(6,7),(6,8),(6,10)],
   [(7,9),(5,7),(0,7),(1,7),(4,7),(3,7),(2,7),(6,7),(7,8),(7,10)],
   [(8,9),(0,8),(1,8),(5,8),(4,8),(2,8),(3,8),(6,8),(7,8),(8,10)],
   [(11,0),(8,9),(7,9),(6,9),(5,9),(4,9),(3,9),(2,9),(1,9),(0,9)],
   [(0,10),(1,10),(2,10),(3,10),(4,10),(5,10),(6,10),(7,10),(8,10),(11,1)]]
def oppositePath : List Vertex :=
  [(11,0),(8,9),(0,8),(0,10),(1,10),(1,8),(5,8),(1,5),(1,7),(0,7),(0,5),(5,7),(7,9),(6,9),(5,6),(5,9),(4,9),(4,6),(0,6),(0,4),(1,4),(1,6),(3,6),(0,3),(0,1),(1,3),(3,9),(2,9),(1,2),(1,9),(0,9),(0,2),(2,6),(6,7),(2,7),(2,3),(3,7),(4,7),(4,8),(2,8),(2,5),(4,5),(2,4),(2,10),(3,10),(3,4),(4,10),(5,10),(3,5),(3,8),(6,8),(6,10),(7,10),(7,8),(8,10),(11,1)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem opposite_verified : valid oppositeB false oppositeRows oppositePath 0 none = true := by
  decide +kernel

/-- Exact homogeneous coordinates for the intersection of two lines ax+by=c,
normalized so that the denominator is positive. -/
abbrev Line := ℤ × ℤ × ℤ
abbrev HomPoint := ℤ × ℤ × ℤ

def seedPoint (ls : List Line) (v : Vertex) : HomPoint :=
  let (a,b,c) := ls[v.1]!
  let (d,e,f) := ls[v.2]!
  let x := c*e-b*f
  let y := a*f-c*d
  let z := a*e-b*d
  if z < 0 then (-x,-y,-z) else (x,y,z)

def seedValid (ls : List Line) (omitted : List Vertex) (rows : List (List Vertex))
    (path : List Vertex) (pivot : ℕ) (marked : Edge) (same : Bool) : Bool :=
  let n := ls.length
  let ids := List.range n
  let allPts := ids.flatMap fun j => (List.range j).map fun i => (i,j)
  let point := seedPoint ls
  let earlier := fun v w => (point v).1*(point w).2.2 < (point w).1*(point v).2.2
  let keep := fun (row : List Vertex) => row.filter (fun v => !omitted.contains v)
  let chosen := fun i => pairs (keep rows[i]!)
  let edges := ids.flatMap fun i => (chosen i).map un
  let active := fun i v => (keep (rows[i]!.take (rows[i]!.idxOf v))).length%2 == 1
  let neighbor := fun v w =>
    let t := path.idxOf v
    let prev := path[(t+path.length-1)%path.length]!
    if prev == w then path[(t+1)%path.length]! else prev
  let (pa,pb,pc) := ls[pivot]!
  let height : Vertex → ℤ := fun v =>
    let (x,y,z) := point v
    pa*x+pb*y-pc*z
  n == rows.length && pivot < n && (ls.all fun l => l.2.1 != 0) &&
    (allPts.all fun v => 0 < (point v).2.2) &&
    (ids.all fun i =>
      let (a,b,c) := ls[i]!
      let r := rows[i]!
      decide (r.Perm (allPts.filter fun v => v.1 == i || v.2 == i)) &&
        decide (r.Pairwise fun u v => earlier u v) &&
        (r.all fun v => let (x,y,z) := point v; a*x+b*y == c*z) &&
        (keep r).length%2 == 0) &&
    (omitted.all fun v => v.1 != pivot && v.2 != pivot && !(active v.1 v && active v.2 v)) &&
    path.length == allPts.length - omitted.length &&
    decide (path.Perm (keep allPts)) &&
    decide ((((path.zip (path.tail ++ path.take 1)).map un)).Perm edges) &&
    ((chosen pivot).map un).contains (un marked) &&
    ((chosen pivot).all fun (v,w) =>
      let product := height (neighbor v w) * height (neighbor w v)
      if un (v,w) = un marked && same then decide (0 < product) else decide (product < 0))

def lines3 : List Line := [(0,-1,0),(1,-1,-1),(2,-1,-4)]
def rows3 : List (List Vertex) :=
  [[(0,2),(0,1)],
   [(1,2),(0,1)],
   [(1,2),(0,2)]]
def path3 : List Vertex :=
  [(0,2),(0,1),(1,2)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem seed3_verified :
    seedValid lines3 [] rows3 path3 0 ((0,2),(0,1)) true = true := by
  decide +kernel

def lines5 : List Line := [(0,-1,0),(1,-1,-1),(2,-1,4),(3,-1,2),(4,-1,4)]
def rows5 : List (List Vertex) :=
  [[(0,1),(0,3),(0,4),(0,2)],
   [(0,1),(1,3),(1,4),(1,2)],
   [(2,3),(2,4),(0,2),(1,2)],
   [(2,3),(0,3),(1,3),(3,4)],
   [(2,4),(0,4),(1,4),(3,4)]]
def path5 : List Vertex :=
  [(0,1),(0,3),(2,3),(2,4),(0,4),(0,2),(1,2),(1,4),(3,4),(1,3)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem seed5_verified :
    seedValid lines5 [] rows5 path5 0 ((0,1),(0,3)) false = true := by
  decide +kernel

def lines7 : List Line := [(-6,17,-74),(0,-19,-95),(-19,14,-98),(4,-7,8),(-19,13,-44),(8,11,41),(-6,2,-41)]
def rows7 : List (List Vertex) :=
  [[(0,3),(0,4),(0,2),(0,6),(0,5),(0,1)],
   [(1,5),(1,4),(1,6),(1,2),(1,3),(0,1)],
   [(2,4),(0,2),(2,5),(2,3),(2,6),(1,2)],
   [(0,3),(3,4),(3,5),(2,3),(3,6),(1,3)],
   [(2,4),(0,4),(3,4),(4,5),(1,4),(4,6)],
   [(1,5),(4,5),(3,5),(2,5),(5,6),(0,5)],
   [(0,6),(5,6),(3,6),(2,6),(1,6),(4,6)]]
def path7 : List Vertex :=
  [(0,3),(0,4),(2,4),(0,2),(0,6),(5,6),(0,5),(0,1),(1,3),(3,6),(2,6),(1,2),(1,6),(4,6),(1,4),(1,5),(4,5),(3,4)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem seed7_verified :
    seedValid lines7 [(2,3),(2,5),(3,5)] rows7 path7 0 ((0,5),(0,1)) true = true := by
  decide +kernel

def lines9 : List Line := [(-22,6,-118),(-14,-23,103),(18,-2,91),(11,-6,-43),(-24,1,-136),(27,23,49),(-3,8,-149),(14,-2,-14),(16,21,-33)]
def rows9 : List (List Vertex) :=
  [[(0,7),(0,6),(0,1),(0,8),(0,5),(0,2),(0,4),(0,3)],
   [(1,3),(1,7),(0,1),(1,2),(1,4),(1,5),(1,6),(1,8)],
   [(2,6),(1,2),(2,8),(2,5),(0,2),(2,4),(2,3),(2,7)],
   [(3,6),(1,3),(3,8),(3,5),(3,7),(3,4),(2,3),(0,3)],
   [(4,6),(1,4),(4,8),(4,5),(0,4),(2,4),(3,4),(4,7)],
   [(3,5),(5,7),(0,5),(2,5),(4,5),(5,8),(1,5),(5,6)],
   [(3,6),(6,7),(0,6),(2,6),(4,6),(5,6),(1,6),(6,8)],
   [(0,7),(6,7),(1,7),(7,8),(5,7),(3,7),(4,7),(2,7)],
   [(3,8),(7,8),(0,8),(2,8),(4,8),(5,8),(6,8),(1,8)]]
def path9 : List Vertex :=
  [(0,7),(0,6),(2,6),(1,2),(1,4),(4,6),(5,6),(1,5),(1,6),(6,8),(5,8),(4,5),(4,8),(2,8),(2,5),(0,5),(0,2),(2,4),(0,4),(0,3),(2,3),(2,7),(4,7),(3,4),(3,7),(5,7),(3,5),(3,8),(7,8),(1,7),(1,3),(3,6),(6,7)]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem seed9_verified :
    seedValid lines9 [(0,1),(0,8),(1,8)] rows9 path9 2 ((2,6),(1,2)) false = true := by
  decide +kernel

end OddLineReplacement
