import Mathlib

/-! Exact finite certificates and stability lemmas for the line replacement.
The ordered crossing lists are checked against rational coordinates. The path
uses exactly the segments obtained by consecutive pairing on each line. -/

namespace LineReplacement

abbrev Vertex := Nat × Nat

def vertex (i j : Nat) : Vertex := (min i j, max i j)

def num (b : List ℤ) (i j : Nat) : ℤ :=
  if i < j then b[i]! - b[j]! else b[j]! - b[i]!

def den (i j : Nat) : ℤ := (Nat.dist i j : ℤ)

def earlier (b : List ℤ) (i j k : Nat) : Prop :=
  num b i j * den i k < num b i k * den i j

instance (b : List ℤ) (i j k : Nat) : Decidable (earlier b i j k) :=
  inferInstanceAs (Decidable (_ < (_ : ℤ)))

def ordered (b : List ℤ) (rows : List (List Nat)) : Bool :=
  (List.range b.length).all fun i =>
    let r := rows[i]!
    decide (r.Perm ((List.range b.length).erase i)) &&
      decide (r.Pairwise fun j k => earlier b i j k)

def pairs {α : Type} : List α → List (α × α)
  | a :: b :: tail => (a,b) :: pairs tail
  | _ => []

def undirected (a b : Vertex) : Vertex × Vertex :=
  if a ≤ b then (a,b) else (b,a)

def intervals (n i j : Nat) (row : List Nat) (opened : Bool) : List (Vertex × Vertex) :=
  let r := (row.erase j).map (vertex i)
  let r' := if opened && i == 0 then (n,0) :: r ++ [(n,1)] else r
  (pairs r').map fun (u,v) => undirected u v

def pathEdges (p : List Vertex) : List (Vertex × Vertex) :=
  (p.zip p.tail).map fun (u,v) => undirected u v

def occupied (rows : List (List Nat)) (m : List Nat) (opened : Bool) (i : Nat) : Bool :=
  ((rows[i]!.idxOf m[i]!) % 2 == 1) != (opened && i == 0)

def valid (b : List ℤ) (rows : List (List Nat)) (m : List Nat)
    (p : List Vertex) (opened : Bool) : Bool :=
  let n := b.length
  let labels := List.range n
  let points := labels.flatMap fun i =>
    ((List.range i).filter fun j => m[i]! != j).map (vertex i)
  let walk := if opened then (n,0) :: p ++ [(n,1)] else p ++ p.take 1
  let edges := labels.flatMap fun i => intervals n i m[i]! rows[i]! opened
  (rows.length == n && m.length == n && ordered b rows) &&
    (labels.all fun i => let j := m[i]!
                         j < n && j != i && m[j]! == i &&
                           !(occupied rows m opened i && occupied rows m opened j)) &&
    decide (p.Perm points) && decide ((pathEdges walk).Perm edges)

def baseB : List ℤ := [0,1,4,9]
def baseRows : List (List Nat) := [[3,2,1],[3,2,0],[3,1,0],[2,1,0]]
def baseM : List Nat := [2,3,0,1]
def basePath : List Vertex := [(0,3),(0,1),(1,2),(2,3)]

def threeB : List ℤ := [24,46,-14,46]
def threeRows : List (List Nat) := [[1,3,2],[0,3,2],[3,0,1],[2,0,1]]
def threeM : List Nat := [1,0,3,2]
def threePath : List Vertex := [(0,3),(1,3),(1,2),(0,2)]

def fiveB : List ℤ := [31,-16,-15,34,-9,21]
def fiveRows : List (List Nat) :=
  [[3,5,4,2,1],[3,5,4,2,0],[3,5,4,1,0],[2,1,0,5,4],[5,2,1,0,3],[4,2,1,0,3]]
def fiveM : List Nat := [1,0,4,5,2,3]
def fivePath : List Vertex :=
  [(0,3),(3,4),(0,4),(0,5),(1,5),(1,3),(2,3),(2,5),(4,5),(1,4),(1,2),(0,2)]

theorem base_valid : valid baseB baseRows baseM basePath false = true := by decide +kernel
theorem three_valid : valid threeB threeRows threeM threePath true = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem five_valid : valid fiveB fiveRows fiveM fivePath true = true := by decide +kernel

/-- The numerator of height above the chosen line, with denominator `den`. -/
def sideNum (b : List ℤ) (pivot : Nat) (v : Vertex) : ℤ :=
  ((v.1 : ℤ) - pivot) * num b v.1 v.2 + (b[v.1]! - b[pivot]!) * den v.1 v.2

def hasHeight (b : List ℤ) (pivot : Nat) (v : Vertex) (h : ℤ) : Prop :=
  sideNum b pivot v = h * den v.1 v.2

instance (b : List ℤ) (p : Nat) (v : Vertex) (h : ℤ) : Decidable (hasHeight b p v h) :=
  inferInstanceAs (Decidable ((_ : ℤ) = _))

theorem base_pivot :
    occupied baseRows baseM false 3 = true ∧ occupied baseRows baseM false 1 = false ∧
    hasHeight baseB 1 (0,3) (2) ∧ hasHeight baseB 1 (2,3) (-2) := by decide +kernel

theorem five_pivot :
    occupied fiveRows fiveM true 0 = true ∧ occupied fiveRows fiveM true 1 = false ∧
    hasHeight fiveB 1 (2,3) (-48) ∧ hasHeight fiveB 1 (0,5) (45) ∧
    hasHeight fiveB 1 (4,5) (-83) ∧ hasHeight fiveB 1 (0,2) (24) := by decide +kernel

open Filter Topology

/-- The horizontal coordinate where an inserted line meets a transverse old line
converges to its original value. -/
theorem crossing_limit (s t m b : ℝ) (hm : m ≠ 0) :
    Tendsto (fun e : ℝ => (e^2*t-b)/(m-e*s)) (𝓝 0) (𝓝 (-b/m)) := by
  have h : ContinuousAt (fun e : ℝ => (e^2*t-b)/(m-e*s)) 0 := by
    fun_prop (disch := simpa using hm)
  simpa using h.tendsto

/-- Every finite list of strict comparisons with different limiting
values holds simultaneously for all sufficiently small scales. -/
theorem simultaneous_order {ι : Type} [Finite ι] (f g : ι → ℝ → ℝ)
    (a b : ι → ℝ) (hf : ∀ i, Tendsto (f i) (𝓝 0) (𝓝 (a i)))
    (hg : ∀ i, Tendsto (g i) (𝓝 0) (𝓝 (b i))) (h : ∀ i, a i < b i) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, f i e < g i e := by
  rw [Filter.eventually_all]
  exact fun i => (hf i).eventually_lt (hg i) (h i)

end LineReplacement
