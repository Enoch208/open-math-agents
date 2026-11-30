import Mathlib

/-! The maximum number of sides of a simple polygon supported by at most an even
number of real affine lines. Distinct vertices and genuine turns make each
side nonzero. The supporting family may repeat, so its size is an upper bound.
The body of main is reserved for the separate competition proof. -/

namespace OMA.S_even_order_simple_polygon_line_maximum

/-- Canonical equations for all real affine lines, including vertical ones. -/
inductive PlaneLine where
  | vertical (c : ℝ)
  | graph (m b : ℝ)

def PlaneLine.on : PlaneLine → ℝ × ℝ → Prop
  | .vertical c, p => p.1 = c
  | .graph m b, p => p.2 = m*p.1+b

def nextIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val+1)%k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The side immediately before and after side i are exempt from disjointness. -/
def neighbor (k i j : ℕ) : Bool :=
  i == j || j == (i+1)%k || i == (j+1)%k

def mix (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)

/-- A drawing in the real plane with k distinct corners and sides supported on at
most n lines. Requiring pairwise disjoint closed nonadjacent sides forbids holes,
crossings and self-tangencies. -/
structure PlaneDrawing (n k : ℕ) where
  vertex : Fin k → ℝ × ℝ
  family : Fin n → PlaneLine
  label : Fin k → Fin n
  length_ge : 3 ≤ k
  verticesDistinct : Function.Injective vertex
  turns : ∀ i, family (label i) ≠ family (label (nextIndex i))
  starts : ∀ i, (family (label i)).on (vertex i)
  finishes : ∀ i, (family (label i)).on (vertex (nextIndex i))
  simple : ∀ i j, neighbor k i.val j.val = false →
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      mix (vertex i) (vertex (nextIndex i)) s ≠ mix (vertex j) (vertex (nextIndex j)) t

def possible (n : ℕ) : Set ℕ := {k | Nonempty (PlaneDrawing n k)}

theorem main : ∀ n : ℕ, 4 ≤ n → Even n →
    IsGreatest (possible n) (n * (n - 2) / 2) := by
  sorry

end OMA.S_even_order_simple_polygon_line_maximum
