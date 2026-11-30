import GeneralPosition
import RowOrders

/-! One fixed vertical line and an arbitrary finite family of graphs.
Strict orders of the crossings on each line prevent every triple
intersection, which gives the geometric configuration used by the rank test. -/

namespace EvenOrderGeometry.Normalized
open OMA.S_even_order_simple_polygon_line_maximum
open GeneralPosition

variable {I : Type}

def line (m b : I → ℝ) : Option I → PlaneLine
  | none => .vertical 0
  | some i => .graph (m i) (b i)

noncomputable def abscissa (m b : I → ℝ) (i j : I) := (b j-b i)/(m i-m j)

noncomputable def meet (m b : I → ℝ) : Option I → Option I → ℝ × ℝ
  | none, none => (0,0)
  | some i, none | none, some i => (0,b i)
  | some i, some j =>
    let x := abscissa m b i j
    (x,m i*x+b i)

noncomputable def crossing (m b : I → ℝ) (i j : Option I) := coord (line m b i) (meet m b i j)

theorem distinct (m b : I → ℝ) (inj : Function.Injective m) :
    Function.Injective (line m b) := by
  rintro (_|i) (_|j) h <;> simp only [line,PlaneLine.graph.injEq] at h ⊢
  · contradiction
  · contradiction
  · exact congrArg some (inj h.1)

theorem meet_swap (m b : I → ℝ) (inj : Function.Injective m) (i j : Option I) :
    meet m b i j = meet m b j i := by
  rcases i with _|i <;> rcases j with _|j <;> try rfl
  by_cases eq : i=j
  · subst j; rfl
  · have ne := sub_ne_zero.mpr (inj.ne eq)
    have x : abscissa m b i j = abscissa m b j i := by
      unfold abscissa; rw [← neg_sub (b i) (b j),←neg_sub (m j) (m i),neg_div_neg_eq]
    apply Prod.ext x
    change m i*abscissa m b i j+b i = m j*abscissa m b j i+b j
    rw [←x]
    unfold abscissa
    field_simp [ne]
    ring

theorem meet_on (m b : I → ℝ) (i j : Option I) : (line m b i).on (meet m b i j) := by
  cases i <;> cases j <;> simp [line,meet,PlaneLine.on]

def NoTriple (m b : I → ℝ) := ∀ i j k : Option I, i ≠ j → i ≠ k → j ≠ k →
  crossing m b i j ≠ crossing m b i k

theorem exactLines (m b : I → ℝ) (inj : Function.Injective m) (gp : NoTriple m b)
    {i j : Option I} (d : i ≠ j) (k : Option I) :
    (line m b k).on (meet m b i j) ↔ k=i ∨ k=j := by
  constructor
  · intro h
    by_contra! outside
    have u := meet_on m b i k
    have w := meet_on m b k i
    rw [meet_swap m b inj k i] at w
    have eq := intersection_unique ((distinct m b inj).ne outside.1.symm)
      (meet_on m b i j) h u w
    exact gp i j k d outside.1.symm outside.2.symm (congrArg (coord (line m b i)) eq)
  · rintro (rfl|rfl)
    · exact meet_on m b _ _
    · rw [meet_swap m b inj]; exact meet_on m b _ _

noncomputable def configuration {n : ℕ} (labels : Fin n ≃ Option I) (m b : I → ℝ)
    (inj : Function.Injective m) (gp : NoTriple m b) : GeneralPosition n where
  lines := fun i => line m b (labels i)
  distinctLines := (distinct m b inj).comp labels.injective
  meet := fun i j => meet m b (labels i) (labels j)
  swap := fun i j => meet_swap m b inj _ _
  exactLines := by
    intro i j ne k
    rw [exactLines m b inj gp (labels.injective.ne ne)]
    simp

open LineReplacement.RowOrders in
theorem crossing_replacement {O N : Type} (m b : O → ℝ) (a d : N → ℝ)
    (e : ℝ) (i j : Label O N) :
    crossing (fun k => (graphAt m b a d e k).1)
             (fun k => (graphAt m b a d e k).2) i j = crossingCoord m b a d e i j := by
  cases i <;> cases j <;> rfl

/-- Recenter on an arbitrary selected graph without moving the vertical
support. On each graph all abscissas stay fixed, and on the vertical line
every ordinate is translated by the same amount. -/
theorem shear_graph_crossing (m b : I → ℝ) (s t : ℝ) (i j : I) :
    abscissa (fun k => m k-s) (fun k => b k-t) i j = abscissa m b i j := by
  unfold abscissa
  congr 1 <;> ring

theorem shear_order (m b : I → ℝ) (s t : ℝ) (i j k : Option I)
    (ij : i ≠ j) (ik : i ≠ k) :
    crossing (fun v => m v-s) (fun v => b v-t) i j <
      crossing (fun v => m v-s) (fun v => b v-t) i k ↔
    crossing m b i j < crossing m b i k := by
  cases i <;> cases j <;> cases k <;>
    simp_all [crossing,line,meet,coord,shear_graph_crossing]

end EvenOrderGeometry.Normalized
