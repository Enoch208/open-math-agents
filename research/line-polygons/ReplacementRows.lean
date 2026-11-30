import MatchingSums
import PivotContinuations

/-! Rows of the actual line substitution in coordinates with the fixed line
vertical and the distinguished line horizontal. The labels are grouped as
old transversals plus the local arrangement so a perfect matching is a sum. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

def axes : LineMatching Bool where
  mate := Bool.not
  inv := by intro x; cases x <;> rfl
  free := by decide

def oldLabel {O : Type} : Sum O Bool ≃ Option (Option O) where
  toFun
    | .inl o => some (some o)
    | .inr false => none
    | .inr true => some none
  invFun
    | none => .inr false
    | some none => .inr true
    | some (some o) => .inl o
  left_inv := by rintro (o|(_|_)) <;> rfl
  right_inv := by rintro (_|(_|o)) <;> rfl

def newLabel {O I : Type} : Sum O (Option I) ≃ Option (Sum O I) where
  toFun
    | .inl o => some (.inl o)
    | .inr none => none
    | .inr (some i) => some (.inr i)
  invFun
    | none => .inr none
    | some (.inl o) => .inl o
    | some (.inr i) => .inr (some i)
  left_inv := by rintro (o|(_|i)) <;> rfl
  right_inv := by rintro (_|(o|i)) <;> rfl

variable {O I : Type}

noncomputable def oldCoord (m b : O → ℝ) : Sum O Bool → Sum O Bool → ℝ
  | .inl o,.inl p => abscissa m b o p
  | .inl _,.inr false => 0
  | .inl o,.inr true => -b o/m o
  | .inr false,.inl o => b o
  | .inr true,.inl o => -b o/m o
  | .inr _,.inr _ => 0

noncomputable def transverseAt (m b : O → ℝ) (a d : I → ℝ) (o : O) (i : I) (e : ℝ) : ℝ :=
  (e^2*d i-b o)/(m o-e*a i)

def axisScale : Option I → ℝ → ℝ
  | none, e => e^2
  | some _, e => e

noncomputable def newCoord (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) :
    Sum O (Option I) → Sum O (Option I) → ℝ
  | .inl o,.inl p => abscissa m b o p
  | .inl _,.inr none => 0
  | .inl o,.inr (some i) => transverseAt m b a d o i e
  | .inr none,.inl o => b o
  | .inr (some i),.inl o => transverseAt m b a d o i e
  | .inr i,.inr j => axisScale i e * crossing a d i j

theorem insideCoord (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) (i j : Option I) :
    newCoord m b a d e (.inr i) (.inr j) = axisScale i e * crossing a d i j := by
  cases i <;> rfl

noncomputable def oldSlopes (m : O → ℝ) : Option O → ℝ
  | none => 0
  | some i => m i

theorem oldCoord_eq (m b : O → ℝ) (i j : Sum O Bool) :
    oldCoord m b i j = crossing (oldSlopes m) (oldSlopes b) (oldLabel i) (oldLabel j) := by
  rcases i with i|(_|_) <;> rcases j with j|(_|_) <;>
    simp [oldLabel,oldCoord,crossing,meet,abscissa,line,coord,oldSlopes,div_neg,neg_div]

theorem newCoord_eq (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) (he : e ≠ 0) (i j : Sum O (Option I)) :
    newCoord m b a d e i j = crossing
      (fun k => (replace (fun o => (m o,b o)) (fun h => (a h,d h)) e k).1)
      (fun k => (replace (fun o => (m o,b o)) (fun h => (a h,d h)) e k).2)
      (newLabel i) (newLabel j) := by
  rcases i with o|(_|i) <;> rcases j with p|(_|j) <;>
    simp [newLabel,newCoord,crossing,meet,abscissa,line,coord,replace,scaled,axisScale,transverseAt]
  · rw [←neg_sub (b p) (e^2*d i),←neg_sub (m p) (e*a i),neg_div,div_neg]
  · rw [←mul_sub,←mul_sub]
    by_cases same : a i=a j
    · simp [same]
    · field_simp [he,sub_ne_zero.mpr same]

theorem beforeCount_bool (c : Bool → ℝ) (s : ℝ) :
    beforeCount c s = (if c false<s then 1 else 0) + (if c true<s then 1 else 0) := by
  simp only [beforeCount,Finset.card_filter,Fintype.sum_bool]
  exact add_comm _ _

theorem beforeCount_option [Fintype I] (c : Option I → ℝ) (s : ℝ) :
    beforeCount c s = (if c none<s then 1 else 0) + beforeCount (fun i => c (some i)) s := by
  simp only [beforeCount,Finset.card_filter,Fintype.sum_option]

theorem bool_no_partners (j : Bool) [Fintype (axes.Others j)] (f : axes.Others j → ℝ) (s : ℝ) :
    beforeCount f s = 0 := by
  have empty : IsEmpty (axes.Others j) := ⟨by
    rintro ⟨b,ne,diff⟩; cases j <;> cases b <;> simp [axes] at *⟩
  simp [beforeCount]

theorem old_pivot_ranks [Fintype O] (p : LineMatching O) (m b : O → ℝ) :
    (p.sum axes).rowRank (oldCoord m b) (.inr false) (.inr true) = beforeCount b 0 ∧
    (p.sum axes).rowRank (oldCoord m b) (.inr true) (.inr false) =
      beforeCount (fun o => -b o/m o) 0 := by
  classical
  constructor <;> rw [p.right_rank, bool_no_partners,add_zero] <;> rfl

open Classical in
theorem remote_rank_parity [Fintype O] [Fintype I]
    (p : LineMatching O) (t : LineMatching (Option I)) (m b : O → ℝ) (a d : I → ℝ)
    (odd : Odd (Fintype.card I)) (hm : ∀ o, m o ≠ 0)
    (o q : O) (far : -b o/m o ≠ abscissa m b o q) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      (p.sum t).rowRank (newCoord m b a d e) (.inl o) (.inl q)%2 =
        (p.sum axes).rowRank (oldCoord m b) (.inl o) (.inl q)%2 := by
  classical
  let cut := abscissa m b o q
  have h := eventually_rank (fun i => transverseAt m b a d o i) (fun _ => -b o/m o)
    (fun _ => cut) cut (fun i => eventually_comparison
      ((LineReplacement.crossing_limit (a i) (d i) (m o) (b o) (hm o)).mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))) tendsto_const_nhds far)
  filter_upwards [h] with e he
  rw [p.left_rank,p.left_rank,beforeCount_option,beforeCount_bool]
  simp only [newCoord,oldCoord] at *
  rw [he,rank_constant]
  obtain ⟨k,hk⟩ := odd
  dsimp only [cut]; dsimp only [cut] at he
  by_cases z : 0 < abscissa m b o q <;> by_cases h : -b o/m o < abscissa m b o q <;> simp only [h,z,if_true,if_false,hk] <;> omega

noncomputable def oldLeftCut [Fintype O] (m b : O → ℝ) : Option I → ℕ
  | none => beforeCount b 0
  | some _ => beforeCount (fun o => -b o/m o) 0

open Classical in
theorem central_rank [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (m b : O → ℝ) (a d : I → ℝ) (hm : ∀ o, m o ≠ 0) (hb : ∀ o, b o ≠ 0)
    (i j : Option I) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (p.sum t).rowRank (newCoord m b a d e) (.inr i) (.inr j) =
      oldLeftCut m b i + t.rowRank (crossing a d) i j := by
  classical
  let _ : DecidableEq (Option I) := Classical.decEq _
  let old := fun o => match i with
    | none => b o
    | some _ => -b o/m o
  let far := fun o e => newCoord m b a d e (.inr i) (.inl o)
  have away (o : O) : old o ≠ 0 := by
    cases i with
    | none => exact hb _
    | some q => exact div_ne_zero (neg_ne_zero.mpr (hb _)) (hm _)
  have limits (o : O) : Tendsto (far o) (𝓝[>] (0:ℝ)) (𝓝 (old o)) := by
    cases i with
    | none => exact tendsto_const_nhds
    | some q => exact (LineReplacement.crossing_limit _ _ _ _ (hm o)).mono_left nhdsWithin_le_nhds
  have pos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < axisScale i e := by
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he
    cases i with
    | none => exact pow_pos he 2
    | some q => exact he
  have lim : Tendsto (axisScale i) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    cases i with
    | none =>
      have h : ContinuousAt (fun e : ℝ => e^2) 0 := by fun_prop
      change Tendsto (fun e : ℝ => e^2) _ _
      simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    | some q => exact tendsto_id.mono_left nhdsWithin_le_nhds
  have main := cluster_rank far old (fun v : t.Others i => crossing a d i v.val) (crossing a d i j)
    (fun _ : ℝ => 0) (axisScale i) 0 limits away tendsto_const_nhds lim pos
  have base : beforeCount old 0 = oldLeftCut m b i := by cases i <;> rfl
  filter_upwards [main] with e result
  rw [p.right_rank]
  simp only [insideCoord]
  simp only [zero_add,rank_sum] at result
  change beforeCount (fun o => far o e) (axisScale i e*crossing a d i j) +
    beforeCount (fun v : t.Others i => axisScale i e*crossing a d i v.val) (axisScale i e*crossing a d i j) = _
  rw [result,base]; rfl

end EvenOrderGeometry.Normalized
