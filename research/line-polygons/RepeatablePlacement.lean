import AffineReplacement

/-! Place the concrete three- or five-line replacement, then translate the
chosen new graph back to y=0 while leaving the vertical axis fixed. The
labels carry all old transversals and all inserted lines other than the new
distinguished one, so another placement is defined on the enlarged family. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

noncomputable def baseLines : Option (Fin 2) → Coeff
  | none => (0,0)
  | some j => (![ ((1:ℝ)/3,-2),(-1,2)] : Fin 2 → Coeff) j

noncomputable def threeLines : Fin 3 → Coeff := ![((1:ℝ)/3,(-22:ℝ)/3),(1/2,19),(1,-22)]
noncomputable def fiveLines : Fin 5 → Coeff := ![((1:ℝ)/5,2),(1/4,10),(1/3,-1),(1/2,23),(1,47)]

theorem base_general_position : Valid baseLines := by
  constructor
  · rintro (_|i) (_|j) ne <;> try contradiction
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals norm_num [baseLines] at *
  · rintro (_|i) (_|j) ne <;> try contradiction
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals norm_num [baseLines] at *
  · rintro (_|i) (_|j) (_|k) x y z <;> try contradiction
    all_goals try fin_cases i
    all_goals try fin_cases j
    all_goals try fin_cases k
    all_goals norm_num [baseLines,determinant] at *

theorem three_general_position : Valid threeLines := by
  constructor
  · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [threeLines] at *
  · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [threeLines] at *
  · intro i j k x y z; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [threeLines,determinant] at *

set_option maxHeartbeats 1000000 in
theorem five_general_position : Valid fiveLines := by
  constructor
  · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [fiveLines] at *
  · intro i j h; fin_cases i <;> fin_cases j <;> norm_num [fiveLines] at *
  · intro i j k x y z; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [fiveLines,determinant] at *

theorem three_increasing : StrictMono fun i => (threeLines i).1 := by
  intro i j lt; fin_cases i <;> fin_cases j <;> norm_num [threeLines] at *

theorem five_increasing : StrictMono fun i => (fiveLines i).1 := by
  intro i j lt; fin_cases i <;> fin_cases j <;> norm_num [fiveLines] at *

noncomputable def pivotLabels {O I : Type} (pivot : I) : Option (Sum O {i : I // i ≠ pivot}) ≃ Sum O I where
  toFun
    | none => .inr pivot
    | some (.inl o) => .inl o
    | some (.inr i) => .inr i.val
  invFun
    | .inl o => some (.inl o)
    | .inr i => by classical exact if h : i = pivot then none else some (.inr ⟨i,h⟩)
  left_inv := by
    rintro (_|(o|i))
    · simp
    · rfl
    · simp [i.property]
  right_inv := by
    rintro (o|i)
    · rfl
    · classical
      by_cases eq : i=pivot <;> simp [eq]

theorem Valid.relabel {X Y : Type} {c : Y → Coeff} (v : Valid c)
    (f : X → Y) (inj : Function.Injective f) : Valid (fun x => c (f x)) where
  slope _ _ h := v.slope _ _ (inj.ne h)
  offset _ _ h := v.offset _ _ (inj.ne h)
  triple _ _ _ a b h := v.triple _ _ _ (inj.ne a) (inj.ne b) (inj.ne h)

noncomputable def recentered {O I : Type} (old : Option O → Coeff) (template : I → Coeff)
    (pivot : I) (e : ℝ) : Option (Sum O {i : I // i ≠ pivot}) → Coeff :=
  let c := replace (fun o => old (some o)) template e
  fun i => ((c (pivotLabels pivot i)).1-(c (.inr pivot)).1,
            (c (pivotLabels pivot i)).2-(c (.inr pivot)).2)

@[simp] theorem recentered_pivot {O I : Type} (old : Option O → Coeff) (template : I → Coeff)
    (p : I) (e : ℝ) : recentered old template p e none = (0,0) := by
  simp [recentered,pivotLabels]

theorem recentered_valid {O I : Type} [Finite O] [Finite I] (old : Option O → Coeff)
    (template : I → Coeff) (p : I) (v : Valid old) (horizontal : old none = (0,0))
    (localOK : Valid template) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Valid (recentered old template p e) := by
  filter_upwards [eventually_valid old template v horizontal localOK] with e he
  let c := replace (fun o => old (some o)) template e
  exact (he.shear (c (.inr p)).1 (c (.inr p)).2).relabel
    (pivotLabels p) (pivotLabels p).injective

/-- Any simultaneous local conditions already shown to hold eventually
can be imposed on the same rational scale. -/
theorem choose_replacement {O I : Type} [Finite O] [Finite I] (old : Option O → Coeff)
    (template : I → Coeff) (p : I) (v : Valid old) (horizontal : old none = (0,0))
    (localOK : Valid template) (good : ℝ → Prop) (event : ∀ᶠ e in 𝓝[>] (0:ℝ), good e)
    {limit : ℝ} (pos : 0 < limit) :
    ∃ e : ℚ, 0 < (e : ℝ) ∧ (e : ℝ) < limit ∧ good e ∧ Valid (recentered old template p e) := by
  obtain ⟨δ,hδ,bound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (event.and (recentered_valid old template p v horizontal localOK))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hδ pos)
  exact ⟨q,hq,hq'.trans_le (min_le_right ..),bound ⟨hq,hq'.trans_le (min_le_left ..)⟩⟩

end EvenOrderGeometry.Normalized
