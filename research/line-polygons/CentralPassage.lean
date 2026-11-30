import CentralModels

/-! The local path and the omission test hold in the full enlarged
arrangement, at one scale for every crossing. The same offset calculation
determines coverage at the newly marked horizontal-vertical crossing. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

def centralDart {O I : Type} (p : LineMatching O) (t : LineMatching (Option I)) (x : t.Dart) :
    (p.sum t).Dart :=
  ⟨(.inr x.val.1,.inr x.val.2),fun h => x.property.1 (Sum.inr.inj h),
    fun h => x.property.2 (Sum.inr.inj h)⟩

theorem central_path {O I : Type} [Fintype O] [Fintype I] [DecidableEq I] {k : ℕ}
    (p : LineMatching O) (t : LineMatching (Option I)) (m b : O → ℝ) (lines : I → ℚ × ℚ)
    (walk : Fin k → Option I × Option I) (checked : modelCheck t.mate lines walk)
    (hm : ∀ o, m o ≠ 0) (hb : ∀ o, b o ≠ 0)
    (vertical : beforeCount b 0%2=1) (gap : beforeCount (fun o => -b o/m o) 0%2=0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x y : t.Dart, Relation.ReflTransGen
      ((p.sum t).move (newCoord m b (fun i => (lines i).1) (fun i => (lines i).2) e))
      (centralDart p t x) (centralDart p t y) := by
  classical
  let a : I → ℝ := fun i => (lines i).1
  let d : I → ℝ := fun i => (lines i).2
  have ranks := Filter.eventually_all.mpr fun i : Option I => Filter.eventually_all.mpr
    fun j : Option I => central_rank p t m b a d hm hb i j
  have offset (i : Option I) : oldLeftCut m b i%2=entryOffset i := by
    cases i with
    | none => exact vertical
    | some i => exact gap
  filter_upwards [ranks] with e allRanks
  intro x y
  apply Relation.ReflTransGen.lift' (centralDart p t) _ _ _ (model_connected t lines walk checked x y)
  rintro u v (flipped|⟨row,diff,pair⟩)
  · apply Relation.ReflTransGen.single
    exact Or.inl (Subtype.ext (by
      change (Sum.inr v.val.1,Sum.inr v.val.2)=(Sum.inr u.val.2,Sum.inr u.val.1)
      rw [flipped]; rfl))
  · apply Relation.ReflTransGen.single
    refine Or.inr ⟨congrArg Sum.inr row,fun same => diff (Sum.inr.inj same),?_⟩
    change (p.sum t).rowRank (newCoord m b a d e) (.inr u.val.1) (.inr u.val.2)/2 =
      (p.sum t).rowRank (newCoord m b a d e) (.inr v.val.1) (.inr v.val.2)/2
    rw [allRanks,allRanks]
    change (oldLeftCut m b u.val.1 + t.rowRank (crossing (fun i => (lines i).1) (fun i => (lines i).2)) u.val.1 u.val.2)/2 =
      (oldLeftCut m b v.val.1 + t.rowRank (crossing (fun i => (lines i).1) (fun i => (lines i).2)) v.val.1 v.val.2)/2
    rw [model_rank,model_rank,←row]
    unfold openRank at pair
    rw [←row] at pair
    have h := offset u.val.1
    cases eq : u.val.1 with
    | none => simp only [eq,entryOffset] at h pair ⊢; omega
    | some i => simp only [eq,entryOffset,zero_add] at h pair ⊢; omega

theorem five_pivot_offset :
    openRank fiveMatching.mate fiveRational none (some 4) % 2 = 1 ∧
    openRank fiveMatching.mate fiveRational (some 4) none % 2 = 0 := by decide +kernel

theorem preserves_pivot_gap {O : Type} [Fintype O] (p : LineMatching O) (m b : O → ℝ)
    (hm : ∀ o, m o ≠ 0) (hb : ∀ o, b o ≠ 0)
    (vertical : beforeCount b 0%2=1) (gap : beforeCount (fun o => -b o/m o) 0%2=0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      let nc := newCoord m b (fun i => ((fiveRational i).1 : ℝ)) (fun i => ((fiveRational i).2 : ℝ)) e
      (p.sum fiveMatching).rowRank nc (.inr none) (.inr (some 4))%2=1 ∧
      (p.sum fiveMatching).rowRank nc (.inr (some 4)) (.inr none)%2=0 := by
  let a : Fin 5 → ℝ := fun i => (fiveRational i).1
  let d : Fin 5 → ℝ := fun i => (fiveRational i).2
  filter_upwards [central_rank p fiveMatching m b a d hm hb none (some 4),
    central_rank p fiveMatching m b a d hm hb (some 4) none] with e left right
  dsimp only
  change (p.sum fiveMatching).rowRank (newCoord m b a d e) _ _ %2=1 ∧
    (p.sum fiveMatching).rowRank (newCoord m b a d e) _ _ %2=0
  rw [left,right]
  change (beforeCount b 0 + fiveMatching.rowRank (crossing (fun i => (fiveRational i).1)
    (fun i => (fiveRational i).2)) none (some 4))%2=1 ∧
    (beforeCount (fun o => -b o/m o) 0 + fiveMatching.rowRank (crossing (fun i => (fiveRational i).1)
    (fun i => (fiveRational i).2)) (some 4) none)%2=0
  rw [model_rank,model_rank]
  obtain ⟨l,r⟩ := five_pivot_offset
  simp only [openRank,entryOffset,zero_add] at l r
  omega

end EvenOrderGeometry.Normalized
