import PairedPorts
import AssemblePaths

/-! Attachment of the two ends of the central path on the actual vertical
line. Old vertical intervals on either side survive. A single old interval
spanning zero is replaced by the central path. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O I : Type}

theorem vertical_remote [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (m b : O → ℝ) (a d : I → ℝ) (o : O) (hb : b o≠0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (p.sum t).rowRank (newCoord m b a d e) (.inr none) (.inl o) =
      beforeCount b (b o) + if 0<b o then Nat.card (t.Others none) else 0 := by
  classical
  let _ : DecidableEq (Option I) := Classical.decEq _
  let f := fun j : t.Others none => crossing a d none j.val
  have collapse (j) : Tendsto (fun e : ℝ => e^2 * f j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun e : ℝ => e^2 * f j) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [rank_remote b _ 0 (b o) collapse hb.symm] with e h
  rw [p.right_rank,Nat.card_eq_fintype_card]
  rw [rank_sum] at h
  exact h

theorem vertical_intact [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (m b : O → ℝ) (a d : I → ℝ) (o q : O) (hb : ∀ i, b i≠0)
    (even : Even (Nat.card (t.Others none))) (same : 0 < b o ↔ 0 < b q)
    (paired : beforeCount b (b o)/2 = beforeCount b (b q)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      (p.sum t).rowRank (newCoord m b a d e) (.inr none) (.inl o)/2 =
      (p.sum t).rowRank (newCoord m b a d e) (.inr none) (.inl q)/2 := by
  filter_upwards [vertical_remote p t m b a d o (hb o),vertical_remote p t m b a d q (hb q)] with e l r
  rw [l,r]
  obtain ⟨k,hk⟩ := even
  by_cases h : 0 < b o
  · simp only [h,same.mp h,if_true,hk]; omega
  · simp only [h,mt same.mpr h,if_false,add_zero]; exact paired

def centralVertical (t : LineMatching (Option I)) (i : I) (keep : some i≠t.mate none) : t.Dart :=
  ⟨(none,some i),by simp [keep]⟩

theorem splice_vertical [Fintype O] [Fintype I] [DecidableEq I] {k : ℕ}
    (p : LineMatching O) (t : LineMatching (Option I)) (m b : O → ℝ) (lines : I → ℚ × ℚ)
    (walk : Fin k → Option I × Option I) (checked : modelCheck t.mate lines walk)
    (hm : ∀ o, m o ≠ 0) (hb : ∀ o, b o ≠ 0) (gap : beforeCount (fun o => -b o/m o) 0%2=0)
    (first last : I) (kf : some first ≠ t.mate none) (kl : some last ≠ t.mate none)
    (small : rationalRank t.mate (rationalCoord lines) none (some first)=0)
    (large : rationalRank t.mate (rationalCoord lines) none (some last)+1=Nat.card (t.Others none))
    (even : Even (Nat.card (t.Others none))) (o q : O) (lo : b o<0) (hi : 0<b q)
    (paired : beforeCount b (b o)/2 = beforeCount b (b q)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      let nc := newCoord m b (fun i => (lines i).1) (fun i => (lines i).2) e
      Relation.ReflTransGen ((p.sum t).move nc) (verticalDart p t o) (verticalDart p t q) ∧
      ∀ v : t.Dart, Relation.ReflTransGen ((p.sum t).move nc) (centralDart p t v) (verticalDart p t o) := by
  let a : I → ℝ := fun i => (lines i).1
  let d : I → ℝ := fun i => (lines i).2
  have bounds := straddling_pair b o q 0 lo hi paired
  filter_upwards [vertical_remote p t m b a d o (hb o), vertical_remote p t m b a d q (hb q),
    central_rank p t m b a d hm hb none (some first), central_rank p t m b a d hm hb none (some last),
    central_path p t m b lines walk checked hm hb bounds.2.2 gap] with e l r f g mid
  let nc := newCoord m b a d e
  let x := centralDart p t (centralVertical t first kf)
  let y := centralDart p t (centralVertical t last kl)
  have f' : (p.sum t).rowRank nc (.inr none) (.inr (some first)) = beforeCount b 0 := by
    change _=oldLeftCut m b (none : Option I)
    rw [show (p.sum t).rowRank nc (.inr none) (.inr (some first)) =
       oldLeftCut m b (none : Option I) + t.rowRank (crossing (fun i => (lines i).1) (fun i => (lines i).2)) none (some first) from f,
       model_rank,small,add_zero]
  have g' : (p.sum t).rowRank nc (.inr none) (.inr (some last)) =
      beforeCount b 0 + rationalRank t.mate (rationalCoord lines) none (some last) := by
    rw [show (p.sum t).rowRank nc (.inr none) (.inr (some last)) =
       beforeCount b 0 + t.rowRank (crossing (fun i => (lines i).1) (fun i => (lines i).2)) none (some last) from g, model_rank]
  have l' : (p.sum t).rowRank nc (.inr none) (.inl o) = beforeCount b (b o) := by
    simpa only [nc,not_lt.mpr lo.le,if_false,add_zero] using l
  have r' : (p.sum t).rowRank nc (.inr none) (.inl q) = beforeCount b (b q) + Nat.card (t.Others none) := by
    simpa only [nc,hi,if_true] using r
  obtain ⟨cnt,sz⟩ := even
  obtain ⟨bl,br,bo⟩ := bounds
  have attachL : (p.sum t).move nc ((p.sum t).flip (verticalDart p t o)) x := by
    refine Or.inr ⟨rfl,by simp [verticalDart,LineMatching.flip,x,centralDart,centralVertical],?_⟩
    change (p.sum t).rowRank nc (.inr none) (.inl o)/2 = (p.sum t).rowRank nc (.inr none) (.inr (some first))/2
    rw [l',f']; omega
  have attachR : (p.sum t).move nc y ((p.sum t).flip (verticalDart p t q)) := by
    refine Or.inr ⟨rfl,by simp [verticalDart,LineMatching.flip,y,centralDart,centralVertical],?_⟩
    change (p.sum t).rowRank nc (.inr none) (.inr (some last))/2 = (p.sum t).rowRank nc (.inr none) (.inl q)/2
    rw [g',r']; omega
  have flipL : (p.sum t).move nc (verticalDart p t o) ((p.sum t).flip (verticalDart p t o)) := Or.inl rfl
  have entry : Relation.ReflTransGen ((p.sum t).move nc) (verticalDart p t o) x :=
    (Relation.ReflTransGen.single flipL).tail attachL
  have exitR : Relation.ReflTransGen ((p.sum t).move nc) y (verticalDart p t q) :=
    (Relation.ReflTransGen.single attachR).tail (Or.inl (flip_twice _ _).symm)
  exact ⟨(entry.trans (mid _ _)).trans exitR,fun v => (mid v _).trans (reverse_path _ _ entry)⟩

end EvenOrderGeometry.Normalized
