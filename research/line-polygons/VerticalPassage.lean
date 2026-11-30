import ExteriorAttachments

/-! Ranks on the matched vertical line at the center. Its original straight
passage attaches to the first and last internal crossings. An even cut rank
on the removed support places every one of its sides on a single side of the
cluster center. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem straddling_pair {X : Type} [Fintype X] (f : X → ℝ) (i j : X) (x : ℝ)
    (left : f i < x) (right : x < f j)
    (paired : beforeCount f (f i)/2 = beforeCount f (f j)/2) :
    beforeCount f (f i)+1 = beforeCount f x ∧ beforeCount f (f j) = beforeCount f x ∧
      beforeCount f x % 2 = 1 := by
  have a := beforeCount_lt_at f i x left
  have b := beforeCount_monotone f right.le
  omega

theorem gap_separates_sides {X : Type} [Fintype X] (f : X → ℝ) (i j : X)
    (away : ∀ k, f k ≠ 0) (gap : beforeCount f 0%2=0)
    (paired : beforeCount f (f i)/2=beforeCount f (f j)/2) : 0 < f i * f j := by
  rcases lt_or_gt_of_ne (away i) with lo|hi <;> rcases lt_or_gt_of_ne (away j) with lo'|hi'
  · exact mul_pos_of_neg_of_neg lo lo'
  · have h := (straddling_pair f i j 0 lo hi' paired).2.2; omega
  · have h := (straddling_pair f j i 0 lo' hi paired.symm).2.2; omega
  · exact mul_pos hi hi'

noncomputable def passageRow {X : Type} {v : ℕ} (f : X → ℝ) (localY : Fin v → ℝ) (e : ℝ) :
    Sum X (Fin v) → ℝ := Sum.elim f (fun j => e^2*localY j)

theorem vertical_rank {X : Type} [Fintype X] {v : ℕ} (f : X → ℝ) (localY : Fin v → ℝ)
    (inc : StrictMono localY) (away : ∀ i, f i ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ j, beforeCount (passageRow f localY e) (e^2*localY j) =
      beforeCount f 0 + j.val := by
  have scale : Tendsto (fun e : ℝ => e^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun e : ℝ => e^2) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have positive : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e^2 := by
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e h
    exact pow_pos h 2
  rw [Filter.eventually_all]; intro j
  have t := cluster_rank (fun i _ => f i) f localY (localY j) (fun _ : ℝ => 0) (fun e => e^2)
    0 (fun _ => tendsto_const_nhds) away tendsto_const_nhds scale positive
  simpa only [zero_add,passageRow,beforeCount_entry localY inc] using t

theorem vertical_passage {X : Type} [Fintype X] {v : ℕ} (even : Even v) (nonempty : 0<v)
    (f : X → ℝ) (localY : Fin v → ℝ) (inc : StrictMono localY)
    (away : ∀ i, f i ≠ 0) (i j : X) (left : f i < 0) (right : 0 < f j)
    (old : beforeCount f (f i)/2 = beforeCount f (f j)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), let rank := beforeCount (passageRow f localY e)
      rank (f i)/2 = rank (e^2*localY ⟨0,nonempty⟩)/2 ∧
      rank (e^2*localY ⟨v-1,by omega⟩)/2 = rank (f j)/2 ∧
      ∀ k l : Fin v, (rank (e^2*localY k)/2=rank (e^2*localY l)/2 ↔
        (k.val+1)/2=(l.val+1)/2) := by
  have reach := straddling_pair f i j 0 left right old
  have collapse (q : Fin v) : Tendsto (fun e : ℝ => e^2*localY q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun e : ℝ => e^2*localY q) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have leftRank := rank_remote f _ 0 (f i) collapse (away i).symm
  have rightRank := rank_remote f _ 0 (f j) collapse (away j).symm
  filter_upwards [vertical_rank f localY inc away,leftRank,rightRank] with e inside l r
  obtain ⟨k,hk⟩ := even
  have a : beforeCount (passageRow f localY e) (f i) = beforeCount f (f i) := by
    simpa only [passageRow,not_lt.mpr left.le,if_false,add_zero] using l
  have b : beforeCount (passageRow f localY e) (f j) = beforeCount f (f j)+v := by
    simpa only [passageRow,right,if_true,Fintype.card_fin] using r
  dsimp only
  rw [a,b,inside,inside]
  simp only [add_zero]
  obtain ⟨fleft,fright,fodd⟩ := reach
  refine ⟨by omega,by omega,?_⟩
  intro k l
  rw [inside,inside]
  omega

end EvenOrderGeometry.Normalized
