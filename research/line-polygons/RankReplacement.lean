import AffineReplacement
import CrossingRanks
import ReplacementChecks

/-! Ranks during replacement. A remote omission keeps its parity when one
retained crossing becomes an odd cluster. Inside a shrinking cluster the
rank is exactly the number of old points on the left plus the model rank. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem rank_sum {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → ℝ) (g : Y → ℝ) (s : ℝ) :
    beforeCount (Sum.elim f g) s = beforeCount f s + beforeCount g s := by
  simp only [beforeCount,Finset.card_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rfl

theorem rank_constant {Y : Type} [Fintype Y] (x t : ℝ) :
    beforeCount (fun _ : Y => x) t = if x < t then Fintype.card Y else 0 := by
  by_cases h : x<t <;> simp [beforeCount,h]

theorem rank_affine {Y : Type} [Fintype Y] (v : Y → ℝ) (t k b : ℝ) (pos : 0 < k) :
    beforeCount (fun y => b+k*v y) (b+k*t) = beforeCount v t := by
  simp [beforeCount,pos]

theorem rank_of_comparisons {X : Type} [Fintype X] (f g : X → ℝ) (s t : ℝ)
    (same : ∀ x, f x < s ↔ g x < t) : beforeCount f s = beforeCount g t := by
  simp [beforeCount,same]

theorem eventually_comparison {T : Type} {l : Filter T} {f g : T → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (ne : a ≠ b) :
    ∀ᶠ e in l, f e < g e ↔ a < b := by
  rcases lt_or_gt_of_ne ne with lo | hi
  · exact (hf.eventually_lt hg lo).mono fun _ h => ⟨fun _ => lo,fun _ => h⟩
  · exact (hg.eventually_lt hf hi).mono fun _ h =>
      ⟨fun e => (lt_asymm e h).elim,fun e => (lt_asymm e hi).elim⟩

theorem eventually_rank {X T : Type} [Fintype X] {l : Filter T}
    (f : X → T → ℝ) (base : X → ℝ) (t : T → ℝ) (s : ℝ)
    (h : ∀ i, ∀ᶠ e in l, f i e < t e ↔ base i < s) :
    ∀ᶠ e in l, beforeCount (fun i => f i e) (t e) = beforeCount base s := by
  filter_upwards [Filter.eventually_all.mpr h] with e he
  exact rank_of_comparisons _ _ _ _ he

/-- The rank of a point that stays separated from the old crossing increases
by r-1 on one side and by zero on the other. In particular its parity survives
on each old transverse line when the cluster has odd size. -/
theorem rank_remote {X Y T : Type} [Fintype X] [Fintype Y] {l : Filter T}
    (outside : X → ℝ) (cluster : Y → T → ℝ) (x s : ℝ)
    (lim : ∀ i, Tendsto (cluster i) l (𝓝 x)) (ne : x ≠ s) :
    ∀ᶠ e in l, beforeCount (Sum.elim outside (fun i => cluster i e)) s =
      beforeCount outside s + if x<s then Fintype.card Y else 0 := by
  have h := eventually_rank cluster (fun _ => x) (fun _ => s) s
    (fun i => eventually_comparison (lim i) tendsto_const_nhds ne)
  filter_upwards [h] with e he
  rw [rank_sum,he,rank_constant]

theorem remote_parity {X Y T : Type} [Fintype X] [Fintype Y] {l : Filter T}
    (outside : X → ℝ) (cluster : Y → T → ℝ) (x s : ℝ)
    (lim : ∀ i, Tendsto (cluster i) l (𝓝 x)) (ne : x ≠ s) (odd : Odd (Fintype.card Y)) :
    ∀ᶠ e in l, beforeCount (Sum.elim outside (fun i => cluster i e)) s % 2 =
      (beforeCount outside s + if x<s then 1 else 0)%2 := by
  obtain ⟨k,hk⟩ := odd
  filter_upwards [rank_remote outside cluster x s lim ne] with e he
  rw [he]
  by_cases le : x<s
  · simp only [le,if_true,hk]; omega
  · simp only [le,if_false]

/-- The actual intersections of the r thin straight lines with the fixed
transverse graph y=m*x+b satisfy the remote parity conclusion. -/
theorem transverse_remote {X Y : Type} [Fintype X] [Fintype Y] (outside : X → ℝ)
    (m b : ℝ) (a d : Y → ℝ) (s : ℝ) (hm : m ≠ 0) (ne : -b/m ≠ s)
    (odd : Odd (Fintype.card Y)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      beforeCount (Sum.elim outside (fun i => (e^2*d i-b)/(m-e*a i))) s % 2 =
      (beforeCount outside s + if -b/m<s then 1 else 0)%2 := by
  apply remote_parity outside _ (-b/m) s _ ne odd
  exact fun i => (LineReplacement.crossing_limit (a i) (d i) m b hm).mono_left nhdsWithin_le_nhds

/-- At a point inside the local model, old lines contribute the same fixed
count for every position in the model. This gives the parity offset along an
inserted line and along the fixed vertical passage. -/
theorem cluster_rank {X Y T : Type} [Fintype X] [Fintype Y] {l : Filter T}
    (outside : X → T → ℝ) (base : X → ℝ) (model : Y → ℝ) (cut : ℝ)
    (shift scale : T → ℝ) (center : ℝ)
    (oldLimit : ∀ i, Tendsto (outside i) l (𝓝 (base i)))
    (away : ∀ i, base i ≠ center) (shiftLimit : Tendsto shift l (𝓝 center))
    (scaleLimit : Tendsto scale l (𝓝 0)) (positive : ∀ᶠ e in l, 0 < scale e) :
    ∀ᶠ e in l,
      beforeCount (Sum.elim (fun i => outside i e) (fun j => shift e+scale e*model j))
        (shift e+scale e*cut) = beforeCount base center + beforeCount model cut := by
  have lim : Tendsto (fun e => shift e + scale e*cut) l (𝓝 center) := by
    simpa using shiftLimit.add (scaleLimit.mul_const cut)
  have h := eventually_rank outside base (fun e => shift e+scale e*cut) center
    (fun i => eventually_comparison (oldLimit i) lim (away i))
  filter_upwards [h,positive] with e he hp
  rw [rank_sum,he,rank_affine _ _ _ _ hp]

/-- When the old transverse crossing is replaced, the rank of the jth strand
is its internal rank plus the number of old points before the original one.
The internal order may be read from the first-order transverse coefficient. -/
theorem transverse_cluster {X Y : Type} [Fintype X] [Fintype Y] (outside : X → ℝ)
    (m b : ℝ) (a d : Y → ℝ) (t : Y) (hm : m ≠ 0)
    (away : ∀ x, outside x ≠ -b/m)
    (different : Function.Injective (fun i => a i*(-b/m)/m)) :
    let f := fun i (e : ℝ) => (e^2*d i-b)/(m-e*a i)
    ∀ᶠ e in 𝓝[>] (0:ℝ), beforeCount (Sum.elim outside (fun i => f i e)) (f t e) =
      beforeCount outside (-b/m) + beforeCount (fun i => a i*(-b/m)/m) (a t*(-b/m)/m) := by
  dsimp only
  let f := fun i (e : ℝ) => (e^2*d i-b)/(m-e*a i)
  let z := -b/m
  let key := fun i => a i*z/m
  have hz : m*z = -b := by dsimp [z]; field_simp
  have lim : Tendsto (f t) (𝓝[>] (0:ℝ)) (𝓝 z) :=
    (LineReplacement.crossing_limit (a t) (d t) m b hm).mono_left nhdsWithin_le_nhds
  have old := eventually_rank (fun i _ => outside i) outside (f t) z
    (fun i => eventually_comparison tendsto_const_nhds lim (away i))
  have localOrder (i : Y) : ∀ᶠ e in 𝓝[>] (0:ℝ), f i e < f t e ↔ key i < key t := by
    by_cases same : i=t
    · subst i; simp
    · rcases lt_or_gt_of_ne (different.ne same) with lo | hi
      · exact (LineReplacement.transverse_order hm hz lo (u:=d i) (v:=d t)).mono fun _ lt =>
          ⟨fun _ => lo,fun _ => lt⟩
      · exact (LineReplacement.transverse_order hm hz hi (u:=d t) (v:=d i)).mono fun _ lt =>
          ⟨fun e => (lt_asymm e lt).elim,fun e => (lt_asymm e hi).elim⟩
  have loc := eventually_rank f key (f t) (key t) localOrder
  filter_upwards [old,loc] with e he hl
  rw [rank_sum]; exact congrArg₂ (·+·) he hl

end EvenOrderGeometry.Normalized
