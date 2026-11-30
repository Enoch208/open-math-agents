import LiftingSides

/-! Which member of an odd bundle inherits an old transverse segment?
This verifies the attachment to the first or last strand, and the preservation
of every transverse segment whose two endpoints are away from the cluster. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem beforeCount_monotone {X : Type} [Fintype X] (f : X → ℝ) : Monotone (beforeCount f) := by
  intro a b le
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans_le le⟩

theorem beforeCount_lt_at {X : Type} [Fintype X] (f : X → ℝ) (i : X) (s : ℝ)
    (h : f i < s) : beforeCount f (f i) < beforeCount f s := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2.trans h⟩
  · intro same
    have mem : i ∈ Finset.univ.filter (fun j => f j < s) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [←same] at mem
    exact lt_irrefl _ (Finset.mem_filter.mp mem).2

/-- The receiving strand in an odd bundle, ordered by increasing slope.
When the old transverse side goes to larger x it uses the last crossing in
x-order; going to smaller x uses the first. -/
noncomputable def attachIndex {r : ℕ} (positive : 0 < r) (scaleKey : ℝ) (pre : ℕ) : Fin r :=
  if (pre%2=0 ↔ 0 < scaleKey) then ⟨r-1,by omega⟩ else ⟨0,positive⟩

theorem attachment_index {r : ℕ} (positive : 0 < r) (s : ℝ) (pre : ℕ) :
    strandIndex s (attachIndex positive s pre) = if pre%2=0 then r-1 else 0 := by
  by_cases even : pre%2=0 <;> by_cases pos : 0<s <;> simp [strandIndex,attachIndex,even,pos]

theorem actual_remote_count {X : Type} [Fintype X] {r : ℕ} (f : X → ℝ)
    (m b : ℝ) (a d : Fin r → ℝ) (s : ℝ) (hm : m ≠ 0) (ne : -b/m ≠ s) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      beforeCount (Sum.elim f (fun i => (e^2*d i-b)/(m-e*a i))) s =
      beforeCount f s + if -b/m<s then r else 0 := by
  simpa using rank_remote f (fun i (e:ℝ) => (e^2*d i-b)/(m-e*a i)) (-b/m) s
    (fun i => (LineReplacement.crossing_limit (a i) (d i) m b hm).mono_left nhdsWithin_le_nhds) ne

/-- The original outside endpoint and the distinguished entry strand have
the same half-rank in the new, genuine transverse row. -/
theorem old_port_attaches {X : Type} [Fintype X] {r : ℕ} (f : X → ℝ) (j : X)
    (m b : ℝ) (a d : Fin r → ℝ) (inc : StrictMono a) (odd : Odd r)
    (hm : m ≠ 0) (hb : b ≠ 0) (away : ∀ i, f i ≠ -b/m)
    (oldPair : beforeCount f (-b/m)/2 =
      (beforeCount f (f j) + if -b/m<f j then 1 else 0)/2) :
    ∃ p : Fin r, ∀ᶠ e in 𝓝[>] (0:ℝ),
      thinRank f m b a d p e / 2 =
        beforeCount (Sum.elim f (fun i => (e^2*d i-b)/(m-e*a i))) (f j) / 2 := by
  obtain ⟨k,hk⟩ := odd
  have positive : 0<r := by omega
  let x := -b/m
  let pre := beforeCount f x
  let p := attachIndex positive (x/m) pre
  refine ⟨p,?_⟩
  filter_upwards [bank_ranks f m b a d inc hm hb away,
    actual_remote_count f m b a d (f j) hm (away j).symm] with e banks remote
  have actual := banks p
  change thinRank f m b a d p e = pre + strandIndex (x/m) p at actual
  rw [attachment_index] at actual
  rw [actual,remote]
  have old : pre/2 = (beforeCount f (f j) + if x<f j then 1 else 0)/2 := oldPair
  change (pre + (if pre%2=0 then r-1 else 0))/2 =
    (beforeCount f (f j) + if x<f j then r else 0)/2
  rcases lt_or_gt_of_ne (away j) with lt|gt
  · have small : beforeCount f (f j) < pre := beforeCount_lt_at f j x lt
    have no : ¬ x < f j := not_lt.mpr lt.le
    simp only [no,if_false,add_zero] at old ⊢
    split <;> omega
  · have lt : x < f j := gt
    have le : pre ≤ beforeCount f (f j) := beforeCount_monotone f lt.le
    simp only [lt,if_true] at old ⊢
    split <;> omega

/-- Any old transverse edge with endpoints on one side of the replaced
crossing survives on exactly the same supporting line. -/
theorem unchanged_edge {X : Type} [Fintype X] {r : ℕ} (f : X → ℝ)
    (m b : ℝ) (a d : Fin r → ℝ) (i j : X) (hm : m ≠ 0) (odd : Odd r)
    (away : ∀ q, f q ≠ -b/m) (side : -b/m < f i ↔ -b/m < f j)
    (old : (beforeCount f (f i) + if -b/m < f i then 1 else 0)/2 =
      (beforeCount f (f j) + if -b/m < f j then 1 else 0)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), let row := Sum.elim f (fun k => (e^2*d k-b)/(m-e*a k))
      beforeCount row (f i)/2 = beforeCount row (f j)/2 := by
  obtain ⟨k,hk⟩ := odd
  filter_upwards [actual_remote_count f m b a d (f i) hm (away i).symm,
    actual_remote_count f m b a d (f j) hm (away j).symm] with e hl hr
  dsimp only
  rw [hl,hr]
  by_cases p : -b/m < f i
  · have q := side.mp p
    simp only [p,q,if_true] at old ⊢; omega
  · have q := mt side.mpr p
    simpa only [p,q,if_false,add_zero] using old

end EvenOrderGeometry.Normalized
