import GeneralPosition

/-! Detect the selected intervals and the safety of omitted crossings from
the integer ranks of intersection coordinates on the supporting lines. -/

namespace EvenOrderGeometry
open OMA.S_even_order_simple_polygon_line_maximum
open LineReplacement

noncomputable def beforeCount {V : Type} [Fintype V] (f : V → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun u => f u < t).card

theorem beforeCount_reindex {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → ℝ) (t : ℝ) :
    beforeCount (fun x => f (e x)) t = beforeCount f t := by
  classical
  unfold beforeCount
  let a := Finset.univ.filter (fun x : X => f (e x) < t)
  let b := Finset.univ.filter (fun y : Y => f y < t)
  have eq : a.image e = b := by
    ext y
    constructor
    · rintro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
    · rintro h
      refine Finset.mem_image.mpr ⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
        e.apply_symm_apply y⟩
      simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.mp h).2
  change a.card = b.card
  rw [← eq,Finset.card_image_of_injective _ e.injective]

theorem beforeCount_atCut {m : ℕ} (f : Fin m → ℝ) (t : ℝ) (j : Fin m)
    (cut : ∀ k, f k < t ↔ k < j) : beforeCount f t = j.val := by
  classical
  have eq : (Finset.univ.filter (fun k => f k < t)) = Finset.Iio j := by
    ext k; simp [cut]
  rw [beforeCount,eq,Fin.card_Iio]

theorem beforeCount_entry {m : ℕ} (f : Fin m → ℝ) (inc : StrictMono f) (j : Fin m) :
    beforeCount f (f j) = j.val := beforeCount_atCut f (f j) j (fun _ => inc.lt_iff_lt)

theorem beforeCount_odd_of_covered {m : ℕ} (f : Fin (2*m) → ℝ) (inc : StrictMono f)
    (j : Fin (2*m)) (t : ℝ) (avoid : ∀ k, f k ≠ t)
    (lo : min (f j) (f (adjacentIndex j)) ≤ t)
    (hi : t ≤ max (f j) (f (adjacentIndex j))) : beforeCount f t % 2 = 1 := by
  have cut (a b : Fin (2*m)) (succ : a.val+1 = b.val) (odd : b.val%2=1)
      (lower : f a ≤ t) (upper : t ≤ f b) : beforeCount f t % 2 = 1 := by
    have lb : f a < t := lt_of_le_of_ne lower (avoid a)
    have ub : t < f b := lt_of_le_of_ne upper (avoid b).symm
    have same : ∀ k, f k < t ↔ k < b := by
      intro k
      constructor
      · exact fun e => inc.lt_iff_lt.mp (e.trans ub)
      · intro hb
        have less : k.val ≤ a.val := by have h : k.val < b.val := hb; omega
        exact (inc.monotone (show k ≤ a from less)).trans_lt lb
    rw [beforeCount_atCut f t b same]; exact odd
  by_cases even : j.val % 2 = 0
  · have step : (adjacentIndex j).val = j.val+1 := by simp [adjacentIndex,even]
    have le : j ≤ adjacentIndex j := by change j.val ≤ (adjacentIndex j).val; omega
    rw [min_eq_left (inc.monotone le)] at lo
    rw [max_eq_right (inc.monotone le)] at hi
    exact cut _ _ step.symm (by omega) lo hi
  · have step : (adjacentIndex j).val = j.val-1 := by simp [adjacentIndex,even]
    have le : adjacentIndex j ≤ j := by change (adjacentIndex j).val ≤ j.val; omega
    rw [min_eq_right (inc.monotone le)] at lo
    rw [max_eq_left (inc.monotone le)] at hi
    exact cut _ _ (by omega) (by omega) lo hi

namespace SortedRows

noncomputable def coordinate {n : ℕ} {V : Type} (c : SortedRows n V) (i : Fin n)
    (k : Fin (2*c.half i)) : ℝ := coord (c.lines i) (c.pos ((c.row i k).val))

noncomputable def rankAt {n : ℕ} {V : Type} (c : SortedRows n V) (i : Fin n)
    (p : ℝ × ℝ) : ℕ := beforeCount (c.coordinate i) (coord (c.lines i) p)

theorem rankAt_entry {n : ℕ} {V : Type} (c : SortedRows n V) (i : Fin n) (j : Fin (2*c.half i)) :
    c.rankAt i (c.pos ((c.row i j).val)) = j.val :=
  beforeCount_entry (c.coordinate i) (c.increasing i) j

theorem odd_of_covered {n : ℕ} {V : Type} (c : SortedRows n V) (v : V) (b : Bool) (p : ℝ × ℝ)
    (inc : (c.lines (c.side v b)).on p) (missing : ∀ w, c.pos w ≠ p)
    (bounds : inBounds (c.lines (c.side v b)) (c.pos v) (c.pos (c.along v b).val) p) :
    c.rankAt (c.side v b) p % 2 = 1 := by
  let i := c.side v b
  let u : {w : V // (c.lines i).on (c.pos w)} := ⟨v,c.on_side v b⟩
  let j := (c.row i).symm u
  have same : c.row i j = u := (c.row i).apply_symm_apply u
  have paired : c.row i (adjacentIndex j) = c.along v b := rfl
  apply beforeCount_odd_of_covered (c.coordinate i) (c.increasing i) j
  · intro k eq
    exact missing _ (coord_injective (c.row i k).property inc eq)
  · simpa only [coordinate,same,paired] using bounds.1
  · simpa only [coordinate,same,paired] using bounds.2

end SortedRows

namespace GeneralPosition

variable {n : ℕ} (A : GeneralPosition n)

/-- Number of retained partners on support i strictly before p. -/
noncomputable def rank (m : Fin n → Fin n) (i : Fin n) (p : ℝ × ℝ) : ℕ :=
  beforeCount (fun j : ↥(partners m i) => coord (A.lines i) (A.meet i j.val))
              (coord (A.lines i) p)

theorem rank_rows {m : Fin n → Fin n} (inv : Function.Involutive m) (free : ∀ i, m i ≠ i)
    (he : Even n) (i : Fin n) (p : ℝ × ℝ) :
    (A.sortedRows inv free he).rankAt i p = A.rank m i p := by
  let c := A.sortedRows inv free he
  let e := Equiv.ofBijective _ (A.row_bijective inv i)
  let g : Fin (2*c.half i) ≃ ↥(partners m i) := (c.row i).trans e.symm
  have eq (k : Fin (2*c.half i)) : A.pos (c.row i k).val = A.meet i (g k).val := by
    rw [← A.pos_atPair inv i (g k)]
    apply congrArg A.pos
    exact congrArg Subtype.val (e.apply_symm_apply (c.row i k)).symm
  unfold SortedRows.rankAt GeneralPosition.rank
  change beforeCount (c.coordinate i) _ = _
  have fn : c.coordinate i =
      fun k => coord (A.lines i) (A.meet i (g k).val) := funext fun k => congrArg _ (eq k)
  rw [fn]
  exact beforeCount_reindex g (fun j : ↥(partners m i) => coord (A.lines i) (A.meet i j.val)) (coord (A.lines i) p)

/-- An omitted pair is safe when at least one line has even preceding rank.
All crossing tests concern actual real intersections. -/
theorem safe_of_matching_ranks {m : Fin n → Fin n} (inv : Function.Involutive m)
    (free : ∀ i, m i ≠ i) (he : Even n)
    (safe : ∀ i, ¬(A.rank m i (A.meet i (m i))%2=1 ∧ A.rank m (m i) (A.meet i (m i))%2=1)) :
    (A.sortedRows inv free he).safeOmissions := by
  let c := A.sortedRows inv free he
  intro v b w d different p hp hq unused both
  let i := c.side v b
  let j := c.side w d
  have ne : i ≠ j := fun h => different (congrArg c.lines h)
  have pEq : p = A.meet i j :=
    intersection_unique different hp hq (A.incidenceLeft ne) (A.incidenceRight ne)
  have matched : j = m i := by
    by_contra miss
    let t : ↥(partners m i) := ⟨j,mem_partners.mpr ⟨ne.symm,miss⟩⟩
    exact unused (atPair inv i t) ((A.pos_atPair inv i t).trans pEq.symm)
  have first : A.rank m i p % 2 = 1 := (A.rank_rows inv free he i p) ▸
    c.odd_of_covered v b p hp unused both.1
  have second : A.rank m j p % 2 = 1 := (A.rank_rows inv free he j p) ▸
    c.odd_of_covered w d p hq unused both.2
  rw [pEq,matched] at first second
  exact safe i ⟨first,second⟩

/-- Selected segment relation on retained pairs, expressed entirely in terms of
the two integer ranks. Equal half-ranks mean consecutive indices 2k and 2k+1. -/
def selected {m : Fin n → Fin n} (v w : Corner m) : Prop :=
  v ≠ w ∧ ∃ i, (A.lines i).on (A.pos v) ∧ (A.lines i).on (A.pos w) ∧
    A.rank m i (A.pos v)/2 = A.rank m i (A.pos w)/2

theorem adjacent_of_equal_half {h : ℕ} (j k : Fin (2*h)) (ne : j ≠ k)
    (same : j.val/2 = k.val/2) : adjacentIndex j = k := by
  have nv : j.val ≠ k.val := fun eq => ne (Fin.ext eq)
  apply Fin.ext
  by_cases z : j.val%2=0
  · simp [adjacentIndex,z]; omega
  · simp [adjacentIndex,z]; omega

theorem along_of_selected {m : Fin n → Fin n} (inv : Function.Involutive m)
    (free : ∀ i, m i ≠ i) (he : Even n) {v w : Corner m} (edge : A.selected v w) :
    ∃ b, ((A.sortedRows inv free he).along v b).val = w := by
  let c := A.sortedRows inv free he
  obtain ⟨different,i,onv,onw,h⟩ := edge
  have pair {v w : Corner m} {i : Fin n} (hv : (c.lines i).on (c.pos v))
      (hw : (c.lines i).on (c.pos w)) (ne : v ≠ w)
      (same : A.rank m i (A.pos v)/2 = A.rank m i (A.pos w)/2) :
      (c.pairOn i ⟨v,hv⟩).val = w := by
    let j := (c.row i).symm ⟨v,hv⟩
    let k := (c.row i).symm ⟨w,hw⟩
    have hj : c.row i j = ⟨v,hv⟩ := (c.row i).apply_symm_apply _
    have hk : c.row i k = ⟨w,hw⟩ := (c.row i).apply_symm_apply _
    have rankj : A.rank m i (A.pos v) = j.val := by
      rw [← A.rank_rows inv free he]
      change c.rankAt i (c.pos v) = j.val
      simpa only [hj] using c.rankAt_entry i j
    have rankk : A.rank m i (A.pos w) = k.val := by
      rw [← A.rank_rows inv free he]
      change c.rankAt i (c.pos w) = k.val
      simpa only [hk] using c.rankAt_entry i k
    have ne' : j ≠ k := by
      intro eq; exact ne (congrArg Subtype.val (hj.symm.trans ((congrArg (c.row i) eq).trans hk)))
    rw [rankj,rankk] at same
    have which := adjacent_of_equal_half j k ne' same
    change (c.row i (adjacentIndex j)).val = _
    rw [which,hk]
  let b := c.port v i
  have supports : c.side v b = i := c.port_spec v i onv
  refine ⟨b,?_⟩
  apply pair (c.on_side v b) (by rw [supports]; exact onw) different
  rw [supports]; exact h

/-- A certificate with no auxiliary geometric rows: checking the reachability
of the integer-rank pairing and the parity of one missing crossing per line
is enough to attain the sharp maximum for real simple polygons. -/
theorem maximum_of_ranks {m : Fin n → Fin n} (inv : Function.Involutive m)
    (free : ∀ i, m i ≠ i) (hn : 4 ≤ n) (he : Even n)
    (connected : ∀ v w : Corner m, Relation.ReflTransGen A.selected v w)
    (safe : ∀ i, ¬(A.rank m i (A.meet i (m i))%2=1 ∧ A.rank m (m i) (A.meet i (m i))%2=1)) :
    IsGreatest (possible n) (n*(n-2)/2) := by
  apply maximum_from_sorted_rows hn he m inv free (A.sortedRows inv free he) _
    (A.safe_of_matching_ranks inv free he safe)
  intro v w
  exact Relation.ReflTransGen.mono (fun _ _ e => A.along_of_selected inv free he e) v w (connected v w)

end GeneralPosition
end EvenOrderGeometry
