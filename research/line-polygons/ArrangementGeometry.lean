import EvenOrderStatement

/-! General lemmas for the extremal polygon construction. The proof below uses
only the geometric definitions from the accompanying statement. -/

/- The counting lemmas in namespace PolygonLines are from betaww, public project note 729370, November 30, 2026. -/

namespace PolygonLines


theorem occurrences_bound {n k : ℕ} (label : Fin k → Fin n) (next : Equiv.Perm (Fin k))
    (distinct : ∀ i, label i ≠ label (next i))
    (pairs : Function.Injective (fun i => s(label i, label (next i)))) (v : Fin n) :
    (Finset.univ.filter (fun i => label i = v)).card ≤ (n - 1) / 2 := by
  classical
  let A := Finset.univ.filter (fun i => label i = v)
  have at_v {i : Fin k} (hi : i ∈ A) : label i = v := (Finset.mem_filter.mp hi).2
  let out (i : Fin k) := label (next i)
  let inc (i : Fin k) := label (next.symm i)
  have hout : Set.InjOn out (A : Set (Fin k)) := by
    intro i hi j hj h
    exact pairs (Sym2.eq_iff.mpr (Or.inl ⟨(at_v hi).trans (at_v hj).symm, h⟩))
  have hinc : Set.InjOn inc (A : Set (Fin k)) := by
    intro i hi j hj h
    apply next.symm.injective
    apply pairs
    apply Sym2.eq_iff.mpr
    exact Or.inl ⟨h, by simpa only [Equiv.apply_symm_apply] using (at_v hi).trans (at_v hj).symm⟩
  have disjoint : Disjoint (A.image out) (A.image inc) := by
    apply Finset.disjoint_left.mpr
    intro w h₁ h₂
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h₂
    have same : i = next.symm j := pairs <| Sym2.eq_iff.mpr <| Or.inr ⟨by
      simpa only [Equiv.apply_symm_apply] using (at_v hi).trans (at_v hj).symm, heq.symm⟩
    exact distinct i <| by simpa [same] using (at_v hi).trans (at_v hj).symm
  have neighbors : A.image out ∪ A.image inc ⊆ Finset.univ.erase v := by
    intro w hw
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.mp hw with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact fun heq => distinct i ((at_v hi).trans heq.symm)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      intro heq
      apply distinct (next.symm i)
      simpa only [Equiv.apply_symm_apply] using heq.trans (at_v hi).symm
  have h := Finset.card_le_card neighbors
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_image_of_injOn hout,
    Finset.card_image_of_injOn hinc, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at h
  change A.card ≤ (n - 1) / 2
  omega


theorem side_bound_perm {n k : ℕ} (label : Fin k → Fin n) (next : Equiv.Perm (Fin k))
    (distinct : ∀ i, label i ≠ label (next i))
    (pairs : Function.Injective (fun i => s(label i, label (next i)))) :
    k ≤ n * ((n - 1) / 2) := by
  calc
    k = ∑ v, (Finset.univ.filter (fun i => label i = v)).card := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_eq_sum_card_fiberwise (f := label) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _))
    _ ≤ ∑ _ : Fin n, (n - 1) / 2 :=
      Finset.sum_le_sum (fun v _ => occurrences_bound label next distinct pairs v)
    _ = _ := by simp


theorem side_bound {n k : ℕ} [NeZero k] (label : Fin k → Fin n)
    (distinct : ∀ i, label i ≠ label (i + 1))
    (pairs : Function.Injective (fun i => s(label i, label (i + 1)))) :
    k ≤ n * ((n - 1) / 2) :=
  side_bound_perm label (Equiv.addRight (1 : Fin k)) distinct pairs

end PolygonLines

namespace EvenOrderGeometry

open OMA.S_even_order_simple_polygon_line_maximum

theorem intersection_unique {l r : PlaneLine} (different : l ≠ r) {p q : ℝ × ℝ}
    (lp : l.on p) (rp : r.on p) (lq : l.on q) (rq : r.on q) : p = q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨z,w⟩
  cases l with
  | vertical a =>
    cases r with
    | vertical b =>
      simp only [PlaneLine.on] at *
      exact (different (congrArg PlaneLine.vertical (lp.symm.trans rp))).elim
    | graph m b =>
      simp only [PlaneLine.on] at *
      exact Prod.ext (lp.trans lq.symm) (by rw [rp,rq,lp,lq])
  | graph m b =>
    cases r with
    | vertical c =>
      simp only [PlaneLine.on] at *
      exact Prod.ext (rp.trans rq.symm) (by rw [lp,lq,rp,rq])
    | graph u v =>
      simp only [PlaneLine.on] at lp rp lq rq
      have ne : m-u ≠ 0 := by
        intro he
        have mu : m=u := by linarith
        subst u
        have bv : b=v := by linarith
        exact different (by rw [bv])
      have eq : (m-u)*(x-z) = 0 := by nlinarith [lp,rp,lq,rq]
      have xz : x=z := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ne)
      exact Prod.ext xz (by rw [lp,lq,xz])

theorem upper {n k : ℕ} (d : PlaneDrawing n k) : k ≤ n*((n-1)/2) := by
  have hk := d.length_ge
  let : NeZero k := ⟨by omega⟩
  have hn (i : Fin k) : nextIndex i = i+1 := by
    apply Fin.ext
    simp [nextIndex, Fin.val_add, Nat.add_mod_mod]
  have diff (i : Fin k) : d.label i ≠ d.label (i+1) := by
    rw [← hn]
    exact fun h => d.turns i (congrArg d.family h)
  apply PolygonLines.side_bound d.label diff
  intro i j h
  have hi := d.finishes i
  have hi' := d.starts (nextIndex i)
  have hj := d.finishes j
  have hj' := d.starts (nextIndex j)
  rcases Sym2.eq_iff.mp h with h | h
  · obtain ⟨h₁,h₂⟩ := h
    rw [← hn, ← hn] at h₂
    rw [← h₁] at hj
    rw [← h₂] at hj'
    have hv := d.verticesDistinct (intersection_unique (d.turns i) hi hi' hj hj')
    simpa only [hn, add_left_inj] using hv
  · obtain ⟨h₁,h₂⟩ := h
    rw [← hn] at h₁ h₂
    rw [← h₁] at hj'
    rw [h₂] at hi'
    have hv := d.verticesDistinct (intersection_unique (by simpa only [h₂] using d.turns i) hi hi' hj' hj)
    simpa only [hn, add_left_inj] using hv

theorem upper_even {n k : ℕ} (hn : Even n) (d : PlaneDrawing n k) :
    k ≤ n * (n - 2) / 2 := by
  obtain ⟨m, hm⟩ := hn
  have hdiv : 2 ∣ n - 2 := by omega
  have halves : (n-1)/2 = (n-2)/2 := by omega
  simpa only [Nat.mul_div_assoc n hdiv, ← halves] using upper d

/-- A coordinate that is injective along the specified line. -/
def coord : PlaneLine → (ℝ × ℝ) → ℝ
  | .vertical _, p => p.2
  | .graph _ _, p => p.1

def inBounds (l : PlaneLine) (a b p : ℝ × ℝ) : Prop :=
  min (coord l a) (coord l b) ≤ coord l p ∧ coord l p ≤ max (coord l a) (coord l b)

theorem coord_injective {l : PlaneLine} {p q : ℝ × ℝ}
    (hp : l.on p) (hq : l.on q) (eq : coord l p = coord l q) : p = q := by
  cases l with
  | vertical c => exact Prod.ext (hp.trans hq.symm) eq
  | graph m b =>
    refine Prod.ext eq ?_
    change p.2 = m*p.1+b at hp
    change q.2 = m*q.1+b at hq
    change p.1 = q.1 at eq
    rw [hp, hq, eq]

theorem mix_on {l : PlaneLine} {a b : ℝ × ℝ} (ha : l.on a) (hb : l.on b)
    (t : ℝ) : l.on (mix a b t) := by
  cases l <;> simp only [PlaneLine.on, mix] at * <;> rw [ha, hb] <;> ring

theorem mix_bounds (l : PlaneLine) (a b : ℝ × ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    inBounds l a b (mix a b t) := by
  have hx : coord l (mix a b t) = (1-t)*coord l a + t*coord l b := by cases l <;> rfl
  unfold inBounds
  rw [hx]
  have hnon : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  constructor
  · calc
      min (coord l a) (coord l b) = (1-t)*min (coord l a) (coord l b) +
          t*min (coord l a) (coord l b) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) hnon)
                   (mul_le_mul_of_nonneg_left (min_le_right ..) ht.1)
  · calc
      _ ≤ (1-t)*max (coord l a) (coord l b) + t*max (coord l a) (coord l b) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hnon)
          (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)
      _ = max (coord l a) (coord l b) := by ring

theorem endpoint_in_overlap {l : PlaneLine} {a b c d p : ℝ × ℝ}
    (hab : inBounds l a b p) (hcd : inBounds l c d p) :
    inBounds l a b c ∨ inBounds l a b d ∨ inBounds l c d a ∨ inBounds l c d b := by
  rcases le_total (min (coord l a) (coord l b)) (min (coord l c) (coord l d)) with h | h
  · have hh := hcd.1.trans hab.2
    rcases le_total (coord l c) (coord l d) with he | he
    · exact Or.inl (by simpa only [inBounds, min_eq_left he] using And.intro h hh)
    · exact Or.inr (Or.inl (by simpa only [inBounds, min_eq_right he] using And.intro h hh))
  · have hh := hab.1.trans hcd.2
    rcases le_total (coord l a) (coord l b) with he | he
    · exact Or.inr (Or.inr (Or.inl (by simpa only [inBounds, min_eq_left he] using And.intro h hh)))
    · exact Or.inr (Or.inr (Or.inr (by simpa only [inBounds, min_eq_right he] using And.intro h hh)))

def endpoint {k : ℕ} (i v : Fin k) : Prop := v = i ∨ v = nextIndex i

theorem no_common_endpoint {k : ℕ} {i j v : Fin k} (hn : neighbor k i j = false)
    (hi : endpoint i v) (hj : endpoint j v) : False := by
  have hij : i ≠ j := by rintro rfl; simp [neighbor] at hn
  have hfor : nextIndex i ≠ j := by rintro rfl; simp [neighbor, nextIndex] at hn
  have hback : i ≠ nextIndex j := by rintro rfl; simp [neighbor, nextIndex] at hn
  let : NeZero k := ⟨by have hk := i.isLt; omega⟩
  have hs (u : Fin k) : nextIndex u = u+1 := by
    apply Fin.ext
    simp [nextIndex, Fin.val_add, Nat.add_mod_mod]
  have both : nextIndex i ≠ nextIndex j := by
    intro eq
    rw [hs, hs] at eq
    exact hij (add_right_cancel eq)
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> subst v <;> contradiction

/-- A cyclic sequence with genuine turns and all stated incidences. -/
structure Trace (n k : ℕ) where
  point : Fin k → ℝ × ℝ
  lines : Fin n → PlaneLine
  label : Fin k → Fin n
  atLeastThree : 3 ≤ k
  distinct : Function.Injective point
  turns : ∀ i, lines (label i) ≠ lines (label (nextIndex i))
  starts : ∀ i, (lines (label i)).on (point i)
  finishes : ∀ i, (lines (label i)).on (point (nextIndex i))

namespace Trace

def support {n k : ℕ} (c : Trace n k) (i : Fin k) : PlaneLine := c.lines (c.label i)

def covers {n k : ℕ} (c : Trace n k) (i : Fin k) (p : ℝ × ℝ) : Prop :=
  inBounds (c.support i) (c.point i) (c.point (nextIndex i)) p

/-- Consecutive pairing implies that a retained corner in the closed interval
of a side on its support is one of that side's endpoints. -/
def clearCorners {n k : ℕ} (c : Trace n k) : Prop :=
  ∀ i v, (c.support i).on (c.point v) → c.covers i (c.point v) → endpoint i v

/-- At a crossing omitted from the cycle, the two supporting lines may not
both cover the crossing by a selected closed interval. -/
def clearOmissions {n k : ℕ} (c : Trace n k) : Prop :=
  ∀ i j p, c.support i ≠ c.support j → (c.support i).on p → (c.support j).on p →
    (∀ v, c.point v ≠ p) → ¬ (c.covers i p ∧ c.covers j p)

/-- The local tests at retained and omitted intersections imply geometric
simplicity for a cycle of any size, including disjointness of closed sides. -/
def drawing {n k : ℕ} (c : Trace n k) (corners : c.clearCorners)
    (omissions : c.clearOmissions) : PlaneDrawing n k where
  vertex := c.point
  family := c.lines
  label := c.label
  length_ge := c.atLeastThree
  verticesDistinct := c.distinct
  turns := c.turns
  starts := c.starts
  finishes := c.finishes
  simple := by
    intro i j hn s hs t ht eq
    let p := mix (c.point i) (c.point (nextIndex i)) s
    have oni : (c.support i).on p := mix_on (c.starts i) (c.finishes i) s
    have onj : (c.support j).on p := by
      dsimp only [p]; rw [eq]; exact mix_on (c.starts j) (c.finishes j) t
    have bi : c.covers i p := mix_bounds _ _ _ hs
    have bj : c.covers j p := by
      dsimp only [p]; rw [eq]; exact mix_bounds _ _ _ ht
    by_cases same : c.support i = c.support j
    · have bj' : inBounds (c.support i) (c.point j) (c.point (nextIndex j)) p := by
        rw [same]; exact bj
      rcases endpoint_in_overlap bi bj' with h | h | h | h
      · exact no_common_endpoint hn (corners i j (same ▸ c.starts j) h) (Or.inl rfl)
      · exact no_common_endpoint hn (corners i _ (same ▸ c.finishes j) h) (Or.inr rfl)
      · rw [same] at h
        exact no_common_endpoint hn (Or.inl rfl) (corners j i (same ▸ c.starts i) h)
      · rw [same] at h
        exact no_common_endpoint hn (Or.inr rfl) (corners j _ (same ▸ c.finishes i) h)
    · by_cases unused : ∀ v, c.point v ≠ p
      · exact omissions i j p same oni onj unused ⟨bi, bj⟩
      · push Not at unused
        obtain ⟨v, hv⟩ := unused
        exact no_common_endpoint hn (corners i v (hv ▸ oni) (hv ▸ bi))
          (corners j v (hv ▸ onj) (hv ▸ bj))

end Trace
/-- A side joining consecutive retained corners has the required local
clearance, provided no other retained corner lies in its open interval. -/
theorem Trace.clearCorners_of_consecutive {n k : ℕ} (c : Trace n k)
    (consecutive : ∀ i v, (c.support i).on (c.point v) → ¬ endpoint i v →
      coord (c.support i) (c.point v) ∉ Set.Ioo
        (min (coord (c.support i) (c.point i)) (coord (c.support i) (c.point (nextIndex i))))
        (max (coord (c.support i) (c.point i)) (coord (c.support i) (c.point (nextIndex i))))) :
    c.clearCorners := by
  intro i v onLine covered
  by_contra missed
  have left : coord (c.support i) (c.point v) ≠ coord (c.support i) (c.point i) :=
    fun eq => missed (Or.inl (c.distinct (coord_injective onLine (c.starts i) eq)))
  have right : coord (c.support i) (c.point v) ≠ coord (c.support i) (c.point (nextIndex i)) :=
    fun eq => missed (Or.inr (c.distinct (coord_injective onLine (c.finishes i) eq)))
  apply consecutive i v onLine missed
  rcases le_total (coord (c.support i) (c.point i)) (coord (c.support i) (c.point (nextIndex i))) with h | h
  · simpa only [Set.mem_Ioo, min_eq_left h, max_eq_right h] using
      And.intro (lt_of_le_of_ne (by simpa only [min_eq_left h] using covered.1) left.symm)
        (lt_of_le_of_ne (by simpa only [max_eq_right h] using covered.2) right)
  · simpa only [Set.mem_Ioo, min_eq_right h, max_eq_left h] using
      And.intro (lt_of_le_of_ne (by simpa only [min_eq_right h] using covered.1) right.symm)
        (lt_of_le_of_ne (by simpa only [max_eq_left h] using covered.2) left)

def fourVertices : Fin 4 → ℝ × ℝ := ![(-3,0),(-1,0),(-3,-2),(-5,-6)]
def fourLines (i : Fin 4) : PlaneLine := .graph (i.val : ℝ) ((i.val : ℝ)^2)

def fourDrawing : PlaneDrawing 4 4 where
  vertex := fourVertices
  family := fourLines
  label := id
  length_ge := by decide
  verticesDistinct := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [fourVertices, Prod.mk.injEq] at *
  turns := by
    intro i
    fin_cases i <;> norm_num [fourLines, nextIndex]
  starts := by
    intro i
    fin_cases i <;> norm_num [fourLines, fourVertices, PlaneLine.on]
  finishes := by
    intro i
    fin_cases i <;> norm_num [fourLines, fourVertices, nextIndex, PlaneLine.on]
  simple := by
    intro i j hn s hs t ht eq
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    fin_cases i <;> fin_cases j <;> try { norm_num [neighbor] at hn; done }
    all_goals norm_num [nextIndex, fourVertices, mix] at hx hy
    all_goals linarith [hs.1, hs.2, ht.1, ht.2]

theorem greatest_of_witness {n : ℕ} (hn : Even n)
    (drawing : Nonempty (PlaneDrawing n (n*(n-2)/2))) :
    IsGreatest (possible n) (n*(n-2)/2) := by
  refine ⟨drawing, ?_⟩
  rintro k ⟨c⟩
  exact upper_even hn c

theorem maximum_at_four : IsGreatest (possible 4) 4 :=
  greatest_of_witness (by decide) ⟨fourDrawing⟩

/-- Arithmetic closure used after proving the two geometric replacements. -/
theorem even_induction {P Q : ℕ → Prop} (base : P 4)
    (step4 : ∀ n, P n → P (n+4)) (toResult : ∀ n, P n → Q n)
    (finish : ∀ n, P n → Q (n+2)) (n : ℕ) (hn : 4 ≤ n) (he : Even n) : Q n := by
  have progression (j : ℕ) : P (4+4*j) := by
    induction j with
    | zero => simpa using base
    | succ j ih => simpa [Nat.mul_succ, Nat.add_assoc] using step4 _ ih
  obtain ⟨m,hm⟩ := he
  have alt : n = 4+4*((n-4)/4) ∨ n = (4+4*((n-4)/4))+2 := by omega
  rcases alt with h | h
  · exact (congrArg Q h).mpr (toResult _ (progression _))
  · exact (congrArg Q h).mpr (finish _ (progression _))

end EvenOrderGeometry
