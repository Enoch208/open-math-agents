import OMAStatements.S_even_order_simple_polygon_line_maximum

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

/-! A finite connected graph made of paired intervals is a simple polygon if
each retained crossing is an endpoint of its incident intervals and no omitted
crossing lies in intervals on both supports. -/

namespace EvenOrderGeometry

open OMA.S_even_order_simple_polygon_line_maximum

theorem cycle_enumeration {V : Type} [Fintype V] (G : SimpleGraph V) (root : V)
    (degree : ∀ v, (G.neighborSet v).ncard = 2)
    (connected : ∀ u v, G.Reachable u v) :
    ∃ k : ℕ, k = Fintype.card V ∧ 3 ≤ k ∧
      ∃ order : Fin k ≃ V, ∀ i, G.Adj (order i) (order (nextIndex i)) := by
  classical
  have cycles : G.IsCycles := fun {v} _ => degree v
  let c := G.connectedComponentMk root
  have memc (x : V) : x ∈ c.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff ..).mpr
      (SimpleGraph.ConnectedComponent.eq.mpr (connected x root))
  have has : (G.neighborSet root).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide)
  obtain ⟨p, hp, pts⟩ := cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (memc root) has
  have hk : 3 ≤ p.length := hp.three_le_length
  let vertex := fun i : Fin p.length => p.getVert i.val
  have inject : Function.Injective vertex := by
    intro i j h
    apply Fin.ext
    apply hp.getVert_injOn' _ _ h
    · change i.val ≤ p.length - 1
      have hi := i.isLt
      omega
    · change j.val ≤ p.length - 1
      have hj := j.isLt
      omega
  have surject : Function.Surjective vertex := by
    intro x
    have hx : x ∈ p.support := p.mem_verts_toSubgraph.mp (pts ▸ memc x)
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hx
    have hle : j ≤ p.length := by rw [p.length_support] at hj; omega
    have hit : p.getVert j = x := (p.getVert_eq_support_getElem hle).trans eq
    by_cases inside : j < p.length
    · exact ⟨⟨j,inside⟩,hit⟩
    · have last : j = p.length := by omega
      rw [last, p.getVert_length] at hit
      exact ⟨⟨0, by omega⟩,p.getVert_zero.trans hit⟩
  let order := Equiv.ofBijective vertex ⟨inject,surject⟩
  refine ⟨p.length, by simpa using Fintype.card_congr order, hk, order, ?_⟩
  intro i
  change G.Adj (p.getVert i.val) (p.getVert ((i.val+1)%p.length))
  have edge := p.adj_getVert_succ i.isLt
  by_cases hi : i.val+1 < p.length
  · simpa only [Nat.mod_eq_of_lt hi] using edge
  · have eq : i.val+1=p.length := by have h := i.isLt; omega
    simpa only [eq, Nat.mod_self, p.getVert_zero, p.getVert_length] using edge

theorem next_twice_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : i ≠ nextIndex (nextIndex i) := by
  intro h
  have eq := congrArg Fin.val h
  change i.val = ((i.val+1)%k+1)%k at eq
  have base := i.isLt
  by_cases h1 : i.val+1 < k
  · rw [Nat.mod_eq_of_lt h1] at eq
    by_cases h2 : i.val+1+1 < k
    · rw [Nat.mod_eq_of_lt h2] at eq; omega
    · have h3 : i.val+1+1=k := by omega
      rw [h3, Nat.mod_self] at eq; omega
  · have h2 : i.val+1=k := by omega
    rw [h2, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < k)] at eq; omega

/-- Local geometric data attached to paired intervals. The graph need not come
with an enumeration or an orientation of its cycle. -/
structure PairedArrangement (n : ℕ) (V : Type) where
  graph : SimpleGraph V
  pos : V → ℝ × ℝ
  injective : Function.Injective pos
  lines : Fin n → PlaneLine
  label : V → V → Fin n
  degree : ∀ x, (graph.neighborSet x).ncard = 2
  connected : ∀ x y, graph.Reachable x y
  ends : ∀ {x y}, graph.Adj x y → (lines (label x y)).on (pos x) ∧ (lines (label x y)).on (pos y)
  turns : ∀ {a b c}, graph.Adj a b → graph.Adj b c → a ≠ c → lines (label a b) ≠ lines (label b c)
  consecutive : ∀ {a b}, graph.Adj a b → ∀ v, (lines (label a b)).on (pos v) →
    inBounds (lines (label a b)) (pos a) (pos b) (pos v) → v = a ∨ v = b
  omitted : ∀ {a b c d}, graph.Adj a b → graph.Adj c d →
    lines (label a b) ≠ lines (label c d) → ∀ p, (lines (label a b)).on p →
    (lines (label c d)).on p → (∀ v, pos v ≠ p) →
    ¬(inBounds (lines (label a b)) (pos a) (pos b) p ∧ inBounds (lines (label c d)) (pos c) (pos d) p)

theorem PairedArrangement.realize {n : ℕ} {V : Type} [Fintype V] (c : PairedArrangement n V)
    (root : V) : Nonempty (PlaneDrawing n (Fintype.card V)) := by
  obtain ⟨k,hcard,hk,f,hf⟩ := cycle_enumeration c.graph root c.degree c.connected
  let t : Trace n k := {
    point := c.pos ∘ f
    lines := c.lines
    label := fun i => c.label (f i) (f (nextIndex i))
    atLeastThree := hk
    distinct := c.injective.comp f.injective
    turns := fun i => c.turns (hf i) (hf (nextIndex i)) (f.injective.ne (next_twice_ne hk i))
    starts := fun i => (c.ends (hf i)).1
    finishes := fun i => (c.ends (hf i)).2
  }
  have retained : t.clearCorners := by
    intro i v onv bounds
    rcases c.consecutive (hf i) (f v) onv bounds with h | h
    · exact Or.inl (f.injective h)
    · exact Or.inr (f.injective h)
  have missing : t.clearOmissions := by
    intro i j p diff oni onj absent
    apply c.omitted (hf i) (hf j) diff p oni onj
    intro v
    obtain ⟨u,rfl⟩ := f.surjective v
    exact absent u
  exact hcard ▸ (show Nonempty (PlaneDrawing n k) from ⟨t.drawing retained missing⟩)

end EvenOrderGeometry

/-! The number of retained line crossings after omitting a perfect matching. -/
namespace LineReplacement

def retained {n : ℕ} (mate : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ p.2 ≠ mate p.1

theorem retained_card {n : ℕ} (mate : Fin n → Fin n) (inv : Function.Involutive mate)
    (diff : ∀ i, mate i ≠ i) : (retained mate).card = n*(n-2)/2 := by
  classical
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2 ∧ p.2 ≠ mate p.1
  let edges := retained mate
  have swapNot {i j : Fin n} (h : j ≠ mate i) : i ≠ mate j := by
    intro eq; apply h; rw [eq, inv]
  have directed : D = Finset.univ.biUnion
      (fun i : Fin n => ((Finset.univ.erase i).erase (mate i)).image (Prod.mk i)) := by
    ext ⟨i,j⟩
    simp [D, ne_comm]
    tauto
  have dc : D.card = n*(n-2) := by
    rw [directed,Finset.card_biUnion]
    · have rowCard (i : Fin n) :
          (((Finset.univ.erase i).erase (mate i)).image (Prod.mk i)).card = n-2 := by
        rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨diff i,Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
        omega
      simp [rowCard]
    · intro i _ j _ ne
      apply Finset.disjoint_left.mpr
      rintro p hp hq
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y,_,eq⟩ := Finset.mem_image.mp hq
      exact ne (congrArg Prod.fst eq).symm
  have union : D = edges ∪ edges.image Prod.swap := by
    ext ⟨i,j⟩
    constructor
    · intro h
      have hh : i ≠ j ∧ j ≠ mate i := (Finset.mem_filter.mp h).2
      rcases lt_or_gt_of_ne hh.1 with lt | gt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,hh.2⟩)
      · apply Finset.mem_union_right _
        exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt,swapNot hh.2⟩,rfl⟩
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · have hh := (Finset.mem_filter.mp h).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne_of_lt hh.1,hh.2⟩
      · obtain ⟨⟨u,v⟩,hv,eq⟩ := Finset.mem_image.mp h
        have hh := (Finset.mem_filter.mp hv).2
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne_of_gt hh.1,swapNot hh.2⟩
  have disjoint : Disjoint edges (edges.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hs ht
    have hi : i < j := (Finset.mem_filter.mp hs).2.1
    obtain ⟨⟨u,v⟩,hv,eq⟩ := Finset.mem_image.mp ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (lt_asymm hi (Finset.mem_filter.mp hv).2.1)
  rw [union,Finset.card_union_of_disjoint disjoint,Finset.card_image_of_injective _ Prod.swap_injective] at dc
  change edges.card = _
  omega

/-- Partner in the consecutive pairing of a row of even length. -/
def adjacentIndex {m : ℕ} (i : Fin (2*m)) : Fin (2*m) :=
  if parity : i.val%2 = 0 then ⟨i.val+1,by have hi := i.isLt; omega⟩
  else ⟨i.val-1,by have hi := i.isLt; omega⟩

theorem adjacentIndex_ne {m : ℕ} (i : Fin (2*m)) : adjacentIndex i ≠ i := by
  intro he
  have h := congrArg Fin.val he
  unfold adjacentIndex at h
  split at h <;> dsimp at h <;> omega

theorem adjacentIndex_involutive {m : ℕ} :
    Function.Involutive (adjacentIndex (m:=m)) := by
  intro i
  apply Fin.ext
  unfold adjacentIndex
  split <;> rename_i h
  · have h' : (i.val+1)%2 ≠ 0 := by omega
    simp [h']
  · have h' : (i.val-1)%2 = 0 := by omega
    simp [h']; omega

/-- An entry in a sorted row that lies in a selected closed interval is
one of its two endpoints. This is the retained-corner clearance condition. -/
theorem ordered_interval_endpoints {m : ℕ} (x : Fin (2*m) → ℝ) (hx : StrictMono x)
    (i j : Fin (2*m)) (lo : min (x i) (x (adjacentIndex i)) ≤ x j)
    (hi : x j ≤ max (x i) (x (adjacentIndex i))) :
    j = i ∨ j = adjacentIndex i := by
  by_cases p : i.val%2 = 0
  · have val : (adjacentIndex i).val = i.val+1 := by simp [adjacentIndex,p]
    have ii : i ≤ adjacentIndex i := by change i.val ≤ (adjacentIndex i).val; omega
    rw [min_eq_left (hx.monotone ii)] at lo
    rw [max_eq_right (hx.monotone ii)] at hi
    have a : i.val ≤ j.val := hx.le_iff_le.mp lo
    have b : j.val ≤ (adjacentIndex i).val := hx.le_iff_le.mp hi
    by_cases eq : j.val=i.val
    · exact Or.inl (Fin.ext eq)
    · exact Or.inr (Fin.ext (by omega))
  · have val : (adjacentIndex i).val = i.val-1 := by simp [adjacentIndex,p]
    have ii : adjacentIndex i ≤ i := by change (adjacentIndex i).val ≤ i.val; omega
    rw [min_eq_right (hx.monotone ii)] at lo
    rw [max_eq_left (hx.monotone ii)] at hi
    have a : (adjacentIndex i).val ≤ j.val := hx.le_iff_le.mp lo
    have b : j.val ≤ i.val := hx.le_iff_le.mp hi
    by_cases eq : j.val=i.val
    · exact Or.inl (Fin.ext eq)
    · exact Or.inr (Fin.ext (by omega))

end LineReplacement

/-! Recover the polygon directly from the two paired intervals incident to
each retained intersection. Geometric uniqueness forces the two neighbors to
be different. Only connectivity and local crossing checks are needed. -/

namespace EvenOrderGeometry
open OMA.S_even_order_simple_polygon_line_maximum

structure CrossingIntervals (n : ℕ) (V : Type) where
  pos : V → ℝ × ℝ
  injective : Function.Injective pos
  lines : Fin n → PlaneLine
  side : V → Bool → Fin n
  other : V → Bool → V
  back : V → Bool → Bool
  different : ∀ x, lines (side x false) ≠ lines (side x true)
  incident : ∀ x b, (lines (side x b)).on (pos x)
  nonzero : ∀ x b, other x b ≠ x
  returnVertex : ∀ x b, other (other x b) (back x b) = x
  returnLine : ∀ x b, side (other x b) (back x b) = side x b

namespace CrossingIntervals

theorem end_on {n : ℕ} {V : Type} (c : CrossingIntervals n V) (x : V) (b : Bool) :
    (c.lines (c.side x b)).on (c.pos (c.other x b)) := by
  rw [← c.returnLine x b]; exact c.incident _ _

theorem destinations_differ {n : ℕ} {V : Type} (c : CrossingIntervals n V) (x : V) :
    c.other x false ≠ c.other x true := by
  intro same
  have onBoth := c.end_on x true
  rw [← same] at onBoth
  have eq := intersection_unique (c.different x) (c.incident x false) (c.incident x true)
    (c.end_on x false) onBoth
  exact c.nonzero x false (c.injective eq.symm)

def graph {n : ℕ} {V : Type} (c : CrossingIntervals n V) : SimpleGraph V where
  Adj x y := ∃ b, c.other x b = y
  symm := ⟨by rintro x _ ⟨b,rfl⟩; exact ⟨c.back x b,c.returnVertex x b⟩⟩
  loopless := ⟨by intro x; rintro ⟨b,h⟩; exact c.nonzero x b h⟩

theorem degree_two {n : ℕ} {V : Type} (c : CrossingIntervals n V) (x : V) :
    (c.graph.neighborSet x).ncard = 2 := by
  have eq : c.graph.neighborSet x = {c.other x false,c.other x true} := by
    ext y
    change (∃ b, c.other x b = y) ↔ (y = c.other x false ∨ y = c.other x true)
    constructor
    · rintro ⟨b,rfl⟩
      cases b <;> simp
    · rintro (rfl | rfl)
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  rw [eq, Set.ncard_pair (c.destinations_differ x)]

noncomputable def edgeLine {n : ℕ} {V : Type} (c : CrossingIntervals n V) (x y : V) : Fin n := by
  classical
  exact if c.other x false = y then c.side x false else c.side x true

theorem edgeLine_to {n : ℕ} {V : Type} (c : CrossingIntervals n V) (x : V) (b : Bool) :
    c.edgeLine x (c.other x b) = c.side x b := by
  classical
  cases b <;> simp [edgeLine,c.destinations_differ x]

/-- The whole connected set of retained crossings is the vertex set of one
simple geometric polygon. The graph orientation and the order of its boundary
are obtained by the theorem. -/
theorem realize {n : ℕ} {V : Type} [Fintype V] (c : CrossingIntervals n V) (root : V)
    (connected : ∀ x y, Relation.ReflTransGen (fun a b => ∃ s, c.other a s = b) x y)
    (clear : ∀ x b v, (c.lines (c.side x b)).on (c.pos v) →
      inBounds (c.lines (c.side x b)) (c.pos x) (c.pos (c.other x b)) (c.pos v) →
      v = x ∨ v = c.other x b)
    (missing : ∀ x b y d, c.lines (c.side x b) ≠ c.lines (c.side y d) →
      ∀ p, (c.lines (c.side x b)).on p → (c.lines (c.side y d)).on p →
      (∀ v, c.pos v ≠ p) →
      ¬(inBounds (c.lines (c.side x b)) (c.pos x) (c.pos (c.other x b)) p ∧
        inBounds (c.lines (c.side y d)) (c.pos y) (c.pos (c.other y d)) p)) :
    Nonempty (PlaneDrawing n (Fintype.card V)) := by
  apply PairedArrangement.realize (c:={
    graph := c.graph
    pos := c.pos
    injective := c.injective
    lines := c.lines
    label := c.edgeLine
    degree := c.degree_two
    connected := fun x y => (c.graph.reachable_iff_reflTransGen x y).mpr (connected x y)
    ends := ?_
    turns := ?_
    consecutive := ?_
    omitted := ?_
  }) root
  · rintro x _ ⟨b,rfl⟩
    rw [c.edgeLine_to]
    exact ⟨c.incident x b,c.end_on x b⟩
  · rintro x _ _ ⟨b,rfl⟩ ⟨d,rfl⟩ distinct
    rw [c.edgeLine_to,c.edgeLine_to,← c.returnLine x b]
    have notSame : c.back x b ≠ d := by
      rintro rfl
      exact distinct (c.returnVertex x b).symm
    have diff := c.different (c.other x b)
    cases h : c.back x b <;> cases d
    · exact (notSame h).elim
    · exact diff
    · exact diff.symm
    · exact (notSame h).elim
  · rintro x _ ⟨b,rfl⟩
    rw [c.edgeLine_to]
    exact clear x b
  · rintro x _ y _ ⟨b,rfl⟩ ⟨d,rfl⟩
    rw [c.edgeLine_to,c.edgeLine_to]
    exact missing x b y d

end CrossingIntervals
/-- For a support, the row enumerates exactly the retained corners lying on
it, in increasing affine coordinate. Each retained corner lies on exactly
its two displayed supports. -/
structure SortedRows (n : ℕ) (V : Type) where
  pos : V → ℝ × ℝ
  injective : Function.Injective pos
  lines : Fin n → PlaneLine
  side : V → Bool → Fin n
  different : ∀ x, lines (side x false) ≠ lines (side x true)
  incidence : ∀ x i, (lines i).on (pos x) ↔ side x false = i ∨ side x true = i
  half : Fin n → ℕ
  row : ∀ i, Fin (2*half i) ≃ {v : V // (lines i).on (pos v)}
  increasing : ∀ i, StrictMono fun j : Fin (2*half i) => coord (lines i) (pos ((row i j).val))

namespace SortedRows

open LineReplacement

theorem on_side {n : ℕ} {V : Type} (c : SortedRows n V) (v : V) (b : Bool) :
    (c.lines (c.side v b)).on (c.pos v) := by
  apply (c.incidence ..).mpr; cases b <;> simp

def pairOn {n : ℕ} {V : Type} (c : SortedRows n V) (i : Fin n)
    (v : {v : V // (c.lines i).on (c.pos v)}) : {v : V // (c.lines i).on (c.pos v)} :=
  c.row i (adjacentIndex ((c.row i).symm v))

theorem pairOn_involutive {n : ℕ} {V : Type} (c : SortedRows n V) (i : Fin n) :
    Function.Involutive (c.pairOn i) := by
  intro v
  simp only [pairOn, Equiv.symm_apply_apply]
  rw [adjacentIndex_involutive ((c.row i).symm v),Equiv.apply_symm_apply]

theorem pairOn_ne {n : ℕ} {V : Type} (c : SortedRows n V) (i : Fin n)
    (v : {v : V // (c.lines i).on (c.pos v)}) : c.pairOn i v ≠ v := by
  intro h
  have eq := congrArg (c.row i).symm h
  exact adjacentIndex_ne _ (by simpa only [pairOn,Equiv.symm_apply_apply] using eq)

noncomputable def port {n : ℕ} {V : Type} (c : SortedRows n V) (v : V) (i : Fin n) : Bool := by
  classical
  exact if c.side v false = i then false else true

theorem port_spec {n : ℕ} {V : Type} (c : SortedRows n V) (v : V) (i : Fin n)
    (h : (c.lines i).on (c.pos v)) : c.side v (c.port v i) = i := by
  classical
  have either := (c.incidence v i).mp h
  by_cases same : c.side v false = i <;> simp [port,same,either.resolve_left] at *

def along {n : ℕ} {V : Type} (c : SortedRows n V) (x : V) (b : Bool) :
    {v : V // (c.lines (c.side x b)).on (c.pos v)} :=
  c.pairOn (c.side x b) ⟨x,c.on_side x b⟩

theorem reverse_along {n : ℕ} {V : Type} (c : SortedRows n V) (x y : V) (b d : Bool)
    (same : c.side y d = c.side x b) (fwd : (c.along x b).val = y) :
    (c.along y d).val = x := by
  have aux {i j : Fin n} (hij : j=i) (hx : (c.lines i).on (c.pos x))
      (hy : (c.lines j).on (c.pos y)) (hey : (c.pairOn i ⟨x,hx⟩).val = y) :
      (c.pairOn j ⟨y,hy⟩).val = x := by
    subst j
    have liftEq : (⟨y,hy⟩ : {v : V // (c.lines i).on (c.pos v)}) = c.pairOn i ⟨x,hx⟩ :=
      Subtype.ext hey.symm
    rw [liftEq,c.pairOn_involutive]
  exact aux same (c.on_side x b) (c.on_side y d) fwd

noncomputable def intervals {n : ℕ} {V : Type} (c : SortedRows n V) : CrossingIntervals n V where
  pos := c.pos
  injective := c.injective
  lines := c.lines
  side := c.side
  other := fun x b => (c.along x b).val
  back := fun x b => c.port (c.along x b).val (c.side x b)
  different := c.different
  incident := c.on_side
  nonzero := fun _ _ h => c.pairOn_ne _ _ (Subtype.ext h)
  returnVertex := fun x b =>
    c.reverse_along _ _ _ _ (c.port_spec _ _ (c.along x b).property) rfl
  returnLine := fun x b => c.port_spec _ _ (c.along x b).property

theorem clear {n : ℕ} {V : Type} (c : SortedRows n V) (x : V) (b : Bool) (v : V)
    (on : (c.lines (c.side x b)).on (c.pos v))
    (bounds : inBounds (c.lines (c.side x b)) (c.pos x) (c.pos (c.along x b).val) (c.pos v)) :
    v = x ∨ v = (c.along x b).val := by
  let i := c.side x b
  let x' : {v : V // (c.lines i).on (c.pos v)} := ⟨x,c.on_side x b⟩
  let v' : {v : V // (c.lines i).on (c.pos v)} := ⟨v,on⟩
  let ix := (c.row i).symm x'
  let iv := (c.row i).symm v'
  have fx : c.row i ix = x' := (c.row i).apply_symm_apply _
  have fv : c.row i iv = v' := (c.row i).apply_symm_apply _
  have hcoord := ordered_interval_endpoints _ (c.increasing i) ix iv
  have hpos : c.row i (adjacentIndex ix) = c.along x b := rfl
  have h := hcoord (by simpa only [fx,fv,hpos] using bounds.1)
                   (by simpa only [fx,fv,hpos] using bounds.2)
  rcases h with h | h
  · exact Or.inl (congrArg Subtype.val (fv.symm.trans ((congrArg (c.row i) h).trans fx)))
  · exact Or.inr (congrArg Subtype.val (fv.symm.trans ((congrArg (c.row i) h).trans hpos)))

def connected {n : ℕ} {V : Type} (c : SortedRows n V) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun v w => ∃ b, (c.along v b).val = w) x y

def safeOmissions {n : ℕ} {V : Type} (c : SortedRows n V) : Prop :=
  ∀ x b y d, c.lines (c.side x b) ≠ c.lines (c.side y d) →
  ∀ p, (c.lines (c.side x b)).on p → (c.lines (c.side y d)).on p →
  (∀ v, c.pos v ≠ p) →
  ¬(inBounds (c.lines (c.side x b)) (c.pos x) (c.pos (c.along x b).val) p ∧
    inBounds (c.lines (c.side y d)) (c.pos y) (c.pos (c.along y d).val) p)

theorem polygon {n : ℕ} {V : Type} [Fintype V] (c : SortedRows n V) (v : V)
    (hc : c.connected) (ho : c.safeOmissions) :
    Nonempty (PlaneDrawing n (Fintype.card V)) :=
  c.intervals.realize v hc c.clear ho

end SortedRows

end EvenOrderGeometry

/-! A geometric realization of the paired, retained intersections in an even
arrangement attains the exact optimum. This theorem accepts a finite arrangement
certificate. Existence of such certificates for all even orders is a separate
geometric construction. -/

namespace EvenOrderGeometry
open OMA.S_even_order_simple_polygon_line_maximum

structure MatchedConfiguration (n : ℕ) where
  mate : Fin n → Fin n
  involutive : Function.Involutive mate
  fixedPointFree : ∀ i, mate i ≠ i
  intervals : PairedArrangement n ↥(LineReplacement.retained mate)

theorem MatchedConfiguration.maximum {n : ℕ} (c : MatchedConfiguration n)
    (hn : 4 ≤ n) (he : Even n) : IsGreatest (possible n) (n*(n-2)/2) := by
  have count : Fintype.card ↥(LineReplacement.retained c.mate) = n*(n-2)/2 := by
    simpa using LineReplacement.retained_card c.mate c.involutive c.fixedPointFree
  have enough : 0 < Fintype.card ↥(LineReplacement.retained c.mate) := by
    rw [count]
    have prod : 4*2 ≤ n*(n-2) := Nat.mul_le_mul hn (by omega)
    omega
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp enough
  have existsDrawing := c.intervals.realize root
  rw [count] at existsDrawing
  exact greatest_of_witness he existsDrawing


/-- The proof requires only the connectedness of the consecutive pairing and
the single-line occupancy test at omitted crossings, once the rows enumerate
the geometric crossings in order. -/
theorem maximum_from_sorted_rows {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (mate : Fin n → Fin n) (inv : Function.Involutive mate)
    (free : ∀ i, mate i ≠ i) (rows : SortedRows n ↥(LineReplacement.retained mate))
    (connected : rows.connected) (safe : rows.safeOmissions) :
    IsGreatest (possible n) (n*(n-2)/2) := by
  have count : Fintype.card ↥(LineReplacement.retained mate) = n*(n-2)/2 := by
    simpa using LineReplacement.retained_card mate inv free
  have enough : 0 < Fintype.card ↥(LineReplacement.retained mate) := by
    rw [count]
    have prod : 4*2 ≤ n*(n-2) := Nat.mul_le_mul hn (by omega)
    omega
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp enough
  have existsDrawing := rows.polygon root connected safe
  rw [count] at existsDrawing
  exact greatest_of_witness he existsDrawing

end EvenOrderGeometry

/-! A general-position arrangement in the real plane supplies its own
ordered rows. The two-label representation of each retained point makes the
rank and omission tests independent of a supplied geometric polygon. -/

namespace EvenOrderGeometry
open OMA.S_even_order_simple_polygon_line_maximum
open LineReplacement

structure GeneralPosition (n : ℕ) where
  lines : Fin n → PlaneLine
  distinctLines : Function.Injective lines
  meet : Fin n → Fin n → ℝ × ℝ
  swap : ∀ i j, meet i j = meet j i
  exactLines : ∀ {i j}, i ≠ j → ∀ k, (lines k).on (meet i j) ↔ k = i ∨ k = j

namespace GeneralPosition

variable {n : ℕ} (A : GeneralPosition n)

theorem incidenceLeft {i j : Fin n} (d : i ≠ j) : (A.lines i).on (A.meet i j) :=
  (A.exactLines d i).mpr (Or.inl rfl)

theorem incidenceRight {i j : Fin n} (d : i ≠ j) : (A.lines j).on (A.meet i j) :=
  (A.exactLines d j).mpr (Or.inr rfl)

abbrev Corner (m : Fin n → Fin n) := ↥(retained m)

def pos {m : Fin n → Fin n} (v : Corner m) : ℝ × ℝ := A.meet v.val.1 v.val.2

def side {m : Fin n → Fin n} (v : Corner m) (b : Bool) : Fin n :=
  if b then v.val.2 else v.val.1

theorem mem_corner {m : Fin n → Fin n} (v : Corner m) :
    v.val.1 < v.val.2 ∧ v.val.2 ≠ m v.val.1 := (Finset.mem_filter.mp v.property).2

theorem on_iff {m : Fin n → Fin n} (v : Corner m) (i : Fin n) :
    (A.lines i).on (A.pos v) ↔ side v false = i ∨ side v true = i := by
  simpa only [pos,side,Bool.false_eq_true,if_false,if_true,eq_comm] using
    A.exactLines (ne_of_lt (mem_corner v).1) i

theorem pos_injective (m : Fin n → Fin n) : Function.Injective (A.pos (m:=m)) := by
  intro v w eq
  have h₁ : (A.lines v.val.1).on (A.pos w) := eq ▸ A.incidenceLeft (ne_of_lt (mem_corner v).1)
  have h₂ : (A.lines v.val.2).on (A.pos w) := eq ▸ A.incidenceRight (ne_of_lt (mem_corner v).1)
  obtain a | a := (A.exactLines (ne_of_lt (mem_corner w).1) _).mp h₁ <;>
    obtain b | b := (A.exactLines (ne_of_lt (mem_corner w).1) _).mp h₂
  · exact ((ne_of_lt (mem_corner v).1) (a.trans b.symm)).elim
  · exact Subtype.ext (Prod.ext a b)
  · have order := (mem_corner v).1
    rw [a,b] at order
    exact (lt_asymm order (mem_corner w).1).elim
  · exact ((ne_of_lt (mem_corner v).1) (a.trans b.symm)).elim

def partners (m : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).erase (m i)

theorem mem_partners {m : Fin n → Fin n} {i j : Fin n} :
    j ∈ partners m i ↔ j ≠ i ∧ j ≠ m i := by simp [partners,and_comm]

theorem partners_card {m : Fin n → Fin n} (free : ∀ i, m i ≠ i) (i : Fin n) :
    (partners m i).card = n-2 := by
  rw [partners,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨free i,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp
  omega

def atPair {m : Fin n → Fin n} (inv : Function.Involutive m) (i : Fin n)
    (j : ↥(partners m i)) : Corner m :=
  if h : i < j.val then
    ⟨(i,j.val),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,(mem_partners.mp j.property).2⟩⟩
  else
    ⟨(j.val,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (le_of_not_gt h) (mem_partners.mp j.property).1,by
        intro e
        apply (mem_partners.mp j.property).2
        change i = m j.val at e
        exact (inv j.val).symm.trans (congrArg m e.symm)⟩⟩

@[simp] theorem pos_atPair {m : Fin n → Fin n} (inv : Function.Involutive m)
    (i : Fin n) (j : ↥(partners m i)) : A.pos (atPair inv i j) = A.meet i j.val := by
  unfold atPair
  split
  · rfl
  · exact A.swap _ _

theorem row_bijective {m : Fin n → Fin n} (inv : Function.Involutive m) (i : Fin n) :
    Function.Bijective (fun j : ↥(partners m i) =>
      (⟨atPair inv i j,by rw [A.pos_atPair]; exact A.incidenceLeft ((mem_partners.mp j.property).1.symm)⟩ :
        {v : Corner m // (A.lines i).on (A.pos v)})) := by
  constructor
  · intro j k eq
    have v := congrArg (fun p : {v : Corner m // (A.lines i).on (A.pos v)} => A.pos p.val) eq
    simp only [pos_atPair] at v
    have onk := A.incidenceRight ((mem_partners.mp k.property).1.symm)
    rw [← v] at onk
    have same := (A.exactLines ((mem_partners.mp j.property).1.symm) k.val).mp onk
    exact Subtype.ext (same.resolve_left (mem_partners.mp k.property).1).symm
  · rintro ⟨v,hv⟩
    have hv' := (A.exactLines (ne_of_lt (mem_corner v).1) i).mp hv
    rcases hv' with rfl | rfl
    · let j : ↥(partners m v.val.1) := ⟨v.val.2,mem_partners.mpr
        ⟨(ne_of_lt (mem_corner v).1).symm,(mem_corner v).2⟩⟩
      exact ⟨j,Subtype.ext (A.pos_injective m (A.pos_atPair inv _ j))⟩
    · have ne : v.val.1 ≠ m v.val.2 := by
        intro e; apply (mem_corner v).2; rw [e,inv]
      let j : ↥(partners m v.val.2) := ⟨v.val.1,mem_partners.mpr
        ⟨(ne_of_lt (mem_corner v).1),ne⟩⟩
      exact ⟨j,Subtype.ext (A.pos_injective m ((A.pos_atPair inv _ j).trans (A.swap _ _)))⟩

/-- Sort a finite family by an injective real coordinate. -/
theorem sorted_enumeration {V : Type} [Fintype V] (x : V → ℝ)
    (inj : Function.Injective x) {k : ℕ} (card : Fintype.card V = k) :
    ∃ e : Fin k ≃ V, StrictMono fun i => x (e i) := by
  classical
  let S := Finset.univ.image x
  have size : S.card = k := by simpa [S,Finset.card_image_of_injective _ inj] using card
  let toImage (v : V) : ↥S := ⟨x v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  have bij : Function.Bijective toImage := by
    constructor
    · exact fun _ _ h => inj (congrArg Subtype.val h)
    · rintro ⟨t,ht⟩
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨v,rfl⟩
  let e := Equiv.ofBijective toImage bij
  let o := S.orderIsoOfFin size
  refine ⟨o.toEquiv.trans e.symm,?_⟩
  have hx (u : ↥S) : x (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
  intro i j hij
  change x (e.symm (o i)) < x (e.symm (o j))
  rw [hx,hx]; exact o.strictMono hij

open Classical in
noncomputable def sortedRows {m : Fin n → Fin n} (inv : Function.Involutive m)
    (free : ∀ i, m i ≠ i) (he : Even n) : SortedRows n (Corner m) := by
  classical
  let incident (i : Fin n) := {v : Corner m // (A.lines i).on (A.pos v)}
  letI (i : Fin n) : Fintype (incident i) := Fintype.ofFinite _
  have enum (i : Fin n) : ∃ e : Fin (2*((n-2)/2)) ≃ incident i,
      StrictMono fun j => coord (A.lines i) (A.pos (e j).val) := by
    apply sorted_enumeration (fun v : incident i => coord (A.lines i) (A.pos v.val))
    · intro u v eq
      exact Subtype.ext (A.pos_injective m (coord_injective u.property v.property eq))
    · let eqv := Equiv.ofBijective _ (A.row_bijective inv i)
      have hc := Fintype.card_congr eqv
      change Fintype.card (incident i) = _
      rw [← hc,Fintype.card_coe,partners_card free]
      obtain ⟨k,hk⟩ := he
      omega
  exact {
    pos := A.pos
    injective := A.pos_injective m
    lines := A.lines
    side := side
    different := fun v => fun h => (ne_of_lt (mem_corner v).1) (A.distinctLines h)
    incidence := A.on_iff
    half := fun _ => (n-2)/2
    row := fun i => (enum i).choose
    increasing := fun i => (enum i).choose_spec
  }

end GeneralPosition
end EvenOrderGeometry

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

/-! An oriented pair of distinct, unmatched supporting lines represents a
retained crossing. Flipping a pair changes its representation. A move along a
support exchanges the two crossings with the same half-rank in that row. The
labels need no linear order, so this graph can follow a replacement directly. -/

namespace EvenOrderGeometry

structure LineMatching (L : Type) where
  mate : L → L
  inv : Function.Involutive mate
  free : ∀ i, mate i ≠ i

namespace LineMatching

variable {L : Type} (m : LineMatching L)

abbrev Others (i : L) := {j : L // j ≠ i ∧ j ≠ m.mate i}
abbrev Dart := {p : L × L // p.1 ≠ p.2 ∧ p.2 ≠ m.mate p.1}

def flip (x : m.Dart) : m.Dart := ⟨(x.val.2,x.val.1),x.property.1.symm,by
  intro e; exact x.property.2 ((m.inv x.val.2).symm.trans (congrArg m.mate e.symm))⟩

noncomputable def rowRank [Fintype L] (coords : L → L → ℝ) (i j : L) : ℕ := by
  classical
  exact beforeCount (fun k : m.Others i => coords i k.val) (coords i j)

def move [Fintype L] (coords : L → L → ℝ) (x y : m.Dart) : Prop :=
  y = m.flip x ∨ (x.val.1=y.val.1 ∧ x.val.2≠y.val.2 ∧
    m.rowRank coords x.val.1 x.val.2/2 = m.rowRank coords y.val.1 y.val.2/2)

def safe [Fintype L] (coords : L → L → ℝ) := ∀ i,
  ¬(m.rowRank coords i (m.mate i)%2=1 ∧ m.rowRank coords (m.mate i) i%2=1)

def transport {K : Type} (label : L ≃ K) : LineMatching K where
  mate := fun i => label (m.mate (label.symm i))
  inv := by
    intro i
    simp only [Equiv.symm_apply_apply]
    rw [m.inv,Equiv.apply_symm_apply]
  free := by
    intro i eq
    have h := congrArg label.symm eq
    exact m.free _ (by simpa using h)

@[simp] theorem transport_apply {K : Type} (label : L ≃ K) (i : L) :
    (m.transport label).mate (label i) = label (m.mate i) := by simp [transport]

open OMA.S_even_order_simple_polygon_line_maximum
open GeneralPosition

def toCorner {n : ℕ} (label : L ≃ Fin n) (x : m.Dart) : Corner (m.transport label).mate :=
  atPair (m.transport label).inv (label x.val.1)
    ⟨label x.val.2,mem_partners.mpr ⟨label.injective.ne x.property.1.symm,by
      rw [m.transport_apply]; exact label.injective.ne x.property.2⟩⟩

theorem toCorner_pos {n : ℕ} (A : GeneralPosition n) (label : L ≃ Fin n) (x : m.Dart) :
    A.pos (m.toCorner label x) = A.meet (label x.val.1) (label x.val.2) := A.pos_atPair .. 

theorem toCorner_surjective {n : ℕ} (A : GeneralPosition n) (label : L ≃ Fin n) :
    Function.Surjective (m.toCorner label) := by
  intro v
  let i := label.symm v.val.1
  let j := label.symm v.val.2
  have h := mem_corner v
  have nei : i ≠ j := label.symm.injective.ne (ne_of_lt h.1)
  have nej : j ≠ m.mate i := by
    intro eq; apply h.2
    have h' := congrArg label eq
    simpa only [i,j,Equiv.apply_symm_apply,transport] using h'
  let x : m.Dart := ⟨(i,j),nei,nej⟩
  refine ⟨x,A.pos_injective _ ?_⟩
  rw [m.toCorner_pos]
  change A.meet (label (label.symm _)) (label (label.symm _)) = _
  simp only [Equiv.apply_symm_apply]; rfl

def partnerEquiv {n : ℕ} (label : L ≃ Fin n) (i : L) :
    m.Others i ≃ ↥(partners (m.transport label).mate (label i)) where
  toFun j := ⟨label j.val,mem_partners.mpr ⟨label.injective.ne j.property.1,by
    rw [m.transport_apply]; exact label.injective.ne j.property.2⟩⟩
  invFun q := ⟨label.symm q.val,by
    have h := mem_partners.mp q.property
    rw [m.transport_apply] at h
    constructor
    · intro eq; exact h.1 ((label.apply_symm_apply _).symm.trans (congrArg label eq))
    · intro eq; exact h.2 ((label.apply_symm_apply _).symm.trans (congrArg label eq))⟩
  left_inv j := Subtype.ext (label.symm_apply_apply _)
  right_inv q := Subtype.ext (label.apply_symm_apply _)

theorem geometric_rank {n : ℕ} [Fintype L] (A : GeneralPosition n) (label : L ≃ Fin n)
    (coords : L → L → ℝ)
    (realize : ∀ i j, i ≠ j → coords i j =
      coord (A.lines (label i)) (A.meet (label i) (label j))) (i j : L) (different : i ≠ j) :
    m.rowRank coords i j = A.rank (m.transport label).mate (label i) (A.meet (label i) (label j)) := by
  classical
  let f := fun q : ↥(partners (m.transport label).mate (label i)) =>
    coord (A.lines (label i)) (A.meet (label i) q.val)
  have fn : (fun k : m.Others i => coords i k.val) =
      (fun k => f (m.partnerEquiv label i k)) := by
    funext k; exact realize i k.val k.property.1.symm
  unfold rowRank GeneralPosition.rank
  rw [fn,realize i j different]
  exact beforeCount_reindex (m.partnerEquiv label i) f _

/-- The rank graph on any finite labelling certifies the genuine geometric
maximum. Its connectivity and safety are invariant under relabelling. -/
theorem maximum {n : ℕ} [Fintype L] (hn : 4 ≤ n) (even : Even n)
    (A : GeneralPosition n) (label : L ≃ Fin n) (coords : L → L → ℝ)
    (realize : ∀ i j, i ≠ j → coords i j =
      coord (A.lines (label i)) (A.meet (label i) (label j)))
    (conn : ∀ x y, Relation.ReflTransGen (m.move coords) x y)
    (safe : m.safe coords) : IsGreatest (possible n) (n*(n-2)/2) := by
  let mf := m.transport label
  apply A.maximum_of_ranks mf.inv mf.free hn even
  · intro v w
    obtain ⟨x,rfl⟩ := m.toCorner_surjective A label v
    obtain ⟨y,rfl⟩ := m.toCorner_surjective A label w
    apply Relation.ReflTransGen.lift' (m.toCorner label) _ _ _ (conn x y)
    rintro p q (flipEq|⟨row,ne,rank⟩)
    · subst q
      have same : m.toCorner label p = m.toCorner label (m.flip p) := by
        apply A.pos_injective _
        rw [m.toCorner_pos,m.toCorner_pos]; exact A.swap _ _
      change Relation.ReflTransGen A.selected (m.toCorner label p) (m.toCorner label (m.flip p))
      rw [same]
    · have diffp := label.injective.ne p.property.1
      have diffq := label.injective.ne q.property.1
      have op : (A.lines (label p.val.1)).on (A.pos (m.toCorner label p)) := by
        rw [m.toCorner_pos]; exact A.incidenceLeft diffp
      have oq : (A.lines (label p.val.1)).on (A.pos (m.toCorner label q)) := by
        rw [m.toCorner_pos,row]; exact A.incidenceLeft diffq
      apply Relation.ReflTransGen.single
      refine ⟨?_,label p.val.1,op,oq,?_⟩
      · intro eq
        have same := congrArg A.pos eq
        rw [m.toCorner_pos,m.toCorner_pos] at same
        have other := A.incidenceRight diffq
        rw [←same] at other
        rcases (A.exactLines diffp _).mp other with same|same
        · exact q.property.1 (row.symm.trans (label.injective same).symm)
        · exact ne (label.injective same).symm
      · rw [m.toCorner_pos,m.toCorner_pos]
        rw [m.geometric_rank A label coords realize _ _ p.property.1,
          m.geometric_rank A label coords realize _ _ q.property.1] at rank
        rw [←row] at rank ⊢
        exact rank
  · intro k
    obtain ⟨i,rfl⟩ := label.surjective k
    have h := safe i
    rw [m.geometric_rank A label coords realize _ _ (m.free i).symm,
      m.geometric_rank A label coords realize _ _ (m.free i)] at h
    rw [A.swap (label (m.mate i)) (label i)] at h
    simpa only [mf,m.transport_apply] using h

end LineMatching
end EvenOrderGeometry

/-! Simultaneous realization of the crossing orders in a thin line replacement.
Constant, linear and quadratic coordinates handle unchanged crossings, crossings
between new supports, and crossings on the fixed vertical line, respectively.
The fourth formula is the crossing of a new support with an old transversal. -/

namespace LineReplacement.RowOrders

open Filter Topology

structure Expansion where
  base : ℝ
  first : ℝ
  remainder : ℝ → ℝ
  regular : ContinuousAt remainder 0

def Expansion.value (a : Expansion) (e : ℝ) := a.base + e*a.first + e^2*a.remainder e

def Expansion.before (a b : Expansion) : Prop :=
  a.base < b.base ∨ (a.base = b.base ∧
    (a.first < b.first ∨ (a.first = b.first ∧ a.remainder 0 < b.remainder 0)))

theorem Expansion.ordered {a b : Expansion} (h : a.before b) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), a.value e < b.value e := by
  have lim (p : Expansion) : Tendsto p.value (𝓝 0) (𝓝 p.base) := by
    have hreg := p.regular
    have cont : ContinuousAt p.value 0 := by unfold value; fun_prop
    simpa [value] using cont.tendsto
  have limFirst (p : Expansion) :
      Tendsto (fun e : ℝ => p.first+e*p.remainder e) (𝓝 0) (𝓝 p.first) := by
    have hreg := p.regular
    have cont : ContinuousAt (fun e : ℝ => p.first+e*p.remainder e) 0 := by fun_prop
    simpa using cont.tendsto
  rcases h with h | ⟨z,h | ⟨one,h⟩⟩
  · exact ((lim a).eventually_lt (lim b) h).filter_mono nhdsWithin_le_nhds
  · have cmp := ((limFirst a).eventually_lt (limFirst b) h).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    filter_upwards [cmp,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he pos
    unfold value
    rw [z]
    linarith only [mul_lt_mul_of_pos_left he (show 0 < e from pos)]
  · have cmp := (a.regular.tendsto.eventually_lt b.regular.tendsto h).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    filter_upwards [cmp,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he pos
    unfold value
    rw [z,one]
    linarith only [mul_lt_mul_of_pos_left he (pow_pos (show 0 < e from pos) 2)]

def constX (x : ℝ) : Expansion := ⟨x,0,fun _ => 0,continuousAt_const⟩
def linearX (s : ℝ) : Expansion := ⟨0,s,fun _ => 0,continuousAt_const⟩
def quadraticY (b : ℝ) : Expansion := ⟨0,0,fun _ => b,continuousAt_const⟩

@[simp] theorem value_const (x e : ℝ) : (constX x).value e = x := by simp [constX,Expansion.value]
@[simp] theorem value_linear (s e : ℝ) : (linearX s).value e = e*s := by simp [linearX,Expansion.value]
@[simp] theorem value_quadratic (b e : ℝ) : (quadraticY b).value e = e^2*b := by simp [quadraticY,Expansion.value]

/-- Abscissa where y=m*x+b crosses y=e*a*x+e²*d. -/
noncomputable def transversal (m b a d : ℝ) (hm : m ≠ 0) : Expansion :=
  let x := -b/m
  let y := a*x/m
  ⟨x,y,fun e => (d+a*y)/(m-e*a),by fun_prop (disch := simpa using hm)⟩

theorem value_transversal (m b a d e : ℝ) (hm : m ≠ 0) (hne : m-e*a ≠ 0) :
    (transversal m b a d hm).value e = (e^2*d-b)/(m-e*a) := by
  let x := -b/m
  let y := a*x/m
  have hx : m*x = -b := by dsimp [x]; field_simp
  have hy : m*y = a*x := by dsimp [y]; field_simp
  change x+e*y+e^2*((d+a*y)/(m-e*a)) = _
  calc
    _ = ((m-e*a)*(x+e*y)+e^2*(d+a*y))/(m-e*a) := by field_simp
    _ = _ := by
      apply congrArg (fun numerator : ℝ => numerator / (m-e*a))
      calc
        _ = m*x + e*(m*y-a*x) + e^2*d := by ring
        _ = _ := by rw [hx,hy]; ring

theorem transverse_regular (m a : ℝ) (hm : m ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), m-e*a ≠ 0 := by
  have cont : ContinuousAt (fun e : ℝ => m-e*a) 0 := by fun_prop
  have nz : (fun e : ℝ => m-e*a) 0 ≠ 0 := by simpa using hm
  exact (cont.tendsto.eventually_ne nz).filter_mono nhdsWithin_le_nhds

theorem crossing_of_new_lines (a b c d e : ℝ) (h : a ≠ c) :
    let x := (linearX ((d-b)/(a-c))).value e
    e*a*x+e^2*b = e*c*x+e^2*d := by
  simp only [value_linear]
  field_simp [sub_ne_zero.mpr h]
  ring

/-- Every finite set of strict row comparisons holds at the same scale.
Extra eventual conditions can include nonvanishing denominators or separating
a local construction from other crossings. The scale can be rational and can
be chosen below any prescribed positive upper bound. -/
theorem rational_scale {ι : Type} [Finite ι] (a b : ι → Expansion)
    (ord : ∀ i, (a i).before (b i)) (extra : ℝ → Prop)
    (hx : ∀ᶠ e in 𝓝[>] (0:ℝ), extra e) {upper : ℝ} (hu : 0 < upper) :
    ∃ e : ℚ, 0 < (e : ℝ) ∧ (e : ℝ) < upper ∧ extra e ∧
      ∀ i, (a i).value e < (b i).value e := by
  have all : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, (a i).value e < (b i).value e := by
    rw [Filter.eventually_all]
    exact fun i => Expansion.ordered (ord i)
  obtain ⟨δ,hδ,inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hx.and all)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hδ hu)
  exact ⟨q,hq,hq'.trans_le (min_le_right ..),inside ⟨hq,hq'.trans_le (min_le_left ..)⟩⟩

/-- The vertical axis, an unchanged transverse line, or an inserted line. -/
abbrev Label (O I : Type) := Option (Sum O I)

def graphAt {O I : Type} (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) :
    Sum O I → ℝ × ℝ
  | .inl i => (m i,b i)
  | .inr j => (e*a j,e^2*d j)

/-- Actual ordinate on the vertical axis, or abscissa on a graph. Callers use
different labels for meaningful intersections. -/
noncomputable def crossingCoord {O I : Type} (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) :
    Label O I → Label O I → ℝ
  | none, none => 0
  | none, some j => (graphAt m b a d e j).2
  | some _, none => 0
  | some i, some j =>
    let l := graphAt m b a d e i
    let r := graphAt m b a d e j
    (r.2-l.2)/(l.1-r.1)

noncomputable def expansionAt {O I : Type} (m b : O → ℝ) (a d : I → ℝ) (hm : ∀ v, m v ≠ 0) :
    Label O I → Label O I → Expansion
  | none, none => constX 0
  | none, some (.inl o) => constX (b o)
  | none, some (.inr i) => quadraticY (d i)
  | some _, none => constX 0
  | some (.inl o), some (.inl p) => constX ((b p-b o)/(m o-m p))
  | some (.inl o), some (.inr i) => transversal (m o) (b o) (a i) (d i) (hm o)
  | some (.inr i), some (.inl o) => transversal (m o) (b o) (a i) (d i) (hm o)
  | some (.inr i), some (.inr j) => linearX ((d j-d i)/(a i-a j))

theorem crossingCoord_eq {O I : Type} (m b : O → ℝ) (a d : I → ℝ) (hm : ∀ v, m v ≠ 0)
    (row column : Label O I) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), crossingCoord m b a d e row column =
      ((expansionAt m b a d hm row column).value e) := by
  rcases row with _ | (o | i) <;> rcases column with _ | (p | j) <;>
    simp only [crossingCoord,expansionAt,graphAt,value_const,value_linear,value_quadratic,
      Filter.eventually_true,eq_self]
  · filter_upwards [transverse_regular (m o) (a j) (hm o)] with e reg
    exact (value_transversal (m o) (b o) (a j) (d j) e (hm o) reg).symm
  · filter_upwards [transverse_regular (m p) (a i) (hm p)] with e reg
    rw [value_transversal _ _ _ _ _ (hm p) reg]
    apply (div_eq_div_iff (sub_ne_zero.mpr (sub_ne_zero.mp reg).symm) reg).mpr
    ring
  · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e pos
    have he : e ≠ 0 := ne_of_gt (show 0 < e from pos)
    by_cases same : a i = a j
    · simp [same]
    · rw [← mul_sub, ← mul_sub]
      field_simp [he,sub_ne_zero.mpr same]

/-- One rational scale simultaneously realizes the three kinds of row in the
actual straight-line arrangement, including arbitrary finite old supports. -/
theorem realize_rows {O I T : Type} [Finite O] [Finite I] [Finite T]
    (m b : O → ℝ) (a d : I → ℝ) (hm : ∀ v, m v ≠ 0)
    (which lower higher : T → Label O I)
    (ordered : ∀ t, (expansionAt m b a d hm (which t) (lower t)).before
      (expansionAt m b a d hm (which t) (higher t))) {upper : ℝ} (hu : 0 < upper) :
    ∃ e : ℚ, 0 < (e : ℝ) ∧ (e : ℝ) < upper ∧
      (∀ o i, m o-(e : ℝ)*a i ≠ 0) ∧
      ∀ t, crossingCoord m b a d e (which t) (lower t) < crossingCoord m b a d e (which t) (higher t) := by
  let regular := fun e : ℝ => ∀ o i, m o-e*a i ≠ 0
  have hreg : ∀ᶠ e in 𝓝[>] (0:ℝ), regular e := by
    change ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ o i, m o-e*a i ≠ 0
    simp only [Filter.eventually_all]
    exact fun o i => transverse_regular (m o) (a i) (hm o)
  have agreements : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ r s : Label O I,
      crossingCoord m b a d e r s = (expansionAt m b a d hm r s).value e := by
    simp only [Filter.eventually_all]
    exact crossingCoord_eq m b a d hm
  obtain ⟨e,he,small,⟨nonparallel,agree⟩,ord⟩ :=
    rational_scale _ _ ordered _ (hreg.and agreements) hu
  refine ⟨e,he,small,nonparallel,fun t => ?_⟩
  rw [agree,agree]
  exact ord t

end LineReplacement.RowOrders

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

/-! General position is preserved by a thin replacement at the intersection
of the horizontal and vertical axes. The small positive scale is common to
all lines and can be chosen rational. -/

namespace EvenOrderGeometry.Normalized

open Filter Topology
abbrev Coeff := ℝ × ℝ

def determinant (p q r : Coeff) : ℝ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

/-- General position of the lines y=m*x+b together with the vertical axis.
A triple of graphs is concurrent exactly when its three coefficient pairs are
collinear. Distinct intercepts handle triples containing the vertical axis. -/
structure Valid {G : Type} (c : G → Coeff) : Prop where
  slope : ∀ i j, i ≠ j → (c i).1 ≠ (c j).1
  offset : ∀ i j, i ≠ j → (c i).2 ≠ (c j).2
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → determinant (c i) (c j) (c k) ≠ 0

theorem det_cycle (p q r : Coeff) : determinant p q r = determinant q r p := by
  unfold determinant; ring

theorem det_swap (p q r : Coeff) : determinant p r q = -determinant p q r := by
  unfold determinant; ring

theorem Valid.noTriple {G : Type} {c : G → Coeff} (v : Valid c) :
    NoTriple (fun i => (c i).1) (fun i => (c i).2) := by
  rintro (_|i) (_|j) (_|k) ij ik jk <;> try contradiction
  · exact v.offset j k (fun h => jk (congrArg some h))
  · change (0:ℝ) ≠ ((c k).2-(c i).2)/((c i).1-(c k).1)
    exact (div_ne_zero (sub_ne_zero.mpr (v.offset k i fun h => ik (congrArg some h.symm)))
      (sub_ne_zero.mpr (v.slope i k fun h => ik (congrArg some h)))).symm
  · change ((c j).2-(c i).2)/((c i).1-(c j).1) ≠ (0:ℝ)
    exact div_ne_zero (sub_ne_zero.mpr (v.offset j i fun h => ij (congrArg some h.symm)))
      (sub_ne_zero.mpr (v.slope i j fun h => ij (congrArg some h)))
  · have dij : i ≠ j := fun h => ij (congrArg some h)
    have dik : i ≠ k := fun h => ik (congrArg some h)
    have djk : j ≠ k := fun h => jk (congrArg some h)
    intro same
    change ((c j).2-(c i).2)/((c i).1-(c j).1) =
      ((c k).2-(c i).2)/((c i).1-(c k).1) at same
    have prod := (div_eq_div_iff (sub_ne_zero.mpr (v.slope i j dij))
      (sub_ne_zero.mpr (v.slope i k dik))).mp same
    apply v.triple i j k dij dik djk
    unfold determinant
    linarith only [prod]

theorem Valid.shear {G : Type} {c : G → Coeff} (v : Valid c) (s t : ℝ) :
    Valid (fun i => ((c i).1-s,(c i).2-t)) where
  slope i j d := fun h => v.slope i j d (sub_left_inj.mp h)
  offset i j d := fun h => v.offset i j d (sub_left_inj.mp h)
  triple i j k a b d := by
    have eq : determinant ((c i).1-s,(c i).2-t) ((c j).1-s,(c j).2-t) ((c k).1-s,(c k).2-t) =
        determinant (c i) (c j) (c k) := by simp [determinant]
    rw [eq]; exact v.triple i j k a b d

def scaled (e : ℝ) (q : Coeff) : Coeff := (e*q.1,e^2*q.2)
def replace {O I : Type} (old : O → Coeff) (localLines : I → Coeff) (e : ℝ) :
    Sum O I → Coeff := Sum.elim old (fun i => scaled e (localLines i))

theorem far_pair (p q r : Coeff) (nonzero : determinant p q (0,0) ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), determinant p q (scaled e r) ≠ 0 := by
  have cont : ContinuousAt (fun e => determinant p q (scaled e r)) 0 := by
    unfold determinant scaled; fun_prop
  exact (cont.tendsto.eventually_ne (by simpa [scaled] using nonzero)).filter_mono nhdsWithin_le_nhds

theorem near_pair (p q r : Coeff) (offset : p.2 ≠ 0) (different : q.1 ≠ r.1) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), determinant (scaled e q) (scaled e r) p ≠ 0 := by
  let f := fun e : ℝ => (r.1-q.1)*(p.2-e^2*q.2)-e*(r.2-q.2)*(p.1-e*q.1)
  have cont : ContinuousAt f 0 := by unfold f; fun_prop
  have nonzero : f 0 ≠ 0 := by simpa [f] using mul_ne_zero (sub_ne_zero.mpr different.symm) offset
  have h := (cont.tendsto.eventually_ne nonzero).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [h,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he pos
  have eq : determinant (scaled e q) (scaled e r) p = e*f e := by
    unfold determinant scaled f; dsimp; ring
  rw [eq]; exact mul_ne_zero (ne_of_gt (show 0 < e from pos)) he

theorem scaled_triple (p q r : Coeff) (e : ℝ) :
    determinant (scaled e p) (scaled e q) (scaled e r) = e^3*determinant p q r := by
  simp [determinant,scaled]; ring

theorem eventually_valid {O I : Type} [Finite O] [Finite I]
    (old : Option O → Coeff) (template : I → Coeff)
    (oldOK : Valid old) (horizontal : old none = (0,0)) (localOK : Valid template) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Valid (replace (fun o => old (some o)) template e) := by
  let c := fun e => replace (fun o => old (some o)) template e
  have nzs (o : O) : (old (some o)).1 ≠ 0 := by
    simpa only [horizontal] using oldOK.slope (some o) none (by simp)
  have nzb (o : O) : (old (some o)).2 ≠ 0 := by
    simpa only [horizontal] using oldOK.offset (some o) none (by simp)
  have reg (x y : ℝ) (h : x ≠ 0) (k : ℕ) (hk : 0 < k) :
      ∀ᶠ e in 𝓝[>] (0:ℝ), x ≠ e^k*y := by
    have cont : ContinuousAt (fun e : ℝ => e^k*y) 0 := by fun_prop
    have hn : (fun e : ℝ => e^k*y) 0 ≠ x := by simpa [Nat.ne_of_gt hk] using h.symm
    exact ((cont.tendsto.eventually_ne hn).filter_mono nhdsWithin_le_nhds).mono (fun _ nz => nz.symm)
  have slopes : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → (c e i).1 ≠ (c e j).1 := by
    simp only [Filter.eventually_all]
    rintro (o|i) (p|j) ne
    · exact Filter.Eventually.of_forall (fun _ => oldOK.slope _ _
        (fun h => ne (congrArg Sum.inl (Option.some.inj h))))
    · simpa [c,replace,scaled] using reg _ (template j).1 (nzs o) 1 (by decide)
    · simpa [c,replace,scaled] using (reg _ (template i).1 (nzs p) 1 (by decide)).mono
        (fun _ h => h.symm)
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he
      exact mul_right_injective₀ (ne_of_gt (show 0 < e from he)) |>.ne
        (localOK.slope _ _ (fun h => ne (congrArg Sum.inr h)))
  have offsets : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → (c e i).2 ≠ (c e j).2 := by
    simp only [Filter.eventually_all]
    rintro (o|i) (p|j) ne
    · exact Filter.Eventually.of_forall (fun _ => oldOK.offset _ _
        (fun h => ne (congrArg Sum.inl (Option.some.inj h))))
    · exact reg _ (template j).2 (nzb o) 2 (by decide)
    · exact (reg _ (template i).2 (nzb p) 2 (by decide)).mono (fun _ h => h.symm)
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he
      exact mul_right_injective₀ (pow_ne_zero 2 (ne_of_gt (show 0 < e from he))) |>.ne
        (localOK.offset _ _ (fun h => ne (congrArg Sum.inr h)))
  have far (o p : O) (i : I) (op : o ≠ p) : ∀ᶠ e in 𝓝[>] (0:ℝ),
      determinant (old (some o)) (old (some p)) (scaled e (template i)) ≠ 0 := by
    apply far_pair
    simpa only [horizontal] using oldOK.triple (some o) (some p) none (by simpa) (by simp) (by simp)
  have near (i j : I) (o : O) (ij : i ≠ j) := near_pair (old (some o)) (template i)
    (template j) (nzb o) (localOK.slope i j ij)
  have triples : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      determinant (c e i) (c e j) (c e k) ≠ 0 := by
    simp only [Filter.eventually_all]
    rintro (o|i) (p|j) (q|k) x y z
    · exact Filter.Eventually.of_forall (fun _ => oldOK.triple _ _ _
        (fun h => x (congrArg Sum.inl (Option.some.inj h)))
        (fun h => y (congrArg Sum.inl (Option.some.inj h)))
        (fun h => z (congrArg Sum.inl (Option.some.inj h))))
    · exact far o p k (fun eq => x (congrArg Sum.inl eq))
    · filter_upwards [far q o j (fun eq => y (congrArg Sum.inl eq.symm))] with e h
      rwa [det_cycle,det_cycle]
    · filter_upwards [near j k o (fun eq => z (congrArg Sum.inr eq))] with e h
      rwa [det_cycle]
    · filter_upwards [far p q i (fun eq => z (congrArg Sum.inl eq))] with e h
      rwa [det_cycle]
    · filter_upwards [near k i p (fun eq => y (congrArg Sum.inr eq.symm))] with e h
      rwa [det_cycle,det_cycle]
    · exact near i j q (fun eq => x (congrArg Sum.inr eq))
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he
      change determinant (scaled e _) (scaled e _) (scaled e _) ≠ 0
      rw [scaled_triple]
      exact mul_ne_zero (pow_ne_zero 3 (ne_of_gt (show 0 < e from he)))
        (localOK.triple _ _ _ (fun h => x (congrArg Sum.inr h))
          (fun h => y (congrArg Sum.inr h)) (fun h => z (congrArg Sum.inr h)))
  filter_upwards [slopes,offsets,triples] with e s b t
  exact ⟨s,b,t⟩

end EvenOrderGeometry.Normalized

/-! Exact finite certificates and stability lemmas for the line replacement.
The ordered crossing lists are checked against rational coordinates. The path
uses exactly the segments obtained by consecutive pairing on each line. -/

namespace LineReplacement

abbrev Vertex := Nat × Nat

def vertex (i j : Nat) : Vertex := (min i j, max i j)

def num (b : List ℤ) (i j : Nat) : ℤ :=
  if i < j then b[i]! - b[j]! else b[j]! - b[i]!

def den (i j : Nat) : ℤ := (Nat.dist i j : ℤ)

def earlier (b : List ℤ) (i j k : Nat) : Prop :=
  num b i j * den i k < num b i k * den i j

instance (b : List ℤ) (i j k : Nat) : Decidable (earlier b i j k) :=
  inferInstanceAs (Decidable (_ < (_ : ℤ)))

def ordered (b : List ℤ) (rows : List (List Nat)) : Bool :=
  (List.range b.length).all fun i =>
    let r := rows[i]!
    decide (r.Perm ((List.range b.length).erase i)) &&
      decide (r.Pairwise fun j k => earlier b i j k)

def pairs {α : Type} : List α → List (α × α)
  | a :: b :: tail => (a,b) :: pairs tail
  | _ => []

def undirected (a b : Vertex) : Vertex × Vertex :=
  if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) then (a,b) else (b,a)

def intervals (n i j : Nat) (row : List Nat) (opened : Bool) : List (Vertex × Vertex) :=
  let r := (row.erase j).map (vertex i)
  let r' := if opened && i == 0 then (n,0) :: r ++ [(n,1)] else r
  (pairs r').map fun (u,v) => undirected u v

def pathEdges (p : List Vertex) : List (Vertex × Vertex) :=
  (p.zip p.tail).map fun (u,v) => undirected u v

def occupied (rows : List (List Nat)) (m : List Nat) (opened : Bool) (i : Nat) : Bool :=
  ((rows[i]!.idxOf m[i]!) % 2 == 1) != (opened && i == 0)

def valid (b : List ℤ) (rows : List (List Nat)) (m : List Nat)
    (p : List Vertex) (opened : Bool) : Bool :=
  let n := b.length
  let labels := List.range n
  let points := labels.flatMap fun i =>
    ((List.range i).filter fun j => m[i]! != j).map (vertex i)
  let walk := if opened then (n,0) :: p ++ [(n,1)] else p ++ p.take 1
  let edges := labels.flatMap fun i => intervals n i m[i]! rows[i]! opened
  (rows.length == n && m.length == n && ordered b rows) &&
    (labels.all fun i => let j := m[i]!
                         j < n && j != i && m[j]! == i &&
                           !(occupied rows m opened i && occupied rows m opened j)) &&
    decide (p.Perm points) && decide ((pathEdges walk).Perm edges)

def baseB : List ℤ := [0,1,4,9]
def baseRows : List (List Nat) := [[3,2,1],[3,2,0],[3,1,0],[2,1,0]]
def baseM : List Nat := [2,3,0,1]
def basePath : List Vertex := [(0,3),(0,1),(1,2),(2,3)]

def threeB : List ℤ := [24,46,-14,46]
def threeRows : List (List Nat) := [[1,3,2],[0,3,2],[3,0,1],[2,0,1]]
def threeM : List Nat := [1,0,3,2]
def threePath : List Vertex := [(0,3),(1,3),(1,2),(0,2)]

def fiveB : List ℤ := [31,-16,-15,34,-9,21]
def fiveRows : List (List Nat) :=
  [[3,5,4,2,1],[3,5,4,2,0],[3,5,4,1,0],[2,1,0,5,4],[5,2,1,0,3],[4,2,1,0,3]]
def fiveM : List Nat := [1,0,4,5,2,3]
def fivePath : List Vertex :=
  [(0,3),(3,4),(0,4),(0,5),(1,5),(1,3),(2,3),(2,5),(4,5),(1,4),(1,2),(0,2)]

theorem base_valid : valid baseB baseRows baseM basePath false = true := by decide +kernel
theorem three_valid : valid threeB threeRows threeM threePath true = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem five_valid : valid fiveB fiveRows fiveM fivePath true = true := by decide +kernel

/-- The numerator of height above the chosen line, with denominator `den`. -/
def sideNum (b : List ℤ) (pivot : Nat) (v : Vertex) : ℤ :=
  ((v.1 : ℤ) - pivot) * num b v.1 v.2 + (b[v.1]! - b[pivot]!) * den v.1 v.2

def hasHeight (b : List ℤ) (pivot : Nat) (v : Vertex) (h : ℤ) : Prop :=
  sideNum b pivot v = h * den v.1 v.2

instance (b : List ℤ) (p : Nat) (v : Vertex) (h : ℤ) : Decidable (hasHeight b p v h) :=
  inferInstanceAs (Decidable ((_ : ℤ) = _))

theorem base_pivot :
    occupied baseRows baseM false 3 = true ∧ occupied baseRows baseM false 1 = false ∧
    hasHeight baseB 1 (0,3) (2) ∧ hasHeight baseB 1 (2,3) (-2) := by decide +kernel

theorem five_pivot :
    occupied fiveRows fiveM true 0 = true ∧ occupied fiveRows fiveM true 1 = false ∧
    hasHeight fiveB 1 (2,3) (-48) ∧ hasHeight fiveB 1 (0,5) (45) ∧
    hasHeight fiveB 1 (4,5) (-83) ∧ hasHeight fiveB 1 (0,2) (24) := by decide +kernel

open Filter Topology

/-- The horizontal coordinate where an inserted line meets a transverse old line
converges to its original value. -/
theorem crossing_limit (s t m b : ℝ) (hm : m ≠ 0) :
    Tendsto (fun e : ℝ => (e^2*t-b)/(m-e*s)) (𝓝 0) (𝓝 (-b/m)) := by
  have h : ContinuousAt (fun e : ℝ => (e^2*t-b)/(m-e*s)) 0 := by
    fun_prop (disch := simpa using hm)
  simpa using h.tendsto

/-- Every finite list of strict comparisons with different limiting
values holds simultaneously for all sufficiently small scales. -/
theorem simultaneous_order {ι : Type} [Finite ι] (f g : ι → ℝ → ℝ)
    (a b : ι → ℝ) (hf : ∀ i, Tendsto (f i) (𝓝 0) (𝓝 (a i)))
    (hg : ∀ i, Tendsto (g i) (𝓝 0) (𝓝 (b i))) (h : ∀ i, a i < b i) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, f i e < g i e := by
  rw [Filter.eventually_all]
  exact fun i => (hf i).eventually_lt (hg i) (h i)

/-- The difference in height between two inserted lines, divided by the positive
scale, approaches their slope difference times the limiting abscissa. -/
theorem strand_order {x : ℝ → ℝ} {x₀ a b c d : ℝ}
    (hx : Tendsto x (𝓝 0) (𝓝 x₀)) (h : a*x₀ < c*x₀) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), e*a*x e + e^2*b < e*c*x e + e^2*d := by
  have limA : Tendsto (fun e : ℝ => a*x e + e*b) (𝓝 0) (𝓝 (a*x₀)) := by
    simpa using (tendsto_const_nhds.mul hx).add (tendsto_id.mul_const b)
  have limC : Tendsto (fun e : ℝ => c*x e + e*d) (𝓝 0) (𝓝 (c*x₀)) := by
    simpa using (tendsto_const_nhds.mul hx).add (tendsto_id.mul_const d)
  have ord := (limA.eventually_lt limC h).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [ord, self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he hp
  have hp' : 0 < e := hp
  have hh := mul_lt_mul_of_pos_left he hp'
  linarith only [hh]

/-- End of the old side at which copy i enters or exits, using zero-based indices. -/
def bank (i : ℕ) (outgoing : Bool) : Bool := (i % 2 == 1) ^^ outgoing

/-- The traversal takes both endpoints on each copy exactly once. -/
theorem all_strand_endpoints (r : ℕ) :
    Function.Bijective (fun p : Fin r × Bool => (p.1, bank p.1.val p.2)) := by
  apply Function.Involutive.bijective
  rintro ⟨i,b⟩
  cases h : (i.val % 2 == 1) <;> cases b <;> simp [bank, h]

/-- Consecutive copies meet at the same end of the old side. -/
theorem next_strand_bank (i : ℕ) : bank i true = bank (i+1) false := by
  rcases Nat.mod_two_eq_zero_or_one i with he | he
  · have ht : (i + 1) % 2 = 1 := by omega
    simp [bank, he, ht]
  · have ht : (i + 1) % 2 = 0 := by omega
    simp [bank, he, ht]

theorem last_exit (k : ℕ) : bank (2*k) true = true := by simp [bank]

/-- An even block of retained crossings has no effect on the subsequent
consecutive pairs. -/
theorem pairs_append_even {α : Type} (xs ys : List α) (h : Even xs.length) :
    pairs (xs ++ ys) = pairs xs ++ pairs ys := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a => simp at h
  | cons_cons a b xs ih _ =>
    have evenTail : Even xs.length := by
      obtain ⟨q,hq⟩ := h
      simp only [List.length_cons] at hq
      exact ⟨q-1, by omega⟩
    simpa only [List.cons_append, pairs] using congrArg ((a,b) :: ·) (ih evenTail)

/-- If the old continuation approaches from the lower end of a block, its
extremal point is joined to the exterior. The other points pair internally. -/
theorem splice_from_left {α : Type} (pre inside tail : List α) (outside first : α)
    (hp : Even pre.length) (hi : Even inside.length) :
    pairs (pre ++ (outside :: first :: (inside ++ tail))) =
      pairs pre ++ (outside, first) :: (pairs inside ++ pairs tail) := by
  rw [pairs_append_even _ _ hp]
  simp only [pairs, pairs_append_even inside tail hi]

/-- Opposite end of the same replacement, including all unchanged intervals. -/
theorem splice_from_right {α : Type} (pre inside tail : List α) (last outside : α)
    (hp : Even pre.length) (hi : Even inside.length) :
    pairs (pre ++ (inside ++ last :: outside :: tail)) =
      pairs pre ++ (pairs inside ++ (last, outside) :: pairs tail) := by
  rw [pairs_append_even _ _ hp, pairs_append_even _ _ hi]
  rfl

/-- The local drawing on J replaces exactly one occupied interval of that line,
with the two exterior subintervals in the prescribed order. -/
theorem splice_occupied_passage {α : Type} (pre mid tail : List α) (u first last v : α)
    (hp : Even pre.length) (hm : Even mid.length) :
    pairs (pre ++ (u :: first :: (mid ++ last :: v :: tail))) =
      pairs pre ++ (u, first) :: (pairs mid ++ (last, v) :: pairs tail) := by
  rw [pairs_append_even _ _ hp]
  simp only [pairs, pairs_append_even mid _ hm]

/-- Traversal of all endpoints in an odd bundle, in their cyclic-path order. -/
def walkAt (r : ℕ) (k : Fin (2*r)) : Fin r × Bool :=
  (⟨k.val/2, by have hk := k.isLt; omega⟩, bank (k.val/2) (k.val%2 == 1))

theorem walkAt_bijective (r : ℕ) : Function.Bijective (walkAt r) := by
  let unpack (k : Fin (2*r)) : Fin r × Bool :=
    (⟨k.val/2, by have hk := k.isLt; omega⟩, k.val%2 == 1)
  have hu : Function.Bijective unpack := by
    constructor
    · intro i j h
      have hi : i.val/2 = j.val/2 := congrArg (fun p : Fin r × Bool => p.1.val) h
      have hj : (i.val%2 == 1) = (j.val%2 == 1) := congrArg Prod.snd h
      apply Fin.ext
      by_cases he : i.val%2 = 1
      · have h' : j.val%2 = 1 := by simpa [he] using hj.symm
        omega
      · have h' : j.val%2 ≠ 1 := by simpa [he] using hj.symm
        omega
    · rintro ⟨i,b⟩
      cases b with
      | false =>
        refine ⟨⟨2*i.val, by have hi := i.isLt; omega⟩, ?_⟩
        apply Prod.ext
        · apply Fin.ext; simp [unpack]
        · simp [unpack]
      | true =>
        refine ⟨⟨2*i.val+1, by have hi := i.isLt; omega⟩, ?_⟩
        apply Prod.ext
        · apply Fin.ext; change (2*i.val+1)/2 = i.val; omega
        · change ((2*i.val+1)%2 == 1) = true; simp
  exact (all_strand_endpoints r).comp hu

/-- The next edge is either a side on the same copy or a connector between
successive copies at the exit end of the lower-indexed copy. -/
theorem walkAt_step {r : ℕ} (k : ℕ) (hk : k+1 < 2*r) :
    let a := walkAt r ⟨k, by omega⟩
    let b := walkAt r ⟨k+1,hk⟩
    (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
      (a.1.val + 1 = b.1.val ∧ a.2 = bank a.1.val true ∧ a.2 = b.2) := by
  dsimp only [walkAt]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · left
    have div : (k+1)/2 = k/2 := by omega
    have md : (k+1)%2=1 := by omega
    constructor
    · exact Fin.ext div.symm
    · rw [div]
      cases hh : (k / 2 % 2 == 1) <;> simp [bank, hh, h, md]
  · right
    have div : (k+1)/2 = k/2+1 := by omega
    have md : (k+1)%2=0 := by omega
    refine ⟨div.symm, ?_, ?_⟩
    · simp [h]
    · simpa [div, h, md] using next_strand_bank (k/2)

/-- Connectivity is preserved when each edge of a connected old graph becomes
a path and every new vertex belongs to one of the connected replacement paths. -/
theorem connected_substitution {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (port : α → β) (owner : β → α) (connected : ∀ a b, Relation.ReflTransGen R a b)
    (step : ∀ a b, R a b → Relation.ReflTransGen S (port a) (port b))
    (exitPath : ∀ x, Relation.ReflTransGen S x (port (owner x)))
    (entryPath : ∀ y, Relation.ReflTransGen S (port (owner y)) y) :
    ∀ x y, Relation.ReflTransGen S x y := by
  intro x y
  have middle := Relation.ReflTransGen.lift' port step _ _ (connected (owner x) (owner y))
  exact (exitPath x).trans (middle.trans (entryPath y))

/-- The actual abscissa of the intersection of a new line with a transverse
old line, expressed as its limiting coordinate plus the first-order change. -/
theorem transverse_expansion {m b x e a d : ℝ} (hx : m*x = -b) (hne : m-e*a ≠ 0) :
    (e^2*d-b)/(m-e*a) = x + e*((e*d+a*x)/(m-e*a)) := by
  field_simp
  linarith only [hx]

/-- Within the cluster replacing one transverse crossing, the order along the
old line is the order of signed slopes at the original crossing. -/
theorem transverse_order {m b x a c u v : ℝ} (hm : m ≠ 0) (hx : m*x = -b)
    (h : a*x/m < c*x/m) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (e^2*u-b)/(m-e*a) < (e^2*v-b)/(m-e*c) := by
  have regular (w : ℝ) : ∀ᶠ e in 𝓝 (0:ℝ), m - e*w ≠ 0 := by
    have lt : Tendsto (fun e : ℝ => m-e*w) (𝓝 0) (𝓝 m) := by
      have con : ContinuousAt (fun e : ℝ => m-e*w) 0 := by fun_prop
      simpa using con.tendsto
    exact lt.eventually_ne hm
  have scaled (s d : ℝ) : Tendsto (fun e : ℝ => (e*d+s*x)/(m-e*s)) (𝓝 0) (𝓝 (s*x/m)) := by
    have con : ContinuousAt (fun e : ℝ => (e*d+s*x)/(m-e*s)) 0 := by
      fun_prop (disch := simpa using hm)
    simpa using con.tendsto
  have ord := (scaled a u).eventually_lt (scaled c v) h
  have hreg := (ord.and ((regular a).and (regular c))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [hreg, self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e hh hp
  rw [transverse_expansion hx hh.2.1, transverse_expansion hx hh.2.2]
  linarith only [mul_lt_mul_of_pos_left hh.1 (show 0 < e from hp)]

/-- Affine map used to place the local drawing near the omitted crossing. -/
def warp (e b₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (e*(p.2-b₀), e^2*p.1)

theorem warp_injective {e : ℝ} (b₀ : ℝ) (he : e ≠ 0) : Function.Injective (warp e b₀) := by
  intro p q eq
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  change e*(p.2-b₀) = e*(q.2-b₀) at hx
  change e^2*p.1 = e^2*q.1 at hy
  exact Prod.ext (mul_left_cancel₀ (pow_ne_zero 2 he) hy)
    (sub_left_inj.mp (mul_left_cancel₀ he hx))

theorem warp_limit (b₀ : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun e : ℝ => warp e b₀ p) (𝓝 0) (𝓝 (0,0)) := by
  have con : ContinuousAt (fun e : ℝ => (e*(p.2-b₀),e^2*p.1)) 0 := by fun_prop
  simpa [warp] using con.tendsto

/-- Signed height over a new line, in terms of the old signed height over its
model line. Nonzero opposite signs and line incidences are thus preserved. -/
theorem warp_height (e b₀ b : ℝ) {i : ℝ} (hi : i ≠ 0) (p : ℝ × ℝ) :
    (warp e b₀ p).2 - (e/i * (warp e b₀ p).1 + e^2/i*(b₀-b)) =
      -(e^2/i) * (p.2-i*p.1-b) := by
  unfold warp
  field_simp
  ring

theorem warp_preserves_opposite {e i : ℝ} (he : e ≠ 0) (hi : i ≠ 0) (b₀ b : ℝ)
    (p q : ℝ × ℝ) (h : (p.2-i*p.1-b) * (q.2-i*q.1-b) < 0) :
    ((warp e b₀ p).2 - (e/i*(warp e b₀ p).1 + e^2/i*(b₀-b))) *
      ((warp e b₀ q).2 - (e/i*(warp e b₀ q).1 + e^2/i*(b₀-b))) < 0 := by
  rw [warp_height e b₀ b hi p, warp_height e b₀ b hi q, mul_mul_mul_comm]
  have pos := mul_self_pos.mpr (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 he) hi))
  exact mul_neg_of_pos_of_neg pos h

/-- Paired endpoint neighborhoods of one old side. A transverse edge joins
successive copies at exactly the exit bank of the lower-indexed one. -/
def bundleForward {r : ℕ} (p q : Fin r × Bool) : Prop :=
  p.1.val+1=q.1.val ∧ p.2=bank p.1.val true ∧ p.2=q.2

def bundleAdj {r : ℕ} (p q : Fin r × Bool) : Prop :=
  (p.1=q.1 ∧ p.2≠q.2) ∨ bundleForward p q ∨ bundleForward q p

theorem bundle_connected (r : ℕ) (x y : Fin r × Bool) :
    Relation.ReflTransGen bundleAdj x y := by
  have positive : 0 < 2*r := by have h := x.1.isLt; omega
  have start (k : ℕ) (hk : k < 2*r) :
      Relation.ReflTransGen bundleAdj (walkAt r ⟨0,positive⟩) (walkAt r ⟨k,hk⟩) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      apply (ih (by omega)).tail
      rcases walkAt_step k hk with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have symm {u v : Fin r × Bool} (edge : bundleAdj u v) : bundleAdj v u := by
    rcases edge with ⟨h,ne⟩ | h | h
    · exact Or.inl ⟨h.symm,ne.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have rev {u v : Fin r × Bool} (p : Relation.ReflTransGen bundleAdj u v) :
      Relation.ReflTransGen bundleAdj v u := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head (symm e)
  obtain ⟨i,rfl⟩ := (walkAt_bijective r).surjective x
  obtain ⟨j,rfl⟩ := (walkAt_bijective r).surjective y
  exact (rev (start i.val i.isLt)).trans (start j.val j.isLt)

end LineReplacement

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

/-! Replacing the matched supports preserves the matching of every old
transverse line. The integer rank on each side of the disjoint sum splits
into exactly its remote contribution and its local contribution. -/

namespace EvenOrderGeometry.LineMatching
variable {O I : Type} (m : LineMatching O) (t : LineMatching I)

def sum : LineMatching (Sum O I) where
  mate := Sum.map m.mate t.mate
  inv := by
    rintro (i|j)
    · exact congrArg Sum.inl (m.inv i)
    · exact congrArg Sum.inr (t.inv j)
  free := by rintro (i|j) <;> simp [m.free,t.free]

def leftOthers (i : O) : (m.sum t).Others (.inl i) ≃ Sum (m.Others i) I where
  toFun u := match u with
    | ⟨.inl o,p⟩ => .inl ⟨o,fun h => p.1 (congrArg Sum.inl h),fun h => p.2 (congrArg Sum.inl h)⟩
    | ⟨.inr j,_⟩ => .inr j
  invFun
    | .inl o => ⟨.inl o.val,by simpa [sum] using o.property⟩
    | .inr j => ⟨.inr j,by simp [sum]⟩
  left_inv := by rintro ⟨(o|j),p⟩ <;> rfl
  right_inv := by rintro (o|j) <;> rfl

def rightOthers (j : I) : (m.sum t).Others (.inr j) ≃ Sum O (t.Others j) where
  toFun u := match u with
    | ⟨.inl o,_⟩ => .inl o
    | ⟨.inr i,p⟩ => .inr ⟨i,fun h => p.1 (congrArg Sum.inr h),fun h => p.2 (congrArg Sum.inr h)⟩
  invFun
    | .inl o => ⟨.inl o,by simp [sum]⟩
    | .inr i => ⟨.inr i.val,by simpa [sum] using i.property⟩
  left_inv := by rintro ⟨(o|i),p⟩ <;> rfl
  right_inv := by rintro (o|i) <;> rfl

open Normalized

open Classical in
theorem left_rank [Fintype O] [Fintype I] (c : Sum O I → Sum O I → ℝ) (i : O) (j : Sum O I) :
    (m.sum t).rowRank c (.inl i) j =
      beforeCount (fun o : m.Others i => c (.inl i) (.inl o.val)) (c (.inl i) j) +
      beforeCount (fun q : I => c (.inl i) (.inr q)) (c (.inl i) j) := by
  classical
  let _ : DecidableEq (Sum O I) := Classical.decEq _
  let f := Sum.elim (fun o : m.Others i => c (.inl i) (.inl o.val)) (fun q : I => c (.inl i) (.inr q))
  have fn : (fun q : (m.sum t).Others (.inl i) => c (.inl i) q.val) =
      (fun q => f (m.leftOthers t i q)) := by
    funext z
    rcases z with ⟨o|h,_⟩ <;> rfl
  unfold rowRank; rw [fn,beforeCount_reindex]
  exact rank_sum _ _ _

open Classical in
theorem right_rank [Fintype O] [Fintype I] (c : Sum O I → Sum O I → ℝ) (j : I) (i : Sum O I) :
    (m.sum t).rowRank c (.inr j) i =
      beforeCount (fun o : O => c (.inr j) (.inl o)) (c (.inr j) i) +
      beforeCount (fun q : t.Others j => c (.inr j) (.inr q.val)) (c (.inr j) i) := by
  classical
  let _ : DecidableEq (Sum O I) := Classical.decEq _
  let f := Sum.elim (fun o : O => c (.inr j) (.inl o)) (fun q : t.Others j => c (.inr j) (.inr q.val))
  have fn : (fun q : (m.sum t).Others (.inr j) => c (.inr j) q.val) =
      (fun q => f (m.rightOthers t j q)) := by
    funext z
    rcases z with ⟨o|h,_⟩ <;> rfl
  unfold rowRank; rw [fn,beforeCount_reindex]
  exact rank_sum _ _ _

/-- If vertical is paired with the pivot, all remaining new lines match
among themselves. This supplies the next transversal matching. -/
noncomputable def remaining {J : Type} (s : LineMatching (Option J)) (p : J)
    (paired : s.mate none=some p) : LineMatching {i : J // i ≠ p} := by
  classical
  have matep : s.mate (some p) = none := by rw [←paired,s.inv]
  have lands (j : {i : J // i ≠ p}) : ∃ q : {i : J // i ≠ p}, s.mate (some j.val) = some q.val := by
    cases eq : s.mate (some j.val) with
    | none =>
      have h := s.inv (some j.val)
      rw [eq,paired] at h
      exact (j.property (Option.some.inj h).symm).elim
    | some i =>
      have ne : i ≠ p := by
        intro hit
        have h := s.inv (some j.val)
        rw [eq,hit,matep] at h; contradiction
      exact ⟨⟨i,ne⟩,rfl⟩
  exact {
    mate := fun j => (lands j).choose
    inv := by
      intro j
      apply Subtype.ext
      apply Option.some.inj
      rw [←(lands (lands j).choose).choose_spec,←(lands j).choose_spec,s.inv]
    free := by
      intro j h
      apply s.free (some j.val)
      rw [(lands j).choose_spec,h]
  }

end EvenOrderGeometry.LineMatching

/-! The distinguished-line condition survives on each copy of every old side.
The new direction at an old transverse crossing differs from the old
direction by the parity of the chosen strand's slope rank. This factor is
the same at both ends and cancels in their sign product. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem rank_reverse_sum {Y : Type} [Fintype Y] (a : Y → ℝ)
    (inj : Function.Injective a) (t : Y) :
    beforeCount a (a t) + (Finset.univ.filter (fun j => a t < a j)).card + 1 = Fintype.card Y := by
  classical
  let lo := Finset.univ.filter (fun i => a i<a t)
  let hi := Finset.univ.filter (fun i => a t<a i)
  have all : insert t (lo∪hi) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_union,lo,hi,Finset.mem_filter,Finset.mem_univ,
      true_and,iff_true]
    rcases lt_trichotomy (a x) (a t) with l|e|g
    · exact Or.inr (Or.inl l)
    · exact Or.inl (inj e)
    · exact Or.inr (Or.inr g)
  have notin : t ∉ lo∪hi := by simp [lo,hi]
  have d : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  change lo.card + hi.card + 1 = _
  rw [← Finset.card_univ, ← all,Finset.card_insert_of_notMem notin,Finset.card_union_of_disjoint d]

theorem rank_scale_parity {Y : Type} [Fintype Y] (a : Y → ℝ) (inj : Function.Injective a)
    (odd : Odd (Fintype.card Y)) (s : ℝ) (nz : s ≠ 0) (t : Y) :
    beforeCount (fun i => a i*s) (a t*s)%2 = beforeCount a (a t)%2 := by
  rcases lt_or_gt_of_ne nz with neg | pos
  · have eq : beforeCount (fun i => a i*s) (a t*s) =
        (Finset.univ.filter (fun i => a t < a i)).card := by
      unfold beforeCount
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h; by_contra! g; exact (not_lt_of_ge (mul_le_mul_of_nonpos_right g neg.le)) h
      · intro h; exact mul_lt_mul_of_neg_right h neg
    have total := rank_reverse_sum a inj t
    obtain ⟨k,hk⟩ := odd
    rw [eq]; omega
  · have eq := rank_of_comparisons (fun i => a i*s) a (a t*s) (a t)
      (fun i => mul_lt_mul_iff_left₀ pos)
    rw [eq]

/-- Positive rank direction means increasing coordinate along the support. -/
def direction (k : ℕ) : ℝ := if k%2=0 then 1 else -1

theorem direction_add (i j : ℕ) : direction (i+j) = direction i*direction j := by
  rcases Nat.mod_two_eq_zero_or_one i with hi|hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj|hj <;>
    simp [direction,Nat.add_mod,hi,hj]

theorem direction_square (i : ℕ) : direction i * direction i = 1 := by
  unfold direction; split <;> norm_num

/-- The sign of the neighbor's height is read at the crossing itself.
Here x and u are the common corner's and the next corner's abscissas on H,
z is their shared pivot ordinate at x, and m-h is the difference of slopes. -/
theorem continuation_sign (m h b d x u : ℝ) (rank : ℕ) (eq : m*x+b=h*x+d)
    (go : 0 < (u-x)*direction rank) :
    (0 < (m*u+b)-(h*u+d) ↔ 0 < (m-h)*direction rank) := by
  have ident : (m*u+b)-(h*u+d)=(m-h)*(u-x) := by linarith [eq]
  have identity : (m-h)*(u-x) = ((u-x)*direction rank)*((m-h)*direction rank) := by
    calc
      _ = ((u-x)*(m-h))*(direction rank*direction rank) := by rw [direction_square,mul_one]; ring
      _ = _ := by ring
  rw [ident,identity,mul_pos_iff_of_pos_left go]

noncomputable def thinRank {X Y : Type} [Fintype X] [Fintype Y]
    (outside : X → ℝ) (m b : ℝ) (a d : Y → ℝ) (t : Y) (e : ℝ) : ℕ :=
  let f j := (e^2*d j-b)/(m-e*a j)
  beforeCount (Sum.elim outside f) (f t)

theorem thin_direction {X Y : Type} [Fintype X] [Fintype Y]
    (outside : X → ℝ) (m b : ℝ) (a d : Y → ℝ) (t : Y)
    (hm : m ≠ 0) (hb : b ≠ 0) (away : ∀ i, outside i ≠ -b/m)
    (inj : Function.Injective a) (odd : Odd (Fintype.card Y)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), direction (thinRank outside m b a d t e) =
      direction (beforeCount outside (-b/m))*direction (beforeCount a (a t)) := by
  let s := (-b/m)/m
  have nz : s ≠ 0 := div_ne_zero (div_ne_zero (neg_ne_zero.mpr hb) hm) hm
  have factor (i : Y) : a i*(-b/m)/m = a i*s := mul_div_assoc _ _ _
  have ks : Function.Injective (fun i => a i*(-b/m)/m) := by
    intro i j eq
    change a i*(-b/m)/m = a j*(-b/m)/m at eq
    rw [factor i,factor j] at eq
    exact inj (mul_left_injective₀ nz eq)
  have par := rank_scale_parity a inj odd s nz t
  filter_upwards [transverse_cluster outside m b a d t hm away ks] with e calcRank
  change direction (beforeCount _ _) = _
  rw [calcRank,direction_add]
  have fn : (fun i => a i*(-b/m)/m) = (fun i => a i*s) := funext factor
  rw [fn,factor]
  unfold direction; rw [par]

/-- For the same inserted support, the two continuations of a copy of an
old side have opposite signs whenever its original continuations did. The
two ranks on the left are the ranks of actual line intersections at scale e. -/
theorem preserves_opposite {X Z Y : Type} [Fintype X] [Fintype Z] [Fintype Y]
    (left : X → ℝ) (right : Z → ℝ) (m b h c : ℝ) (a d : Y → ℝ) (t : Y)
    (hm : m ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0)
    (awayL : ∀ i, left i ≠ -b/m) (awayR : ∀ i, right i ≠ -c/h)
    (inj : Function.Injective a) (odd : Odd (Fintype.card Y))
    (opp : (m*direction (beforeCount left (-b/m)))*(h*direction (beforeCount right (-c/h))) < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      ((m-e*a t)*direction (thinRank left m b a d t e))*
        ((h-e*a t)*direction (thinRank right h c a d t e)) < 0 := by
  let l := direction (beforeCount left (-b/m))
  let r := direction (beforeCount right (-c/h))
  let s := direction (beforeCount a (a t))
  have sq : s*s=1 := direction_square _
  let f (e : ℝ) := ((m-e*a t)*(l*s))*((h-e*a t)*(r*s))
  have cont : ContinuousAt f 0 := by unfold f; fun_prop
  have neg : f 0 < 0 := by
    have val : f 0 = (m*l)*(h*r)*(s*s) := by simp [f]; ring
    rw [val,sq,mul_one]; exact opp
  have small := (cont.tendsto.eventually_lt tendsto_const_nhds neg).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [small,thin_direction left m b a d t hm hb awayL inj odd,
    thin_direction right h c a d t hh hc awayR inj odd] with e neg hl hr
  rw [hl,hr]; exact neg

end EvenOrderGeometry.Normalized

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

/-! All omitted crossings after replacement. On the fixed vertical line the
central pattern has one incoming segment. Each other new support has an even
number of old points before the inserted pattern. Remote matched pairs keep
their rank parity at both ends. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

def entryOffset {I : Type} : Option I → ℕ
  | none => 1
  | some _ => 0

def openSafe {I : Type} [Fintype I] (t : LineMatching (Option I))
    (c : Option I → Option I → ℝ) := ∀ i,
  ¬((entryOffset i + t.rowRank c i (t.mate i))%2=1 ∧
    (entryOffset (t.mate i) + t.rowRank c (t.mate i) i)%2=1)

theorem old_separation {O : Type} (m b : O → ℝ)
    (old : Valid fun j => (oldSlopes m j,oldSlopes b j)) (o q : O) (ne : o ≠ q) :
    -b o/m o ≠ abscissa m b o q := by
  have h := old.noTriple (some (some o)) (some none) (some (some q))
    (by simp) (by simpa using ne) (by simp)
  simpa [crossing,meet,line,coord,abscissa,oldSlopes] using h

theorem replacement_safe {O I : Type} [Fintype O] [Fintype I]
    (p : LineMatching O) (t : LineMatching (Option I)) (m b : O → ℝ) (a d : I → ℝ)
    (old : Valid fun j => (oldSlopes m j,oldSlopes b j)) (odd : Odd (Fintype.card I))
    (safe : (p.sum axes).safe (oldCoord m b))
    (vertical : beforeCount b 0 % 2 = 1) (gap : beforeCount (fun o => -b o/m o) 0 %2 = 0)
    (localOK : openSafe t (crossing a d)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (p.sum t).safe (newCoord m b a d e) := by
  classical
  have hm (o : O) : m o ≠ 0 := old.slope (some o) none (by simp)
  have hb (o : O) : b o ≠ 0 := old.offset (some o) none (by simp)
  have remote := Filter.eventually_all.mpr fun o : O =>
    remote_rank_parity p t m b a d odd hm o (p.mate o)
      (old_separation m b old o (p.mate o) (p.free o).symm)
  have localRanks := Filter.eventually_all.mpr fun i : Option I =>
    central_rank p t m b a d hm hb i (t.mate i)
  have offset (i : Option I) : oldLeftCut m b i %2 = entryOffset i := by
    cases i with
    | none => exact vertical
    | some j => exact gap
  filter_upwards [remote,localRanks] with e oldParity localRank
  rintro (o|i)
  ·
    have h := safe (.inl o)
    change ¬((p.sum axes).rowRank (oldCoord m b) (.inl o) (.inl (p.mate o))%2=1 ∧
      (p.sum axes).rowRank (oldCoord m b) (.inl (p.mate o)) (.inl o)%2=1) at h
    have h' := oldParity (p.mate o)
    rw [p.inv] at h'
    exact fun b => h ⟨(oldParity o).symm.trans b.1,h'.symm.trans b.2⟩
  · have h := localOK i
    have first := localRank i
    have second := localRank (t.mate i)
    rw [t.inv] at second
    have oi := offset i
    have om := offset (t.mate i)
    change ¬((p.sum t).rowRank (newCoord m b a d e) (.inr i) (.inr (t.mate i))%2=1 ∧
      (p.sum t).rowRank (newCoord m b a d e) (.inr (t.mate i)) (.inr i)%2=1)
    rw [first,second]
    omega

end EvenOrderGeometry.Normalized

/-! Each side of the old distinguished line lifts to a connected bundle.
The copied sides and transverse joins are selected by the actual intersection
ranks. In particular this proves that there is a path between any two points
of the bundle, for arbitrarily many pre-existing lines. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem moving_rank {O T : Type} [Fintype O] {l : Filter T}
    (x : O → ℝ) (inj : Function.Injective x) (far : O → T → ℝ)
    (lim : ∀ i, Tendsto (far i) l (𝓝 (x i))) (j : O) :
    ∀ᶠ e in l, beforeCount (fun i => far i e) (far j e) = beforeCount x (x j) := by
  apply eventually_rank
  intro i; by_cases same : i=j
  · subst i; simp
  · exact eventually_comparison (lim i) (lim j) (inj.ne same)

theorem rank_on_copy {O C T : Type} [Fintype O] [Fintype C] {l : Filter T}
    (x : O → ℝ) (inj : Function.Injective x) (far : O → T → ℝ)
    (lim : ∀ i, Tendsto (far i) l (𝓝 (x i))) (cluster : C → T → ℝ)
    (inside : ∀ i, Tendsto (cluster i) l (𝓝 0)) (j : O) (nz : x j ≠ 0) :
    ∀ᶠ e in l, beforeCount (Sum.elim (fun i => far i e) (fun k => cluster k e)) (far j e) =
      beforeCount x (x j) + if 0 < x j then Fintype.card C else 0 := by
  have part := eventually_rank cluster (fun _ => 0) (far j) (x j)
    (fun i => eventually_comparison (inside i) (lim j) nz.symm)
  filter_upwards [moving_rank x inj far lim j,part] with e hx hc
  rw [rank_sum,hx,hc,rank_constant]

/-- A side with endpoints on the same side of the cluster center is selected
on each inserted line, because the intervening local block has even length. -/
theorem copied_side {O C T : Type} [Fintype O] [Fintype C] {l : Filter T}
    (x : O → ℝ) (inj : Function.Injective x) (far : O → T → ℝ)
    (lim : ∀ i, Tendsto (far i) l (𝓝 (x i))) (cluster : C → T → ℝ)
    (inside : ∀ i, Tendsto (cluster i) l (𝓝 0)) (i j : O) (sameSide : 0 < x i*x j)
    (paired : beforeCount x (x i)/2 = beforeCount x (x j)/2) (even : Even (Fintype.card C)) :
    ∀ᶠ e in l, let row := Sum.elim (fun o => far o e) (fun k => cluster k e)
               beforeCount row (far i e)/2 = beforeCount row (far j e)/2 := by
  obtain ⟨z,hz⟩ := even
  have a : x i ≠ 0 := left_ne_zero_of_mul (ne_of_gt sameSide)
  have b : x j ≠ 0 := right_ne_zero_of_mul (ne_of_gt sameSide)
  filter_upwards [rank_on_copy x inj far lim cluster inside i a,
    rank_on_copy x inj far lim cluster inside j b] with e hi hj
  dsimp only
  rw [hi,hj]
  rcases mul_pos_iff.mp sameSide with ⟨l,r⟩|⟨l,r⟩
  · simp only [l,r,if_true,hz]; omega
  · simp only [not_lt.mpr l.le,not_lt.mpr r.le,if_false,add_zero]; exact paired

noncomputable def strandIndex {r : ℕ} (s : ℝ) (i : Fin r) : ℕ :=
  if 0 < s then i.val else r-1-i.val

theorem slope_rank {r : ℕ} (a : Fin r → ℝ) (inc : StrictMono a)
    (s : ℝ) (nz : s ≠ 0) (i : Fin r) :
    beforeCount (fun j => a j*s) (a i*s) = strandIndex s i := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · have eq : beforeCount (fun j => a j*s) (a i*s) =
        (Finset.univ.filter (fun j => a i < a j)).card := by
      unfold beforeCount
      congr 1
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h; by_contra! g; exact (not_lt_of_ge (mul_le_mul_of_nonpos_right g neg.le)) h
      · intro h; exact mul_lt_mul_of_neg_right h neg
    have total := rank_reverse_sum a inc.injective i
    rw [beforeCount_entry a inc,Fintype.card_fin] at total
    rw [eq]; simp only [strandIndex,not_lt.mpr neg.le,if_false]; omega
  · rw [rank_of_comparisons (fun j => a j*s) a (a i*s) (a i)
      (fun j => mul_lt_mul_iff_left₀ pos),beforeCount_entry a inc]
    simp [strandIndex,pos]

theorem bank_ranks {X : Type} [Fintype X] {r : ℕ} (outside : X → ℝ)
    (m b : ℝ) (a d : Fin r → ℝ) (inc : StrictMono a)
    (hm : m ≠ 0) (hb : b ≠ 0) (away : ∀ i, outside i ≠ -b/m) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, thinRank outside m b a d i e =
      beforeCount outside (-b/m) + strandIndex ((-b/m)/m) i := by
  let s := (-b/m)/m
  have nz : s ≠ 0 := div_ne_zero (div_ne_zero (neg_ne_zero.mpr hb) hm) hm
  have fn : (fun j => a j*(-b/m)/m) = (fun j => a j*s) := funext fun _ => mul_div_assoc _ _ _
  have inj : Function.Injective (fun j => a j*(-b/m)/m) := by
    rw [fn]; exact (mul_left_injective₀ nz).comp inc.injective
  rw [Filter.eventually_all]
  intro i; filter_upwards [transverse_cluster outside m b a d i hm away inj] with e h
  change beforeCount _ _ = _
  rw [h,fn,mul_div_assoc,slope_rank a inc _ nz]

theorem connector {r : ℕ} (odd : Odd r) (s : ℝ) (nz : s ≠ 0)
    (u : ℕ) (i j : Fin r) (step : i.val+1=j.val) :
    (u+strandIndex s i)/2 = (u+strandIndex s j)/2 ↔ 0 < s*direction (u+i.val) := by
  have hj := j.isLt
  obtain ⟨k,hk⟩ := odd
  rcases lt_or_gt_of_ne nz with neg|pos <;> by_cases z : (u+i.val)%2=0
  · simp [strandIndex,direction,z,not_lt.mpr neg.le]; omega
  · simp [strandIndex,not_lt.mpr neg.le,direction,z,neg]; omega
  · simp [strandIndex,pos,direction,z]; omega
  · simp [strandIndex,pos,direction,z,not_lt.mpr pos.le]; omega

/-- Rungs connect the two ends of each copy. One connecting bank for each
two successive copies already suffices for connectivity. -/
theorem ladder_reachable {r : ℕ} (R : Fin r × Bool → Fin r × Bool → Prop)
    (sym : ∀ x y, R x y → R y x) (rung : ∀ i, R (i,false) (i,true))
    (bridge : ∀ i j : Fin r, i.val+1=j.val → ∃ b, R (i,b) (j,b)) :
    ∀ x y, Relation.ReflTransGen R x y := by
  have within (i : Fin r) (b d : Bool) : Relation.ReflTransGen R (i,b) (i,d) := by
    cases b <;> cases d
    · exact .refl
    · exact .single (rung _)
    · exact .single (sym _ _ (rung _))
    · exact .refl
  rintro ⟨i,b⟩ ⟨j,d⟩
  have positive := Nat.zero_lt_of_lt i.isLt
  let start : Fin r := ⟨0,positive⟩
  have path (k : ℕ) (hk : k<r) : Relation.ReflTransGen R (start,false) (⟨k,hk⟩,false) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      let prev : Fin r := ⟨k,by omega⟩
      let next : Fin r := ⟨k+1,hk⟩
      obtain ⟨side,edge⟩ := bridge prev next rfl
      exact (((ih prev.isLt).trans (within prev false side)).tail edge).trans (within next side false)
  have rev {x y} (p : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head (sym _ _ e)
  exact ((within i b false).trans (rev (path i.val i.isLt))).trans
    ((path j.val j.isLt).trans (within j false d))

def bundleEdges {r : ℕ} (rank : Bool → Fin r → ℕ) (p q : Fin r × Bool) : Prop :=
  (p.1=q.1 ∧ p.2≠q.2) ∨
    (p.2=q.2 ∧ p.1≠q.1 ∧ rank p.2 p.1/2=rank q.2 q.1/2)

theorem bundle_by_ranks {r : ℕ} (odd : Odd r) (s t : ℝ) (u v : ℕ)
    (opposite : (s*direction u)*(t*direction v)<0)
    (rank : Bool → Fin r → ℕ) (left : ∀ i, rank false i=u+strandIndex s i)
    (right : ∀ i, rank true i=v+strandIndex t i) :
    ∀ p q, Relation.ReflTransGen (bundleEdges rank) p q := by
  have hs : s ≠ 0 := by intro eq; simp [eq] at opposite
  have ht : t ≠ 0 := by intro eq; simp [eq] at opposite
  apply ladder_reachable
  · rintro ⟨i,b⟩ ⟨j,c⟩ (⟨eq,ne⟩|⟨eq,ne,same⟩)
    · exact Or.inl ⟨eq.symm,ne.symm⟩
    · exact Or.inr ⟨eq.symm,ne.symm,same.symm⟩
  · exact fun _ => Or.inl ⟨rfl,Bool.false_ne_true⟩
  · intro i j inc
    have ne : i ≠ j := by intro h; rw [h] at inc; omega
    have prod : (s*direction (u+i.val))*(t*direction (v+i.val))<0 := by
      rw [direction_add,direction_add]
      have eq : (s*(direction u*direction i.val))*(t*(direction v*direction i.val)) =
          (s*direction u)*(t*direction v)*(direction i.val*direction i.val) := by ring
      rwa [eq,direction_square,mul_one]
    rcases mul_neg_iff.mp prod with h|h
    · refine ⟨false,Or.inr ⟨rfl,ne,?_⟩⟩
      change rank false i/2=rank false j/2
      rw [left,left]; exact (connector odd s hs u i j inc).mpr h.1
    · refine ⟨true,Or.inr ⟨rfl,ne,?_⟩⟩
      change rank true i/2=rank true j/2
      rw [right,right]; exact (connector odd t ht v i j inc).mpr h.2

/-- The connectivity conclusion now uses the ranks of the intersections of
two actual transverse lines with every inserted straight line. -/
theorem actual_bundle_connected {X Z : Type} [Fintype X] [Fintype Z] {r : ℕ}
    (left : X → ℝ) (right : Z → ℝ) (m b h c : ℝ) (a d : Fin r → ℝ) (inc : StrictMono a)
    (odd : Odd r) (hm : m ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0)
    (awayL : ∀ i, left i ≠ -b/m) (awayR : ∀ i, right i ≠ -c/h)
    (sameSide : 0 < (-b/m)*(-c/h))
    (opposite : (m*direction (beforeCount left (-b/m)))*(h*direction (beforeCount right (-c/h)))<0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), let rank : Bool → Fin r → ℕ := fun bank i =>
      if bank then thinRank right h c a d i e else thinRank left m b a d i e
      ∀ p q, Relation.ReflTransGen (bundleEdges rank) p q := by
  filter_upwards [bank_ranks left m b a d inc hm hb awayL,bank_ranks right h c a d inc hh hc awayR]
    with e l rr
  apply bundle_by_ranks odd ((-b/m)/m) ((-c/h)/h) _ _ _ _ l rr
  let dl := direction (beforeCount left (-b/m))
  let dr := direction (beforeCount right (-c/h))
  have eq : ((-b/m/m)*dl)*((-c/h/h)*dr) =
      (((-b/m)*(-c/h))/(m*h)^2)*((m*dl)*(h*dr)) := by field_simp
  rw [eq]; exact mul_neg_of_pos_of_neg (div_pos sameSide (sq_pos_of_ne_zero (mul_ne_zero hm hh))) opposite

end EvenOrderGeometry.Normalized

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

/-! The rank on the full transverse row is the rank in the odd bundle,
with every other old retained crossing and the fixed vertical line included.
On each inserted graph the ranks of the remote ends are separated from the
central block. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O I : Type}

noncomputable def remoteCoord (p : LineMatching O) (m b : O → ℝ) (o : O) :
    Option (p.Others o) → ℝ
  | none => 0
  | some q => abscissa m b o q.val

theorem away_remote (p : LineMatching O) (m b : O → ℝ)
    (v : Valid fun j => (oldSlopes m j,oldSlopes b j)) (o : O) (u : Option (p.Others o)) :
    remoteCoord p m b o u ≠ -b o/m o := by
  cases u with
  | none =>
    exact (div_ne_zero (neg_ne_zero.mpr (v.offset (some o) none (by simp)))
      (v.slope (some o) none (by simp))).symm
  | some q => exact (old_separation m b v o q.val q.property.1.symm).symm

theorem old_transverse [Fintype O] (p : LineMatching O) (m b : O → ℝ) (o : O) (j : Sum O Bool) :
    (p.sum axes).rowRank (oldCoord m b) (.inl o) j =
      beforeCount (remoteCoord p m b o) (oldCoord m b (.inl o) j) +
      if -b o/m o < oldCoord m b (.inl o) j then 1 else 0 := by
  classical
  rw [p.left_rank,beforeCount_bool,beforeCount_option]
  generalize oldCoord m b (.inl o) j = s
  simp only [remoteCoord,oldCoord]
  by_cases h : 0<s <;> by_cases g : -b o/m o<s <;> simp only [h,g,if_true,if_false] <;> omega

theorem full_transverse [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) (o : O) (j : Sum O (Option I)) :
    (p.sum t).rowRank (newCoord m b a d e) (.inl o) j =
      beforeCount (Sum.elim (remoteCoord p m b o) (fun i => transverseAt m b a d o i e))
        (newCoord m b a d e (.inl o) j) := by
  classical
  rw [p.left_rank,rank_sum,beforeCount_option,beforeCount_option]
  generalize newCoord m b a d e (.inl o) j = s
  simp only [newCoord,remoteCoord]
  by_cases h : 0<s <;> simp only [h,if_true,if_false] <;> omega

theorem full_bank [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) (o : O) (i : I) :
    (p.sum t).rowRank (newCoord m b a d e) (.inl o) (.inr (some i)) =
      thinRank (remoteCoord p m b o) (m o) (b o) a d i e :=
  full_transverse .. 

theorem separated_on_pivot (m b : O → ℝ) (v : Valid fun j => (oldSlopes m j,oldSlopes b j)) :
    Function.Injective (fun o => -b o/m o) := by
  intro o q eq
  by_contra ne
  have h := v.noTriple (some none) (some (some o)) (some (some q)) (by simp) (by simp)
    (by simpa using ne)
  apply h
  simpa [line,crossing,meet,abscissa,coord,oldSlopes,div_neg,neg_div] using eq

theorem full_copy [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (m b : O → ℝ) (a d : I → ℝ) (v : Valid fun j => (oldSlopes m j,oldSlopes b j))
    (o q : O) (i : I) (same : 0<(-b o/m o)*(-b q/m q))
    (paired : beforeCount (fun h => -b h/m h) (-b o/m o)/2 =
      beforeCount (fun h => -b h/m h) (-b q/m q)/2)
    (even : Even (Nat.card (t.Others (some i)))) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      (p.sum t).rowRank (newCoord m b a d e) (.inr (some i)) (.inl o)/2 =
      (p.sum t).rowRank (newCoord m b a d e) (.inr (some i)) (.inl q)/2 := by
  classical
  let _ : DecidableEq (Option I) := Classical.decEq _
  let remote := fun h e => transverseAt m b a d h i e
  let model := fun k : t.Others (some i) => crossing a d (some i) k.val
  let near := fun k (e : ℝ) => e * model k
  have lim (h : O) : Tendsto (remote h) (𝓝[>] (0:ℝ)) (𝓝 (-b h/m h)) :=
    (LineReplacement.crossing_limit _ _ _ _ (v.slope (some h) none (by simp))).mono_left nhdsWithin_le_nhds
  have limN (k) : Tendsto (near k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun e : ℝ => e * model k) 0 := by fun_prop
    simpa [near] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have h := copied_side (fun h => -b h/m h) (separated_on_pivot m b v) remote lim near limN o q same paired (by rw [←Nat.card_eq_fintype_card]; exact even)
  filter_upwards [h] with e h
  rw [p.right_rank,p.right_rank]
  simp only [rank_sum] at h
  exact h

end EvenOrderGeometry.Normalized

/-! An arbitrary even row has a partner for each point. If its cut at the
origin has odd rank, a uniquely positioned pair straddles the origin. These
facts produce the two exterior endpoints of the central path. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem paired_port {O : Type} [Fintype O] (f : O → ℝ) (distinct : Function.Injective f)
    (even : Even (Fintype.card O)) (o : O) :
    ∃ q, o≠q ∧ beforeCount f (f o)/2=beforeCount f (f q)/2 := by
  obtain ⟨s,hs⟩ := even
  obtain ⟨e,inc⟩ := GeneralPosition.sorted_enumeration f distinct (k:=2*s) (by omega)
  let rank (j : Fin (2*s)) : beforeCount f (f (e j)) = j.val :=
    (beforeCount_reindex e f _).symm.trans (beforeCount_entry _ inc j)
  obtain ⟨j,rfl⟩ := e.surjective o
  let t := LineReplacement.adjacentIndex j
  refine ⟨e t,e.injective.ne (LineReplacement.adjacentIndex_ne j).symm,?_⟩
  rw [rank,rank]
  unfold t LineReplacement.adjacentIndex
  split <;> dsimp <;> omega

theorem vertical_ports {O : Type} [Fintype O] (f : O → ℝ) (distinct : Function.Injective f)
    (even : Even (Fintype.card O)) (away : ∀ o, f o ≠ 0) (enter : beforeCount f 0%2=1) :
    ∃ o q, f o < 0 ∧ 0 < f q ∧ beforeCount f (f o)/2=beforeCount f (f q)/2 := by
  classical
  obtain ⟨e,inc⟩ := GeneralPosition.sorted_enumeration f distinct rfl
  have rank (j : Fin (Fintype.card O)) : beforeCount f (f (e j))=j.val :=
    (beforeCount_reindex e f _).symm.trans (beforeCount_entry _ inc j)
  let cut := beforeCount f 0
  have bound : cut ≤ Fintype.card O := by
    change (Finset.univ.filter _).card ≤ Fintype.card O
    exact (Finset.card_filter_le ..).trans_eq Finset.card_univ
  obtain ⟨k,hk⟩ := even
  have oc : cut%2=1 := enter
  let l : Fin (Fintype.card O) := ⟨cut-1,by omega⟩
  let r : Fin (Fintype.card O) := ⟨cut,by omega⟩
  refine ⟨e l,e r,?_,?_,?_⟩
  · by_contra! no
    have h := beforeCount_monotone f no
    change cut ≤ _ at h
    rw [rank] at h
    change cut ≤ cut-1 at h; omega
  · rcases lt_or_gt_of_ne (away (e r)) with neg|pos
    · have h := beforeCount_lt_at f (e r) 0 neg
      rw [rank] at h; exact (Nat.lt_irrefl cut h).elim
    · exact pos
  · rw [rank,rank]; change (cut-1)/2=cut/2; omega

end EvenOrderGeometry.Normalized

/-! Exact finite certificates for the central path, in the normalized
coordinates used by the substitution. The checks use rational coordinates.
The interpretation theorem identifies their integer ranks with real ones. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

variable {I L : Type}

def rationalCoord (lines : I → ℚ × ℚ) : Option I → Option I → ℚ
  | none, none => 0
  | none, some i => (lines i).2
  | some _, none => 0
  | some i, some j => ((lines j).2-(lines i).2)/((lines i).1-(lines j).1)

theorem rationalCoord_cast (lines : I → ℚ × ℚ) (i j : Option I) :
    (rationalCoord lines i j : ℝ) =
      crossing (fun k => (lines k).1) (fun k => (lines k).2) i j := by
  cases i <;> cases j <;> simp [rationalCoord,crossing,line,coord,meet,abscissa]

def rationalRank [Fintype L] [DecidableEq L] (mate : L → L) (c : L → L → ℚ) (i j : L) : ℕ :=
  (Finset.univ.filter fun k => k ≠ i ∧ k ≠ mate i ∧ c i k < c i j).card

theorem rationalRank_real [Fintype L] [eqL : DecidableEq L] (t : LineMatching L) (c : L → L → ℚ)
    (i j : L) : t.rowRank (fun h k => (c h k : ℝ)) i j = rationalRank t.mate c i j := by
  have replaceEq : eqL = Classical.decEq L := Subsingleton.elim _ _
  subst eqL
  classical
  let _ : DecidableEq L := Classical.decEq _
  unfold LineMatching.rowRank beforeCount rationalRank
  apply Finset.card_bij (fun (v : t.Others i) _ => v.val)
  · intro v hv
    have h : (c i v.val : ℝ) < (c i j : ℝ) := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.property.1,v.property.2,by exact_mod_cast h⟩
  · intro x _ y _; exact Subtype.ext
  · intro k hk
    obtain ⟨_,ki,km,lt⟩ := Finset.mem_filter.mp hk
    refine ⟨⟨k,ki,km⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    change (c i k : ℝ) < (c i j : ℝ)
    exact_mod_cast lt

theorem model_rank [Fintype I] [DecidableEq I] (t : LineMatching (Option I)) (lines : I → ℚ × ℚ)
    (i j : Option I) : t.rowRank (crossing (fun k => (lines k).1) (fun k => (lines k).2)) i j =
      rationalRank t.mate (rationalCoord lines) i j := by
  have eq : crossing (fun k => (lines k).1) (fun k => (lines k).2) =
      (fun i j => (rationalCoord lines i j : ℝ)) := by
    funext i j; exact (rationalCoord_cast lines i j).symm
  rw [eq,rationalRank_real]

def directedStep {L : Type} (rank : L → L → ℕ) (x y : L × L) : Prop :=
  y=x.swap ∨ (x.1=y.1 ∧ x.2≠y.2 ∧ rank x.1 x.2/2=rank y.1 y.2/2)

instance {L : Type} [DecidableEq L] (rank : L → L → ℕ) (x y : L × L) :
    Decidable (directedStep rank x y) := by unfold directedStep; infer_instance

theorem directedStep_symm {L : Type} (rank : L → L → ℕ) {x y : L × L} :
    directedStep rank x y → directedStep rank y x := by
  rintro (rfl|⟨row,ne,rank⟩)
  · exact Or.inl (Prod.swap_swap _).symm
  · exact Or.inr ⟨row.symm,ne.symm,rank.symm⟩

def openRank [Fintype I] [DecidableEq I] (mate : Option I → Option I) (lines : I → ℚ × ℚ)
    (i j : Option I) : ℕ := entryOffset i + rationalRank mate (rationalCoord lines) i j

/-- Every directed occurrence of each retained crossing appears in the path.
Adjacent entries either flip their common corner or traverse a paired side. -/
def modelCheck [Fintype I] [DecidableEq I] {k : ℕ}
    (mate : Option I → Option I) (lines : I → ℚ × ℚ) (walk : Fin k → Option I × Option I) : Prop :=
  (∀ i, ¬(openRank mate lines i (mate i)%2=1 ∧ openRank mate lines (mate i) i%2=1)) ∧
  (∀ h, (walk h).1 ≠ (walk h).2 ∧ (walk h).2 ≠ mate (walk h).1) ∧
  (∀ x y, x ≠ y → y ≠ mate x → ∃ h, walk h=(x,y)) ∧
  (∀ h j : Fin k, h.val+1=j.val → directedStep (openRank mate lines) (walk h) (walk j))

instance [Fintype I] [DecidableEq I] {k : ℕ} (mate : Option I → Option I)
    (lines : I → ℚ × ℚ) (walk : Fin k → Option I × Option I) :
    Decidable (modelCheck mate lines walk) := by unfold modelCheck; infer_instance

theorem model_safe [Fintype I] [DecidableEq I] {k : ℕ} (t : LineMatching (Option I))
    (lines : I → ℚ × ℚ) (walk : Fin k → Option I × Option I) (checked : modelCheck t.mate lines walk) :
    openSafe t (crossing (fun k => (lines k).1) (fun k => (lines k).2)) := by
  intro i
  rw [model_rank,model_rank]
  exact checked.1 i

theorem walk_connected {A : Type} {k : ℕ} (walk : Fin k → A) (R : A → A → Prop)
    (sym : ∀ x y, R x y → R y x) (surj : Function.Surjective walk)
    (step : ∀ i j : Fin k, i.val+1=j.val → R (walk i) (walk j)) :
    ∀ x y, Relation.ReflTransGen R x y := by
  intro x y
  obtain ⟨i,rfl⟩ := surj x
  obtain ⟨j,rfl⟩ := surj y
  let start : Fin k := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have path (n : ℕ) (h : n<k) : Relation.ReflTransGen R (walk start) (walk ⟨n,h⟩) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      let p : Fin k := ⟨n,by omega⟩
      exact (ih p.isLt).tail (step p ⟨n+1,h⟩ rfl)
  have back {v w : A} (p : Relation.ReflTransGen R v w) : Relation.ReflTransGen R w v := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head (sym _ _ e)
  exact (back (path i.val i.isLt)).trans (path j.val j.isLt)

theorem model_connected [Fintype I] [DecidableEq I] {k : ℕ} (t : LineMatching (Option I))
    (lines : I → ℚ × ℚ) (walk : Fin k → Option I × Option I) (checked : modelCheck t.mate lines walk) :
    ∀ x y : t.Dart, Relation.ReflTransGen
      (fun u v : t.Dart => directedStep (openRank t.mate lines) u.val v.val) x y := by
  let w := fun h => (⟨walk h,checked.2.1 h⟩ : t.Dart)
  apply walk_connected w
  · exact fun _ _ => directedStep_symm _
  · intro x
    obtain ⟨h,eq⟩ := checked.2.2.1 x.val.1 x.val.2 x.property.1 x.property.2
    exact ⟨h,Subtype.ext eq⟩
  · exact checked.2.2.2

end EvenOrderGeometry.Normalized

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

/-! The center of each thin replacement is one connected path. Both finite
certificates use the actual normalized rational line equations and include
all orientations of every retained corner. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

def threeRational : Fin 3 → ℚ × ℚ :=
  ![(1/3, -22/3), (1/2, 19), (1, -22)]

def threeMatching : LineMatching (Option (Fin 3)) where
  mate
    | none => some 2
    | some i => (![some 1, some 0, none] : Fin 3 → Option (Fin 3)) i
  inv := by unfold Function.Involutive; decide
  free := by decide

def threeWalk : Fin 8 → Option (Fin 3) × Option (Fin 3) :=
  ![(none, some 0), (some 0, none), (some 0, some 2), (some 2, some 0), (some 2, some 1), (some 1, some 2), (some 1, none), (none, some 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem three_model : modelCheck threeMatching.mate threeRational threeWalk := by decide +kernel

theorem three_coefficients (i : Fin 3) :
    (threeLines i).1 = ((threeRational i).1 : ℝ) ∧
    (threeLines i).2 = ((threeRational i).2 : ℝ) := by
  fin_cases i <;> norm_num [threeLines,threeRational]

def fiveRational : Fin 5 → ℚ × ℚ :=
  ![(1/5, 2), (1/4, 10), (1/3, -1), (1/2, 23), (1, 47)]

def fiveMatching : LineMatching (Option (Fin 5)) where
  mate
    | none => some 4
    | some i => (![some 2, some 3, some 0, some 1, none] : Fin 5 → Option (Fin 5)) i
  inv := by unfold Function.Involutive; decide
  free := by decide

def fiveWalk : Fin 24 → Option (Fin 5) × Option (Fin 5) :=
  ![(none, some 2), (some 2, none), (some 2, some 1), (some 1, some 2), (some 1, none), (none, some 1), (none, some 0), (some 0, none), (some 0, some 4), (some 4, some 0), (some 4, some 2), (some 2, some 4), (some 2, some 3), (some 3, some 2), (some 3, some 0), (some 0, some 3), (some 0, some 1), (some 1, some 0), (some 1, some 4), (some 4, some 1), (some 4, some 3), (some 3, some 4), (some 3, none), (none, some 3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem five_model : modelCheck fiveMatching.mate fiveRational fiveWalk := by decide +kernel

theorem five_coefficients (i : Fin 5) :
    (fiveLines i).1 = ((fiveRational i).1 : ℝ) ∧
    (fiveLines i).2 = ((fiveRational i).2 : ℝ) := by
  fin_cases i <;> norm_num [fiveLines,fiveRational]

end EvenOrderGeometry.Normalized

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

/-! A path in the graph of the replacement strands gives a path in the
actual retained-crossing graph of the whole arrangement. Rungs use an
inserted graph and bank joins use an old transverse. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology
variable {O I : Type}

def mixedDart (p : LineMatching O) (t : LineMatching (Option I)) (o : O) (i : I) : (p.sum t).Dart :=
  ⟨(.inl o,.inr (some i)),by simp [LineMatching.sum]⟩

theorem flip_twice {L : Type} (t : LineMatching L) (x : t.Dart) : t.flip (t.flip x) = x := by
  apply Subtype.ext; rfl

theorem join_on_other {L : Type} [Fintype L] (t : LineMatching L) (c : L → L → ℝ) (x y : t.Dart)
    (row : x.val.2=y.val.2) (different : x.val.1≠y.val.1)
    (rank : t.rowRank c x.val.2 x.val.1/2 = t.rowRank c y.val.2 y.val.1/2) :
    Relation.ReflTransGen (t.move c) x y := by
  have a : t.move c x (t.flip x) := Or.inl rfl
  have b : t.move c (t.flip x) (t.flip y) := Or.inr ⟨row,different,rank⟩
  have d : t.move c (t.flip y) y := Or.inl (flip_twice t y).symm
  exact ((Relation.ReflTransGen.single a).tail b).tail d

open Classical in
theorem full_bundle_connected [Fintype O] {r : ℕ}
    (p : LineMatching O) (t : LineMatching (Option (Fin r))) (m b : O → ℝ) (a d : Fin r → ℝ)
    (v : Valid fun j => (oldSlopes m j,oldSlopes b j)) (inc : StrictMono a) (odd : Odd r)
    (even : ∀ i : Fin r, Even (Nat.card (t.Others (some i)))) (gap : beforeCount (fun h => -b h/m h) 0%2=0)
    (o q : O) (diff : o ≠ q)
    (paired : beforeCount (fun h => -b h/m h) (-b o/m o)/2 =
      beforeCount (fun h => -b h/m h) (-b q/m q)/2)
    (opposite : (m o*direction (beforeCount (remoteCoord p m b o) (-b o/m o)))*
      (m q*direction (beforeCount (remoteCoord p m b q) (-b q/m q))) < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), let nc := newCoord m b a d e
      let port := fun x : Fin r × Bool => mixedDart p t (if x.2 then q else o) x.1
      ∀ x y, Relation.ReflTransGen ((p.sum t).move nc) (port x) (port y) := by
  classical
  have hm (u : O) : m u ≠ 0 := v.slope (some u) none (by simp)
  have hb (u : O) : b u ≠ 0 := v.offset (some u) none (by simp)
  have same := gap_separates_sides (fun u => -b u/m u) o q
    (fun u => div_ne_zero (neg_ne_zero.mpr (hb u)) (hm u)) gap paired
  have rung := Filter.eventually_all.mpr fun i : Fin r =>
    full_copy p t m b a d v o q i same paired (even i)
  have bundle := actual_bundle_connected (remoteCoord p m b o) (remoteCoord p m b q)
    (m o) (b o) (m q) (b q) a d inc odd (hm o) (hb o) (hm q) (hb q)
    (away_remote p m b v o) (away_remote p m b v q) same opposite
  filter_upwards [rung,bundle] with e run all
  let nc := newCoord m b a d e
  let port := fun x : Fin r × Bool => mixedDart p t (if x.2 then q else o) x.1
  let ranks : Bool → Fin r → ℕ := fun bank i => if bank then thinRank (remoteCoord p m b q)
    (m q) (b q) a d i e else thinRank (remoteCoord p m b o) (m o) (b o) a d i e
  change ∀ x y, Relation.ReflTransGen ((p.sum t).move nc) (port x) (port y)
  intro x y
  change ∀ x y, Relation.ReflTransGen (bundleEdges ranks) x y at all
  apply Relation.ReflTransGen.lift' port _ _ _ (all x y)
  rintro ⟨i,h⟩ ⟨j,g⟩ (⟨ij,hg⟩|⟨hg,ij,rank⟩)
  · change i=j at ij
    change h≠g at hg
    subst j
    cases h <;> cases g <;> try contradiction
    · exact join_on_other (p.sum t) nc _ _ rfl (fun eq => diff (Sum.inl.inj eq)) (run i)
    · exact join_on_other (p.sum t) nc _ _ rfl (fun eq => diff.symm (Sum.inl.inj eq)) (run i).symm
  · change h=g at hg
    change i≠j at ij
    subst g
    apply Relation.ReflTransGen.single
    refine Or.inr ⟨rfl,fun h => ij (Option.some.inj (Sum.inr.inj h)),?_⟩
    cases h <;> simp only [ranks,port,mixedDart,Bool.false_eq_true,if_false,if_true,nc,full_bank] at rank ⊢ <;> exact rank

end EvenOrderGeometry.Normalized

/-! Coverage of all crossings after a thin replacement. An old crossing
with the removed line has one representative on each strand. Crossings
of two local lines belong to the central path. This accounts for the new
vertices when lifting the entire old cycle. -/

namespace EvenOrderGeometry.Normalized
variable {O I : Type}

def liftLabel (base : I) : Sum O Bool → Sum O (Option I)
  | .inl o => .inl o
  | .inr false => .inr none
  | .inr true => .inr (some base)

theorem liftLabel_injective (base : I) : Function.Injective (liftLabel (O:=O) base) := by
  rintro (o|(_|_)) (q|(_|_)) h <;> simp_all [liftLabel]

def liftDart (p : LineMatching O) (t : LineMatching (Option I)) (base : I) (x : (p.sum axes).Dart) :
    (p.sum t).Dart := by
  refine ⟨(liftLabel base x.val.1,liftLabel base x.val.2),(liftLabel_injective base).ne x.property.1,?_⟩
  rcases x with ⟨⟨o|u,q|v⟩,ne,diff⟩
  · exact fun h => diff (congrArg Sum.inl (Sum.inl.inj h))
  · cases v <;> simp [liftLabel,LineMatching.sum]
  · cases u <;> simp [liftLabel,LineMatching.sum]
  · cases u <;> cases v <;> first | exact (ne rfl).elim | exact (diff rfl).elim

def verticalDart (p : LineMatching O) (t : LineMatching (Option I)) (o : O) : (p.sum t).Dart :=
  ⟨(.inl o,.inr none),by simp [LineMatching.sum]⟩

def oldAxisDart (p : LineMatching O) (o : O) (pivot : Bool) : (p.sum axes).Dart :=
  ⟨(.inl o,.inr pivot),by simp [LineMatching.sum]⟩

theorem flip_symmetric {L : Type} [Fintype L] (t : LineMatching L) (c : L → L → ℝ) {x y : t.Dart} :
    t.move c x y → t.move c y x := by
  rintro (rfl|⟨eq,ne,same⟩)
  · exact Or.inl (flip_twice t x).symm
  · exact Or.inr ⟨eq.symm,ne.symm,same.symm⟩

theorem reverse_path {L : Type} [Fintype L] (t : LineMatching L) (c : L → L → ℝ) {x y : t.Dart}
    (h : Relation.ReflTransGen (t.move c) x y) : Relation.ReflTransGen (t.move c) y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head (flip_symmetric t c e)

theorem flipped_path {L : Type} [Fintype L] (t : LineMatching L) (c : L → L → ℝ) {x y : t.Dart}
    (h : Relation.ReflTransGen (t.move c) x y) :
    Relation.ReflTransGen (t.move c) (t.flip x) (t.flip y) := by
  have a : t.move c (t.flip x) x := Or.inl (flip_twice t x).symm
  have b : t.move c y (t.flip y) := Or.inl rfl
  exact (h.head a).tail b

theorem every_crossing_covered [Fintype O] [Fintype I]
    (p : LineMatching O) (t : LineMatching (Option I)) (base : I)
    (c : Sum O (Option I) → Sum O (Option I) → ℝ)
    (copies : ∀ o i, Relation.ReflTransGen ((p.sum t).move c) (mixedDart p t o i) (mixedDart p t o base))
    (center : ∀ x : t.Dart, ∃ o, Relation.ReflTransGen ((p.sum t).move c) (centralDart p t x) (verticalDart p t o)) :
    ∀ v : (p.sum t).Dart, ∃ u : (p.sum axes).Dart, Relation.ReflTransGen ((p.sum t).move c) v
      (liftDart p t base u) := by
  rintro ⟨⟨o|i,q|j⟩,ne,diff⟩
  · have a : o ≠ q := fun eq => ne (congrArg Sum.inl eq)
    have b : q ≠ p.mate o := fun eq => diff (congrArg Sum.inl eq)
    exact ⟨⟨(.inl o,.inl q),fun eq => a (Sum.inl.inj eq),fun eq => b (Sum.inl.inj eq)⟩,.refl⟩
  · cases j with
    | none => exact ⟨oldAxisDart p o false,.refl⟩
    | some j => exact ⟨oldAxisDart p o true,copies o j⟩
  · cases i with
    | none => exact ⟨(p.sum axes).flip (oldAxisDart p q false),.refl⟩
    | some i => exact ⟨(p.sum axes).flip (oldAxisDart p q true),flipped_path _ _ (copies q i)⟩
  · let v : t.Dart := ⟨(i,j),fun h => ne (congrArg Sum.inr h),fun h => diff (congrArg Sum.inr h)⟩
    obtain ⟨o,path⟩ := center v
    exact ⟨oldAxisDart p o false,path⟩

/-- A checked path for every old paired interval, plus the two verified
coverage conditions, suffices for connectivity of the whole enlarged graph. -/
theorem assemble_cycle [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (base : I) (old : Sum O Bool → Sum O Bool → ℝ) (new : Sum O (Option I) → Sum O (Option I) → ℝ)
    (conn : ∀ x y, Relation.ReflTransGen ((p.sum axes).move old) x y)
    (copies : ∀ o i, Relation.ReflTransGen ((p.sum t).move new) (mixedDart p t o i) (mixedDart p t o base))
    (center : ∀ x : t.Dart, ∃ o, Relation.ReflTransGen ((p.sum t).move new) (centralDart p t x) (verticalDart p t o))
    (edges : ∀ x y : (p.sum axes).Dart, x.val.1=y.val.1 → x.val.2≠y.val.2 →
      (p.sum axes).rowRank old x.val.1 x.val.2/2=(p.sum axes).rowRank old y.val.1 y.val.2/2 →
      Relation.ReflTransGen ((p.sum t).move new) (liftDart p t base x) (liftDart p t base y)) :
    ∀ x y, Relation.ReflTransGen ((p.sum t).move new) x y := by
  intro x y
  obtain ⟨a,pa⟩ := every_crossing_covered p t base new copies center x
  obtain ⟨b,pb⟩ := every_crossing_covered p t base new copies center y
  have h := Relation.ReflTransGen.lift' (liftDart p t base) (p:=(p.sum t).move new) (fun x y step => by
    rcases step with eq|⟨eq,ne,pair⟩
    · subst y
      apply Relation.ReflTransGen.single
      exact Or.inl (Subtype.ext rfl)
    · exact edges x y eq ne pair) a b (conn a b)
  exact (pa.trans h).trans (reverse_path _ _ pb)

end EvenOrderGeometry.Normalized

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

/-! The two normalized patches have the required extreme crossings on their
fixed vertical line. A fixed-point-free matching removes exactly two labels
from each row, including its own label. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem retained_count {L : Type} [Fintype L] (t : LineMatching L) (i : L) :
    Nat.card (t.Others i) = Fintype.card L-2 := by
  classical
  let s := (Finset.univ.erase i).erase (t.mate i)
  have eqv : t.Others i ≃ ↥s := Equiv.subtypeEquivRight fun j => by simp [s,and_comm]
  rw [Nat.card_congr eqv,Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold s
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨t.free i,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  omega

structure Center (r : ℕ) where
  lines : Fin r → ℚ × ℚ
  matching : LineMatching (Option (Fin r))
  length : ℕ
  walk : Fin length → Option (Fin r) × Option (Fin r)
  checked : modelCheck matching.mate lines walk
  inc : StrictMono fun i => ((lines i).1 : ℝ)
  valid : Valid fun i => (((lines i).1 : ℝ),((lines i).2 : ℝ))
  odd : Odd r
  first : Fin r
  last : Fin r
  keepFirst : some first ≠ matching.mate none
  keepLast : some last ≠ matching.mate none
  startRank : rationalRank matching.mate (rationalCoord lines) none (some first)=0
  endRank : rationalRank matching.mate (rationalCoord lines) none (some last)+1 = Nat.card (matching.Others none)

theorem Center.evenLocal {r : ℕ} (s : Center r) (i : Option (Fin r)) :
    Even (Nat.card (s.matching.Others i)) := by
  rw [retained_count,Fintype.card_option,Fintype.card_fin]
  obtain ⟨k,hk⟩ := s.odd
  exact ⟨k,by omega⟩

def threeCenter : Center 3 where
  lines := threeRational
  matching := threeMatching
  length := 8
  walk := threeWalk
  checked := three_model
  inc := by simpa only [←(three_coefficients _).1] using three_increasing
  valid := by
    convert three_general_position using 1
    funext i
    exact Prod.ext (three_coefficients i).1.symm (three_coefficients i).2.symm
  odd := by decide
  first := 0
  last := 1
  keepFirst := by decide
  keepLast := by decide
  startRank := by decide +kernel
  endRank := by rw [retained_count]; decide +kernel

def fiveCenter : Center 5 where
  lines := fiveRational
  matching := fiveMatching
  length := 24
  walk := fiveWalk
  checked := five_model
  inc := by simpa only [←(five_coefficients _).1] using five_increasing
  valid := by
    convert five_general_position using 1
    funext i
    exact Prod.ext (five_coefficients i).1.symm (five_coefficients i).2.symm
  odd := by decide
  first := 2
  last := 3
  keepFirst := by decide
  keepLast := by decide
  startRank := by decide +kernel
  endRank := by rw [retained_count]; decide +kernel

end EvenOrderGeometry.Normalized

/-! Every paired interval on an old transverse lifts to the full enlarged
graph, including the case when the interval ended at the removed line. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O I : Type}

def farLabel (p : LineMatching O) (o : O) : Option (p.Others o) → Sum O Bool
  | none => .inr false
  | some u => .inl u.val

def farDart (p : LineMatching O) (o : O) (u : Option (p.Others o)) : (p.sum axes).Dart :=
  ⟨(.inl o,farLabel p o u),by
    cases u with
    | none => simp [farLabel,LineMatching.sum]
    | some u => exact ⟨fun h => u.property.1 (Sum.inl.inj h).symm,fun h => u.property.2 (Sum.inl.inj h)⟩⟩

theorem old_far_coord (p : LineMatching O) (m b : O → ℝ) (o : O) (u : Option (p.Others o)) :
    oldCoord m b (.inl o) (farLabel p o u) = remoteCoord p m b o u := by cases u <;> rfl

theorem new_far_coord (p : LineMatching O) (m b : O → ℝ) (a d : I → ℝ) (base : I)
    (e : ℝ) (o : O) (u : Option (p.Others o)) :
    newCoord m b a d e (.inl o) (liftLabel base (farLabel p o u)) = remoteCoord p m b o u := by
  cases u <;> rfl

theorem paired_remote_same {A : Type} [Fintype A] (f : A → ℝ) (z : ℝ) (away : ∀ u, f u ≠ z)
    (i j : A) (paired : (beforeCount f (f i)+if z<f i then 1 else 0)/2 =
      (beforeCount f (f j)+if z<f j then 1 else 0)/2) : z < f i ↔ z < f j := by
  rcases lt_or_gt_of_ne (away i) with l|l <;> rcases lt_or_gt_of_ne (away j) with r|r
  · simp [not_lt.mpr l.le,not_lt.mpr r.le]
  · have a := beforeCount_lt_at f i z l
    have b := beforeCount_monotone f r.le
    simp only [r,not_lt.mpr l.le,if_true,if_false,add_zero] at paired
    omega
  · have a := beforeCount_lt_at f j z r
    have b := beforeCount_monotone f l.le
    simp only [l,not_lt.mpr r.le,if_true,if_false,add_zero] at paired
    omega
  · simp [l,r]

theorem far_edges [Fintype O] {r : ℕ} (p : LineMatching O) (t : LineMatching (Option (Fin r)))
    (base : Fin r) (m b : O → ℝ) (a d : Fin r → ℝ) (v : Valid fun j => (oldSlopes m j,oldSlopes b j))
    (odd : Odd r) (o : O) (i j : Option (p.Others o)) (different : farLabel p o i ≠ farLabel p o j)
    (paired : (p.sum axes).rowRank (oldCoord m b) (.inl o) (farLabel p o i)/2 =
      (p.sum axes).rowRank (oldCoord m b) (.inl o) (farLabel p o j)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (p.sum t).move (newCoord m b a d e)
      (liftDart p t base (farDart p o i)) (liftDart p t base (farDart p o j)) := by
  rw [old_transverse,old_transverse,old_far_coord,old_far_coord] at paired
  let f := remoteCoord p m b o
  have away := away_remote p m b v o
  have same := paired_remote_same f _ away i j paired
  filter_upwards [unchanged_edge f (m o) (b o) a d i j (v.slope (some o) none (by simp)) odd away same paired] with e h
  refine Or.inr ⟨rfl,(liftLabel_injective base).ne different,?_⟩
  change (p.sum t).rowRank (newCoord m b a d e) (.inl o) (liftLabel base (farLabel p o i))/2 =
    (p.sum t).rowRank (newCoord m b a d e) (.inl o) (liftLabel base (farLabel p o j))/2
  rw [full_transverse,full_transverse,new_far_coord,new_far_coord]
  exact h

theorem port_edges [Fintype O] {r : ℕ} (p : LineMatching O) (t : LineMatching (Option (Fin r)))
    (base : Fin r) (m b : O → ℝ) (a d : Fin r → ℝ) (v : Valid fun j => (oldSlopes m j,oldSlopes b j))
    (inc : StrictMono a) (odd : Odd r) (o : O) (j : Option (p.Others o))
    (paired : (p.sum axes).rowRank (oldCoord m b) (.inl o) (.inr true)/2 =
      (p.sum axes).rowRank (oldCoord m b) (.inl o) (farLabel p o j)/2) :
    ∃ i, ∀ᶠ e in 𝓝[>] (0:ℝ), (p.sum t).move (newCoord m b a d e)
      (mixedDart p t o i) (liftDart p t base (farDart p o j)) := by
  rw [old_transverse,old_transverse,old_far_coord] at paired
  change (beforeCount (remoteCoord p m b o) (-b o/m o) + if -b o/m o < -b o/m o then 1 else 0)/2 = _ at paired
  simp only [lt_irrefl,if_false,add_zero] at paired
  obtain ⟨i,hit⟩ := old_port_attaches (remoteCoord p m b o) j (m o) (b o) a d inc odd
    (v.slope (some o) none (by simp)) (v.offset (some o) none (by simp)) (away_remote p m b v o) paired
  refine ⟨i,?_⟩
  filter_upwards [hit] with e h
  refine Or.inr ⟨rfl,?_,?_⟩
  · cases j <;> simp [mixedDart,liftDart,farDart,farLabel,liftLabel]
  · change (p.sum t).rowRank (newCoord m b a d e) (.inl o) (.inr (some i))/2 =
      (p.sum t).rowRank (newCoord m b a d e) (.inl o) (liftLabel base (farLabel p o j))/2
    rw [full_bank,full_transverse,new_far_coord]
    exact h

end EvenOrderGeometry.Normalized

/-! From a marked arrangement to the connectivity and omission tests for
the entire enlarged arrangement. These conclusions quantify over all old
lines, all strands, and every new corner. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O : Type}

structure Frame (O : Type) [Fintype O] where
  matching : LineMatching O
  m : O → ℝ
  b : O → ℝ
  valid : Valid fun j => (oldSlopes m j,oldSlopes b j)
  even : Even (Fintype.card O)
  conn : ∀ x y, Relation.ReflTransGen ((matching.sum axes).move (oldCoord m b)) x y
  safe : (matching.sum axes).safe (oldCoord m b)
  vertical : beforeCount b 0%2=1
  gap : beforeCount (fun o => -b o/m o) 0%2=0
  opposite : ∀ o q : O, o≠q →
    beforeCount (fun h => -b h/m h) (-b o/m o)/2=beforeCount (fun h => -b h/m h) (-b q/m q)/2 →
    (m o*direction (beforeCount (remoteCoord matching m b o) (-b o/m o)))*
      (m q*direction (beforeCount (remoteCoord matching m b q) (-b q/m q))) < 0

noncomputable def Frame.enlarged [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) (e : ℝ) :=
  newCoord f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) e

theorem Frame.omission_test [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (f.matching.sum s.matching).safe (f.enlarged s e) :=
  replacement_safe f.matching s.matching f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid (by simpa using s.odd)
    f.safe f.vertical f.gap (model_safe _ _ _ s.checked)

theorem Frame.connected_copies [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ o (i j : Fin r), Relation.ReflTransGen
      ((f.matching.sum s.matching).move (f.enlarged s e))
      (mixedDart f.matching s.matching o i) (mixedDart f.matching s.matching o j) := by
  rw [Filter.eventually_all]; intro o
  obtain ⟨q,ne,pair⟩ := paired_port (fun h => -f.b h/f.m h) (separated_on_pivot _ _ f.valid) f.even o
  have h := full_bundle_connected f.matching s.matching f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.inc s.odd
    (fun i => s.evenLocal (some i)) f.gap o q ne pair (f.opposite o q ne pair)
  exact h.mono fun _ path i j => path (i,false) (j,false)

theorem Frame.center_covered [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x : s.matching.Dart, ∃ o, Relation.ReflTransGen
      ((f.matching.sum s.matching).move (f.enlarged s e)) (centralDart f.matching s.matching x)
      (verticalDart f.matching s.matching o) := by
  have zero (o : O) : f.b o≠0 := f.valid.offset (some o) none (by simp)
  have nz (o : O) : f.m o≠0 := f.valid.slope (some o) none (by simp)
  have inject : Function.Injective f.b := by
    intro o q eq
    by_contra ne
    exact f.valid.offset (some o) (some q) (by simpa using ne) eq
  obtain ⟨o,q,lo,hi,pair⟩ := vertical_ports f.b inject f.even zero f.vertical
  have h := splice_vertical f.matching s.matching f.m f.b s.lines s.walk s.checked nz zero
    f.gap s.first s.last s.keepFirst s.keepLast s.startRank s.endRank (s.evenLocal none) o q lo hi pair
  exact h.mono fun _ w x => ⟨o,w.2 x⟩

theorem transverse_darts (p : LineMatching O) (x : (p.sum axes).Dart) (o : O) (row : x.val.1=.inl o) :
    x = oldAxisDart p o true ∨ ∃ u, x = farDart p o u := by
  rcases x with ⟨⟨h,j⟩,ne,diff⟩
  change h=.inl o at row
  subst h
  rcases j with q|(_|_)
  · let u : p.Others o := ⟨q,fun a => ne (congrArg Sum.inl a.symm),fun a => diff (congrArg Sum.inl a)⟩
    exact Or.inr ⟨some u,Subtype.ext rfl⟩
  · exact Or.inr ⟨none,Subtype.ext rfl⟩
  · exact Or.inl (Subtype.ext rfl)

theorem axis_darts (p : LineMatching O) (x : (p.sum axes).Dart) (u : Bool) (row : x.val.1=.inr u) :
    ∃ o, x=(p.sum axes).flip (oldAxisDart p o u) := by
  rcases x with ⟨⟨h,j⟩,ne,diff⟩
  change h=.inr u at row
  subst h
  cases j with
  | inl o => exact ⟨o,Subtype.ext rfl⟩
  | inr v => cases u <;> cases v <;> first | exact (ne rfl).elim | exact (diff rfl).elim

theorem Frame.transverse_paths [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) (base : Fin r)
    (x y : (f.matching.sum axes).Dart) (o : O) (hx : x.val.1=.inl o) (hy : y.val.1=.inl o)
    (diff : x.val.2 ≠ y.val.2)
    (pair : (f.matching.sum axes).rowRank (oldCoord f.m f.b) x.val.1 x.val.2/2 =
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) y.val.1 y.val.2/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
      (liftDart f.matching s.matching base x) (liftDart f.matching s.matching base y) := by
  rcases transverse_darts f.matching x o hx with rfl|⟨i,rfl⟩ <;>
    rcases transverse_darts f.matching y o hy with rfl|⟨j,rfl⟩
  · exact (diff rfl).elim
  · obtain ⟨i,hit⟩ := port_edges f.matching s.matching base f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.inc s.odd o j pair
    filter_upwards [f.connected_copies s,hit] with e cp hit
    exact (cp o base i).tail hit
  · obtain ⟨j,hit⟩ := port_edges f.matching s.matching base f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.inc s.odd o i pair.symm
    filter_upwards [f.connected_copies s,hit] with e cp hit
    exact reverse_path _ _ ((cp o base j).tail hit)
  · exact (far_edges f.matching s.matching base f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.odd o i j diff pair).mono
      fun _ h => Relation.ReflTransGen.single h

theorem Frame.pivot_path [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) (base : Fin r)
    (o q : O) (different : o≠q)
    (pair : beforeCount (fun h => -f.b h/f.m h) (-f.b o/f.m o)/2 =
      beforeCount (fun h => -f.b h/f.m h) (-f.b q/f.m q)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
      (mixedDart f.matching s.matching o base) (mixedDart f.matching s.matching q base) :=
  (full_bundle_connected f.matching s.matching f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.inc s.odd
    (fun i => s.evenLocal (some i)) f.gap o q different pair (f.opposite o q different pair)).mono
    fun _ h => h (base,false) (base,true)

theorem Frame.vertical_path [Fintype O] {r : ℕ} (f : Frame O) (s : Center r)
    (o q : O) (different : o≠q) (pair : beforeCount f.b (f.b o)/2=beforeCount f.b (f.b q)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
      (verticalDart f.matching s.matching o) (verticalDart f.matching s.matching q) := by
  have zero (o : O) : f.b o≠0 := f.valid.offset (some o) none (by simp)
  have nz (o : O) : f.m o≠0 := f.valid.slope (some o) none (by simp)
  by_cases same : 0 < f.b o ↔ 0 < f.b q
  · filter_upwards [vertical_intact f.matching s.matching f.m f.b
      (fun i => (s.lines i).1) (fun i => (s.lines i).2) o q zero (s.evenLocal none) same pair] with e rank
    exact join_on_other _ _ _ _ rfl (fun h => different (Sum.inl.inj h)) rank
  · have cross (u w : O) (l : f.b u<0) (h : 0<f.b w) (p : beforeCount f.b (f.b u)/2=beforeCount f.b (f.b w)/2) :=
      splice_vertical f.matching s.matching f.m f.b s.lines s.walk s.checked nz zero f.gap
        s.first s.last s.keepFirst s.keepLast s.startRank s.endRank (s.evenLocal none) u w l h p
    rcases lt_or_gt_of_ne (zero o) with l|l <;> rcases lt_or_gt_of_ne (zero q) with h|h
    · exact (same (iff_of_false (not_lt.mpr l.le) (not_lt.mpr h.le))).elim
    · exact (cross o q l h pair).mono fun _ w => w.1
    · exact (cross q o h l pair.symm).mono fun _ w => reverse_path _ _ w.1
    · exact (same (iff_of_true l h)).elim

theorem old_axis_rank [Fintype O] (p : LineMatching O) (m b : O → ℝ) (o : O) (u : Bool) :
    (p.sum axes).rowRank (oldCoord m b) (.inr u) (.inl o) =
      if u then beforeCount (fun h => -b h/m h) (-b o/m o) else beforeCount b (b o) := by
  rw [p.right_rank,bool_no_partners,add_zero]
  cases u <;> rfl

theorem Frame.paired_path [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) (base : Fin r)
    (x y : (f.matching.sum axes).Dart) (row : x.val.1=y.val.1) (different : x.val.2≠y.val.2)
    (pair : (f.matching.sum axes).rowRank (oldCoord f.m f.b) x.val.1 x.val.2/2 =
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) y.val.1 y.val.2/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
      (liftDart f.matching s.matching base x) (liftDart f.matching s.matching base y) := by
  cases eq : x.val.1 with
  | inl o => exact f.transverse_paths s base x y o eq (row.symm.trans eq) different pair
  | inr u =>
    obtain ⟨o,rfl⟩ := axis_darts f.matching x u eq
    obtain ⟨q,rfl⟩ := axis_darts f.matching y u (row.symm.trans eq)
    have ne : o≠q := fun h => different (congrArg Sum.inl h)
    change (f.matching.sum axes).rowRank (oldCoord f.m f.b) (.inr u) (.inl o)/2 =
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) (.inr u) (.inl q)/2 at pair
    rw [old_axis_rank,old_axis_rank] at pair
    cases u with
    | false => exact (f.vertical_path s o q ne pair).mono fun _ h => flipped_path _ _ h
    | true => exact (f.pivot_path s base o q ne pair).mono fun _ h => flipped_path _ _ h

theorem Frame.connected [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x y, Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e)) x y := by
  classical
  let base := s.first
  have edge (x y : (f.matching.sum axes).Dart) : ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ (row : x.val.1=y.val.1) (different : x.val.2≠y.val.2),
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) x.val.1 x.val.2/2 =
        (f.matching.sum axes).rowRank (oldCoord f.m f.b) y.val.1 y.val.2/2 →
      Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
        (liftDart f.matching s.matching base x) (liftDart f.matching s.matching base y) := by
    by_cases h : x.val.1=y.val.1 ∧ x.val.2≠y.val.2 ∧
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) x.val.1 x.val.2/2 =
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) y.val.1 y.val.2/2
    · exact (f.paired_path s base x y h.1 h.2.1 h.2.2).mono fun _ w _ _ _ => w
    · exact Filter.Eventually.of_forall fun _ a b c => (h ⟨a,b,c⟩).elim
  have all := Filter.eventually_all.mpr fun x => Filter.eventually_all.mpr (edge x)
  filter_upwards [f.connected_copies s,f.center_covered s,all] with e copies center edges
  exact assemble_cycle f.matching s.matching base _ _ f.conn (fun o i => copies o i base) center edges

end EvenOrderGeometry.Normalized

/-! A marked frame gives an actual extremal polygon, and inserting either
template gives an actual extremal polygon on the enlarged number of lines.
The conclusion is the exact maximum in the original real-plane definitions. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology OMA.S_even_order_simple_polygon_line_maximum

theorem normalized_max {D G : Type} [Fintype D] {n : ℕ} (size : Fintype.card D=n)
    (hn : 4≤n) (even : Even n) (t : LineMatching D) (c : G → Coeff) (valid : Valid c)
    (lab : D ≃ Option G) (coords : D → D → ℝ)
    (realize : ∀ i j, coords i j = crossing (fun k => (c k).1) (fun k => (c k).2) (lab i) (lab j))
    (conn : ∀ x y, Relation.ReflTransGen (t.move coords) x y) (safe : t.safe coords) :
    IsGreatest (possible n) (n*(n-2)/2) := by
  let e := Fintype.equivFinOfCardEq size
  have inj : Function.Injective (fun k => (c k).1) := by
    intro i j eq
    by_contra ne
    exact valid.slope i j ne eq
  let A := configuration (e.symm.trans lab) (fun k => (c k).1) (fun k => (c k).2) inj valid.noTriple
  apply t.maximum hn even A e coords _ conn safe
  intro i j _
  simpa only [A,configuration,Equiv.trans_apply,Equiv.symm_apply_apply,crossing] using realize i j

theorem Frame.exact {O : Type} [Fintype O] (f : Frame O) {n : ℕ}
    (size : Fintype.card O+2=n) (hn : 4≤n) (even : Even n) :
    IsGreatest (possible n) (n*(n-2)/2) := by
  exact normalized_max (by simpa only [Fintype.card_sum,Fintype.card_bool] using size) hn even
    (f.matching.sum axes) (fun j => (oldSlopes f.m j,oldSlopes f.b j)) f.valid oldLabel _
    (oldCoord_eq f.m f.b) f.conn f.safe

theorem Frame.enlarged_exact {O : Type} [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) {n : ℕ}
    (size : Fintype.card O+(r+1)=n) (hn : 4≤n) (even : Even n) :
    IsGreatest (possible n) (n*(n-2)/2) := by
  let a : Fin r → ℝ := fun i => (s.lines i).1
  let d : Fin r → ℝ := fun i => (s.lines i).2
  let old := fun j => (oldSlopes f.m j,oldSlopes f.b j)
  let template := fun i => (a i,d i)
  have v := eventually_valid old template f.valid rfl s.valid
  obtain ⟨e,hv,conn,safe,pos⟩ := (v.and ((f.connected s).and
    ((f.omission_test s).and (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))))).exists
  apply normalized_max (D:=Sum O (Option (Fin r))) (by simpa only [Fintype.card_sum,Fintype.card_option,Fintype.card_fin] using size)
    hn even (f.matching.sum s.matching) _ hv newLabel (f.enlarged s e) _ conn safe
  exact newCoord_eq f.m f.b a d e (ne_of_gt pos)

end EvenOrderGeometry.Normalized

/-! A four-line marked frame in the same coordinates as the general step.
The eight entries of the walk record both orientations of its four corners.
The two base continuation signs are computed from the full transverse rows. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology OMA.S_even_order_simple_polygon_line_maximum

def twoMatch : LineMatching (Fin 2) where
  mate := ![1,0]
  inv := by unfold Function.Involutive; decide
  free := by decide

def startLines : Fin 2 → ℚ × ℚ := ![(1/3,-2),(-1,2)]
noncomputable def startSlope (i : Fin 2) : ℝ := (startLines i).1
noncomputable def startOffset (i : Fin 2) : ℝ := (startLines i).2

def startGraph : Option (Fin 2) → ℚ × ℚ
  | none => (0,0)
  | some i => startLines i

def startCoord (i j : Sum (Fin 2) Bool) : ℚ := rationalCoord startGraph (oldLabel i) (oldLabel j)

theorem start_real (i j : Sum (Fin 2) Bool) : (startCoord i j : ℝ) = oldCoord startSlope startOffset i j := by
  rw [oldCoord_eq]
  have eqm : (fun i => ((startGraph i).1 : ℝ)) = oldSlopes startSlope := by
    funext i; cases i <;> simp [startGraph,oldSlopes,startSlope]
  have eqb : (fun i => ((startGraph i).2 : ℝ)) = oldSlopes startOffset := by
    funext i; cases i <;> simp [startGraph,oldSlopes,startOffset]
  simpa only [startCoord,eqm,eqb] using rationalCoord_cast startGraph (oldLabel i) (oldLabel j)

theorem start_rank (i j : Sum (Fin 2) Bool) : (twoMatch.sum axes).rowRank (oldCoord startSlope startOffset) i j =
    rationalRank (twoMatch.sum axes).mate startCoord i j := by
  have h : oldCoord startSlope startOffset = fun i j => (startCoord i j : ℝ) :=
    funext fun i => funext fun j => (start_real i j).symm
  rw [h,rationalRank_real]

def startWalk : Fin 8 → Sum (Fin 2) Bool × Sum (Fin 2) Bool :=
  ![(.inr false,.inl 0),(.inl 0,.inr false),(.inl 0,.inr true),(.inr true,.inl 0),
    (.inr true,.inl 1),(.inl 1,.inr true),(.inl 1,.inr false),(.inr false,.inl 1)]

theorem base_walk : ∀ x y, Relation.ReflTransGen ((twoMatch.sum axes).move (oldCoord startSlope startOffset)) x y := by
  have valid : ∀ h, (startWalk h).1≠(startWalk h).2 ∧ (startWalk h).2≠(twoMatch.sum axes).mate (startWalk h).1 := by decide +kernel
  let w : Fin 8 → (twoMatch.sum axes).Dart := fun h => ⟨startWalk h,valid h⟩
  apply walk_connected w
  · exact fun _ _ => flip_symmetric _ _
  · have covered : ∀ x y, x≠y → y≠(twoMatch.sum axes).mate x → ∃ h, startWalk h=(x,y) := by decide +kernel
    intro x
    obtain ⟨h,eq⟩ := covered x.val.1 x.val.2 x.property.1 x.property.2
    exact ⟨h,Subtype.ext eq⟩
  · have step : ∀ h j : Fin 8, h.val+1 = j.val →
        directedStep (rationalRank (twoMatch.sum axes).mate startCoord) (startWalk h) (startWalk j) := by decide +kernel
    intro i j eq
    rcases step i j eq with flip|⟨row,diff,pair⟩
    · exact Or.inl (Subtype.ext flip)
    · refine Or.inr ⟨row,diff,?_⟩
      rw [start_rank,start_rank]
      exact pair

theorem start_transverse_rank : ∀ i : Fin 2, rationalRank (twoMatch.sum axes).mate startCoord (.inl i) (.inr true)=1 := by decide +kernel

noncomputable def fourFrame : Frame (Fin 2) where
  matching := twoMatch
  m := startSlope
  b := startOffset
  valid := by
    convert base_general_position using 1
    funext i
    rcases i with _|i
    · rfl
    · fin_cases i <;> norm_num [oldSlopes,startSlope,startOffset,baseLines,startLines]
  even := by decide
  conn := base_walk
  safe := by
    have h : ∀ i, ¬(rationalRank (twoMatch.sum axes).mate startCoord i ((twoMatch.sum axes).mate i)%2=1 ∧
      rationalRank (twoMatch.sum axes).mate startCoord ((twoMatch.sum axes).mate i) i%2=1) := by decide +kernel
    intro i
    rw [start_rank,start_rank]
    exact h i
  vertical := by
    rw [←(old_pivot_ranks twoMatch startSlope startOffset).1,start_rank]
    decide +kernel
  gap := by
    rw [←(old_pivot_ranks twoMatch startSlope startOffset).2,start_rank]
    decide +kernel
  opposite := by
    classical
    let _ : DecidableEq (Fin 2) := Classical.decEq _
    have rank (i : Fin 2) : beforeCount (remoteCoord twoMatch startSlope startOffset i) (-startOffset i/startSlope i) = 1 := by
      have h := start_transverse_rank i
      rw [←start_rank,old_transverse] at h
      simpa only [oldCoord,lt_irrefl,if_false,add_zero] using h
    intro i j neq _
    rw [rank,rank]
    fin_cases i <;> fin_cases j <;> norm_num [startSlope,startLines,direction] at *

theorem maximum_at_six : IsGreatest (possible 6) 12 :=
  fourFrame.enlarged_exact threeCenter (by decide) (by decide) (by decide)

theorem maximum_at_eight : IsGreatest (possible 8) 24 :=
  fourFrame.enlarged_exact fiveCenter (by decide) (by decide) (by decide)

end EvenOrderGeometry.Normalized

/-! Transport the real crossing ranks, connectivity and matching safety
through a relabelling that preserves the order on each supporting line. -/

namespace EvenOrderGeometry.LineMatching
variable {A B : Type} (m : LineMatching A) (t : LineMatching B) (e : A ≃ B)
variable (commute : ∀ i, e (m.mate i) = t.mate (e i))

def relabelOthers (i : A) : m.Others i ≃ t.Others (e i) where
  toFun x := ⟨e x.val,e.injective.ne x.property.1,by rw [←commute]; exact e.injective.ne x.property.2⟩
  invFun y := ⟨e.symm y.val,by
    constructor
    · intro eq; exact y.property.1 ((e.apply_symm_apply _).symm.trans (congrArg e eq))
    · intro eq; exact y.property.2 (((e.apply_symm_apply _).symm.trans (congrArg e eq)).trans (commute i))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)

def relabelDarts : m.Dart ≃ t.Dart where
  toFun x := ⟨(e x.val.1,e x.val.2),e.injective.ne x.property.1,by rw [←commute]; exact e.injective.ne x.property.2⟩
  invFun y := ⟨(e.symm y.val.1,e.symm y.val.2),e.symm.injective.ne y.property.1,by
    intro eq
    have h := congrArg e eq
    rw [e.apply_symm_apply,commute,e.apply_symm_apply] at h
    exact y.property.2 h⟩
  left_inv x := Subtype.ext (Prod.ext (e.symm_apply_apply _) (e.symm_apply_apply _))
  right_inv y := Subtype.ext (Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _))

theorem relabelRank (m : LineMatching A) (t : LineMatching B) (e : A ≃ B)
    (commute : ∀ i, e (m.mate i)=t.mate (e i)) [Fintype A] [Fintype B]
    (c : A → A → ℝ) (d : B → B → ℝ)
    (order : ∀ i j k : A, i≠j → i≠k → (c i j<c i k ↔ d (e i) (e j)<d (e i) (e k)))
    (i j : A) (ne : i≠j) : m.rowRank c i j = t.rowRank d (e i) (e j) := by
  classical
  let g := fun q : t.Others (e i) => d (e i) q.val
  let label := m.relabelOthers t e commute i
  have h := Normalized.rank_of_comparisons (fun q : m.Others i => c i q.val) (fun q => g (label q))
    (c i j) (d (e i) (e j)) (fun q => order i q.val j q.property.1.symm ne)
  exact h.trans (beforeCount_reindex label g _)

theorem relabelSafe (m : LineMatching A) (t : LineMatching B) (e : A ≃ B)
    (commute : ∀ i, e (m.mate i)=t.mate (e i)) [Fintype A] [Fintype B]
    (c : A → A → ℝ) (d : B → B → ℝ)
    (order : ∀ i j k : A, i≠j → i≠k → (c i j<c i k ↔ d (e i) (e j)<d (e i) (e k)))
    (safe : t.safe d) : m.safe c := by
  intro i
  rw [m.relabelRank t e commute c d order _ _ (m.free i).symm,
    m.relabelRank t e commute c d order _ _ (m.free i),commute]
  exact safe (e i)

theorem relabelMove (m : LineMatching A) (t : LineMatching B) (e : A ≃ B)
    (commute : ∀ i, e (m.mate i)=t.mate (e i)) [Fintype A] [Fintype B]
    (c : A → A → ℝ) (d : B → B → ℝ)
    (order : ∀ i j k : A, i≠j → i≠k → (c i j<c i k ↔ d (e i) (e j)<d (e i) (e k)))
    (x y : m.Dart) : m.move c x y ↔
    t.move d (m.relabelDarts t e commute x) (m.relabelDarts t e commute y) := by
  let w := m.relabelDarts t e commute
  have flips : w y = t.flip (w x) ↔ y=m.flip x := by
    have eq : w (m.flip x) = t.flip (w x) := Subtype.ext rfl
    rw [←eq,w.injective.eq_iff]
  have rank := m.relabelRank t e commute c d order
  change (_ ∨ _) ↔ (w y = t.flip (w x) ∨ _)
  rw [flips]
  apply or_congr_right
  change (_ ∧ _ ∧ _) ↔ (e x.val.1=e y.val.1 ∧ e x.val.2≠e y.val.2 ∧
    t.rowRank d (e x.val.1) (e x.val.2)/2=t.rowRank d (e y.val.1) (e y.val.2)/2)
  rw [rank _ _ x.property.1,rank _ _ y.property.1,e.injective.eq_iff,e.injective.ne_iff]

theorem relabelConnected (m : LineMatching A) (t : LineMatching B) (e : A ≃ B)
    (commute : ∀ i, e (m.mate i)=t.mate (e i)) [Fintype A] [Fintype B]
    (c : A → A → ℝ) (d : B → B → ℝ)
    (order : ∀ i j k : A, i≠j → i≠k → (c i j<c i k ↔ d (e i) (e j)<d (e i) (e k)))
    (conn : ∀ x y, Relation.ReflTransGen (t.move d) x y) :
    ∀ x y, Relation.ReflTransGen (m.move c) x y := by
  let w := m.relabelDarts t e commute
  have step (x y : t.Dart) (h : t.move d x y) : m.move c (w.symm x) (w.symm y) := by
    apply (m.relabelMove t e commute c d order _ _).mpr
    change t.move d (w (w.symm x)) (w (w.symm y))
    simpa using h
  intro x y
  have h := Relation.ReflTransGen.lift w.symm step _ _ (conn (w x) (w y))
  simpa only [Function.onFun,Equiv.symm_apply_apply] using h

end EvenOrderGeometry.LineMatching

/-! Relabel and shear the five-line replacement at its new marked support.
All ranks in the recentered geometry refer to the same physical crossings as
before the shear. The four local transversals retain their original matching. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O : Type}

def fourMatch : LineMatching (Fin 4) where
  mate := ![2,3,0,1]
  inv := by unfold Function.Involutive; decide
  free := by decide

def nextGraphs : Option (Sum O (Fin 4)) ≃ Sum O (Fin 5) where
  toFun
    | none => .inr (Fin.last 4)
    | some (.inl o) => .inl o
    | some (.inr i) => .inr i.castSucc
  invFun
    | .inl o => some (.inl o)
    | .inr j => Fin.lastCases none (fun k => some (.inr k)) j
  left_inv := by
    rintro (_|(o|i))
    · rfl
    · rfl
    · simp
  right_inv := by
    rintro (o|i)
    · rfl
    · induction i using Fin.lastCases with
      | last => rfl
      | cast i => simp

def nextLabels : Sum (Sum O (Fin 4)) Bool ≃ Sum O (Option (Fin 5)) :=
  oldLabel.trans (nextGraphs.optionCongr.trans newLabel.symm)

theorem next_mates (p : LineMatching O) (x : Sum (Sum O (Fin 4)) Bool) :
    nextLabels (((p.sum fourMatch).sum axes).mate x) =
      (p.sum fiveMatching).mate (nextLabels x) := by
  rcases x with (o|i)|(_|_)
  · rfl
  · fin_cases i <;> rfl
  · rfl
  · rfl

noncomputable def fiveA (i : Fin 5) : ℝ := (fiveRational i).1
noncomputable def fiveD (i : Fin 5) : ℝ := (fiveRational i).2
noncomputable def enlargedCoeff (m b : O → ℝ) (e : ℝ) : Sum O (Fin 5) → Coeff :=
  replace (fun o => (m o,b o)) (fun i => (fiveA i,fiveD i)) e

noncomputable def nextCoeff (m b : O → ℝ) (e : ℝ) (j : Sum O (Fin 4)) : Coeff :=
  let c := enlargedCoeff m b e
  ( (c (nextGraphs (some j))).1-(c (.inr 4)).1, (c (nextGraphs (some j))).2-(c (.inr 4)).2 )

noncomputable def nextM (m b : O → ℝ) (e : ℝ) (j : Sum O (Fin 4)) := (nextCoeff m b e j).1
noncomputable def nextB (m b : O → ℝ) (e : ℝ) (j : Sum O (Fin 4)) := (nextCoeff m b e j).2

theorem next_slope (m b : O → ℝ) (e : ℝ) :
    oldSlopes (nextM m b e) = fun j => (enlargedCoeff m b e (nextGraphs j)).1-(enlargedCoeff m b e (.inr 4)).1 := by
  funext j
  cases j with
  | none => simp [oldSlopes,nextGraphs]
  | some j => rfl

theorem next_offset (m b : O → ℝ) (e : ℝ) :
    oldSlopes (nextB m b e) = fun j => (enlargedCoeff m b e (nextGraphs j)).2-(enlargedCoeff m b e (.inr 4)).2 := by
  funext j
  cases j with
  | none => simp [oldSlopes,nextGraphs]
  | some j => rfl

theorem next_valid [Fintype O] (f : Frame O) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Valid fun j => (oldSlopes (nextM f.m f.b e) j,oldSlopes (nextB f.m f.b e) j) := by
  let old := fun j => (oldSlopes f.m j,oldSlopes f.b j)
  filter_upwards [eventually_valid old (fun j => (fiveA j,fiveD j)) f.valid rfl fiveCenter.valid] with e h
  let c := enlargedCoeff f.m f.b e
  rw [next_slope,next_offset]
  exact (h.shear (c (.inr 4)).1 (c (.inr 4)).2).relabel nextGraphs nextGraphs.injective

theorem crossing_map {G H : Type} (l : H ≃ G) (m b : G → ℝ) (i j : Option H) :
    crossing (fun h => m (l h)) (fun h => b (l h)) i j = crossing m b (l.optionCongr i) (l.optionCongr j) := by
  cases i <;> cases j <;> rfl

theorem next_order (m b : O → ℝ) (e : ℝ) (pos : e≠0) (i j k : Sum (Sum O (Fin 4)) Bool) (ij : i≠j) (ik : i≠k) :
    oldCoord (nextM m b e) (nextB m b e) i j < oldCoord (nextM m b e) (nextB m b e) i k ↔
    newCoord m b fiveA fiveD e (nextLabels i) (nextLabels j) < newCoord m b fiveA fiveD e (nextLabels i) (nextLabels k) := by
  rw [oldCoord_eq,oldCoord_eq,next_slope,next_offset,newCoord_eq _ _ _ _ e pos,newCoord_eq _ _ _ _ e pos]
  let c := enlargedCoeff m b e
  let l : Sum (Sum O (Fin 4)) Bool ≃ Option (Sum O (Fin 5)) := oldLabel.trans nextGraphs.optionCongr
  have pull (x : Sum (Sum O (Fin 4)) Bool) :
      crossing (fun h => (c (nextGraphs h)).1-(c (.inr 4)).1) (fun h => (c (nextGraphs h)).2-(c (.inr 4)).2) (oldLabel i) (oldLabel x) =
      crossing (fun h => (c h).1-(c (.inr 4)).1) (fun h => (c h).2-(c (.inr 4)).2) (l i) (l x) :=
    crossing_map nextGraphs (fun h => (c h).1-(c (.inr 4)).1) (fun h => (c h).2-(c (.inr 4)).2) (oldLabel i) (oldLabel x)
  rw [pull j,pull k]
  have w (x : Sum (Sum O (Fin 4)) Bool) : newLabel (nextLabels x) = l x := newLabel.apply_symm_apply _
  rw [w,w,w]
  exact shear_order (fun h => (c h).1) (fun h => (c h).2) _ _ (l i) (l j) (l k) (l.injective.ne ij) (l.injective.ne ik)

theorem next_rank [Fintype O] (p : LineMatching O) (m b : O → ℝ) (e : ℝ) (pos : e≠0)
    (i j : Sum (Sum O (Fin 4)) Bool) (ne : i≠j) :
    ((p.sum fourMatch).sum axes).rowRank (oldCoord (nextM m b e) (nextB m b e)) i j =
      (p.sum fiveMatching).rowRank (newCoord m b fiveA fiveD e) (nextLabels i) (nextLabels j) :=
  LineMatching.relabelRank _ _ nextLabels (next_mates p) _ _ (next_order m b e pos) i j ne

end EvenOrderGeometry.Normalized

/-! The row of the new marked support consists of the old left endpoints,
four local endpoints, and the old right endpoints. The left portion has
even cardinality. Thus a pair of consecutive retained points is either a
copy of an old side, or belongs entirely to the local model. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O : Type} [Fintype O]

noncomputable def oldX (f : Frame O) (o : O) := -f.b o / f.m o
noncomputable def oldIndex (f : Frame O) (o : O) := beforeCount (oldX f) (oldX f o)
noncomputable def oldCut (f : Frame O) := beforeCount (oldX f) 0

def expandedLabel : Sum O (Fin 4) → Sum O (Option (Fin 5))
  | .inl o => .inl o
  | .inr i => .inr (some i.castSucc)

noncomputable def markedRank (f : Frame O) (e : ℝ) (u : Sum O (Fin 4)) :=
  (f.matching.sum fiveMatching).rowRank (newCoord f.m f.b fiveA fiveD e) (.inr (some 4)) (expandedLabel u)
noncomputable def transverseRank (f : Frame O) (e : ℝ) (u : Sum O (Fin 4)) :=
  (f.matching.sum fiveMatching).rowRank (newCoord f.m f.b fiveA fiveD e) (expandedLabel u) (.inr (some 4))

def modelIndex (i : Fin 4) := rationalRank fiveMatching.mate (rationalCoord fiveRational) (some 4) (some i.castSucc)
def modelTrans (i : Fin 4) := rationalRank fiveMatching.mate (rationalCoord fiveRational) (some i.castSucc) (some 4)

theorem modelIndex_lt : ∀ i, modelIndex i<4 := by decide +kernel
theorem modelTrans_opposite : ∀ i j, i≠j → modelIndex i/2=modelIndex j/2 → modelTrans i%2 ≠ modelTrans j%2 := by decide +kernel
theorem lower_five_slope (i : Fin 4) : fiveA i.castSucc < fiveA 4 := by
  exact fiveCenter.inc (Fin.castSucc_lt_last i)

theorem next_marked_rank (f : Frame O) (e : ℝ) (pos : e≠0) (u : Sum O (Fin 4)) :
    beforeCount (fun v => -nextB f.m f.b e v / nextM f.m f.b e v) (-nextB f.m f.b e u/nextM f.m f.b e u) =
      markedRank f e u := by
  let p := f.matching.sum fourMatch
  have h := next_rank f.matching f.m f.b e pos (.inr true) (.inl u) (by simp)
  rw [old_axis_rank] at h
  cases u <;> exact h

theorem beforeCount_instances {A : Type} (u v : Fintype A) (f : A → ℝ) (x : ℝ) :
    @beforeCount A u f x = @beforeCount A v f x := by rw [Subsingleton.elim u v]

theorem next_transverse_rank (f : Frame O) (e : ℝ) (pos : e≠0) (u : Sum O (Fin 4))
    (points : Fintype (Option ((f.matching.sum fourMatch).Others u))) :
    @beforeCount _ points (remoteCoord (f.matching.sum fourMatch) (nextM f.m f.b e) (nextB f.m f.b e) u)
      (-nextB f.m f.b e u / nextM f.m f.b e u) = transverseRank f e u := by
  have h := next_rank f.matching f.m f.b e pos (.inl u) (.inr true) (by simp)
  rw [old_transverse] at h
  simp only [oldCoord,lt_irrefl,if_false,add_zero] at h
  cases u <;> apply Eq.trans (beforeCount_instances _ _ _ _) <;> exact h

theorem marked_remote (f : Frame O) (o : O) : ∀ᶠ e in 𝓝[>] (0:ℝ), markedRank f e (.inl o) =
    oldIndex f o + if 0<oldX f o then 4 else 0 := by
  classical
  let _ : DecidableEq (Option (Fin 5)) := Classical.decEq _
  let rs := fun h (e : ℝ) => transverseAt f.m f.b fiveA fiveD h 4 e
  let model := fun j : fiveMatching.Others (some 4) => crossing fiveA fiveD (some 4) j.val
  let ls := fun j (e : ℝ) => e * model j
  have lim (h : O) : Tendsto (rs h) (𝓝[>] (0:ℝ)) (𝓝 (oldX f h)) :=
    (LineReplacement.crossing_limit _ _ _ _ (f.valid.slope (some h) none (by simp))).mono_left nhdsWithin_le_nhds
  have limN (j) : Tendsto (ls j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun e : ℝ => e * model j) 0 := by fun_prop
    simpa [ls] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have nz : oldX f o≠0 := div_ne_zero (neg_ne_zero.mpr (f.valid.offset (some o) none (by simp))) (f.valid.slope (some o) none (by simp))
  have card : Fintype.card (fiveMatching.Others (some 4))=4 := by rw [←Nat.card_eq_fintype_card,retained_count]; decide
  filter_upwards [rank_on_copy (oldX f) (separated_on_pivot _ _ f.valid) rs lim ls limN o nz] with e h
  rw [rank_sum,card] at h
  unfold markedRank
  rw [LineMatching.right_rank]
  exact h

theorem marked_local (f : Frame O) (i : Fin 4) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), markedRank f e (.inr i) = oldCut f + modelIndex i ∧
      transverseRank f e (.inr i) = oldCut f + modelTrans i := by
  have hm (o : O) : f.m o≠0 := f.valid.slope (some o) none (by simp)
  have hb (o : O) : f.b o≠0 := f.valid.offset (some o) none (by simp)
  filter_upwards [central_rank f.matching fiveMatching f.m f.b fiveA fiveD hm hb (some 4) (some i.castSucc),
    central_rank f.matching fiveMatching f.m f.b fiveA fiveD hm hb (some i.castSucc) (some 4)] with e l r
  have eq (u v : Option (Fin 5)) : fiveMatching.rowRank (crossing fiveA fiveD) u v =
      rationalRank fiveMatching.mate (rationalCoord fiveRational) u v := model_rank fiveMatching fiveRational _ _
  rw [eq] at l r
  exact ⟨l,r⟩

theorem remote_position (f : Frame O) (o : O) :
    (0<oldX f o → oldCut f ≤ oldIndex f o) ∧ (¬0<oldX f o → oldIndex f o < oldCut f) := by
  have nz : oldX f o≠0 := div_ne_zero (neg_ne_zero.mpr (f.valid.offset (some o) none (by simp))) (f.valid.slope (some o) none (by simp))
  exact ⟨fun h => beforeCount_monotone _ h.le,fun h => beforeCount_lt_at _ o _ (lt_of_le_of_ne (le_of_not_gt h) nz)⟩

theorem old_local_unpaired (f : Frame O) (o : O) (i : Fin 4) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), markedRank f e (.inl o)/2 ≠ markedRank f e (.inr i)/2 := by
  filter_upwards [marked_remote f o,marked_local f i] with e l r
  rw [l,r.1]
  have gap : oldCut f%2=0 := f.gap
  have small := modelIndex_lt i
  by_cases h : 0<oldX f o
  · have p := (remote_position f o).1 h
    simp only [h,if_true]; omega
  · have p := (remote_position f o).2 h
    simp only [h,if_false,add_zero]; omega

theorem recover_old_side (f : Frame O) (o q : O) : ∀ᶠ e in 𝓝[>] (0:ℝ),
    markedRank f e (.inl o)/2=markedRank f e (.inl q)/2 → oldIndex f o/2=oldIndex f q/2 := by
  filter_upwards [marked_remote f o,marked_remote f q] with e l r
  rw [l,r]
  rcases remote_position f o with ⟨ol,or'⟩
  rcases remote_position f q with ⟨ql,qr⟩
  by_cases a : 0<oldX f o <;> by_cases b : 0<oldX f q
  · simp only [a,b,if_true]; omega
  · have ao := ol a; have bq := qr b
    simp only [a,b,if_true,if_false,add_zero]; omega
  · have ao := or' a; have bq := ql b
    simp only [a,b,if_true,if_false,add_zero]; omega
  · simp only [a,b,if_false,add_zero]; omega

end EvenOrderGeometry.Normalized

/-! The new marked support satisfies the opposite-continuation condition
on every side. Combined with the graph and omission tests, this closes
the four-line induction step. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O : Type} [Fintype O]

theorem local_continuations (f : Frame O) (i j : Fin 4) (diff : i≠j) : ∀ᶠ e in 𝓝[>] (0:ℝ),
    markedRank f e (.inr i)/2=markedRank f e (.inr j)/2 →
      (nextM f.m f.b e (.inr i)*direction (transverseRank f e (.inr i)))*
      (nextM f.m f.b e (.inr j)*direction (transverseRank f e (.inr j)))<0 := by
  filter_upwards [marked_local f i,marked_local f j,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e l r pos
  intro pair
  have gap : oldCut f %2=0 := f.gap
  rw [l.1,r.1] at pair
  have matched : modelIndex i/2=modelIndex j/2 := by omega
  have neq := modelTrans_opposite i j diff matched
  have di (n : ℕ) : direction (oldCut f+n)=direction n := by
    rw [direction_add]; simp [direction,gap]
  rw [l.2,r.2,di,di]
  change ((e*fiveA i.castSucc-e*fiveA 4)*direction (modelTrans i))*
    ((e*fiveA j.castSucc-e*fiveA 4)*direction (modelTrans j))<0
  have neg (k : Fin 4) : e*fiveA k.castSucc-e*fiveA 4<0 :=
    sub_neg.mpr (mul_lt_mul_of_pos_left (lower_five_slope k) pos)
  have product := mul_pos_of_neg_of_neg (neg i) (neg j)
  by_cases hi : modelTrans i%2=0 <;> by_cases hj : modelTrans j%2=0
  · omega
  · simp only [direction,hi,hj,if_true,if_false,mul_one]; nlinarith only [product]
  · simp only [direction,hi,hj,if_true,if_false,mul_one]; nlinarith only [product]
  · omega

theorem remote_continuations (f : Frame O) (o q : O) (diff : o≠q) : ∀ᶠ e in 𝓝[>] (0:ℝ),
    markedRank f e (.inl o)/2=markedRank f e (.inl q)/2 →
      (nextM f.m f.b e (.inl o)*direction (transverseRank f e (.inl o)))*
      (nextM f.m f.b e (.inl q)*direction (transverseRank f e (.inl q)))<0 := by
  by_cases old : oldIndex f o/2=oldIndex f q/2
  · have nz (h : O) : f.m h≠0 := f.valid.slope (some h) none (by simp)
    have away (h : O) : f.b h≠0 := f.valid.offset (some h) none (by simp)
    have h := preserves_opposite (remoteCoord f.matching f.m f.b o) (remoteCoord f.matching f.m f.b q)
      (f.m o) (f.b o) (f.m q) (f.b q) fiveA fiveD 4 (nz o) (away o) (nz q) (away q)
      (away_remote _ _ _ f.valid o) (away_remote _ _ _ f.valid q) fiveCenter.inc.injective (by decide)
      (f.opposite o q diff old)
    filter_upwards [h] with e ok
    intro _
    change ((f.m o-e*fiveA 4)*direction ((f.matching.sum fiveMatching).rowRank _ (.inl o) (.inr (some 4))))*
      ((f.m q-e*fiveA 4)*direction ((f.matching.sum fiveMatching).rowRank _ (.inl q) (.inr (some 4)))) < 0
    rw [full_bank,full_bank]; exact ok
  · exact (recover_old_side f o q).mono fun _ recover pair => (old (recover pair)).elim

theorem all_continuations (f : Frame O) : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ u v : Sum O (Fin 4), u≠v →
    markedRank f e u/2=markedRank f e v/2 →
    (nextM f.m f.b e u*direction (transverseRank f e u))*(nextM f.m f.b e v*direction (transverseRank f e v))<0 := by
  rw [Filter.eventually_all]; intro u; rw [Filter.eventually_all]; intro v
  by_cases h : u=v
  · exact Filter.Eventually.of_forall fun _ ne => (ne h).elim
  · rcases u with u|u <;> rcases v with v|v
    · exact (remote_continuations f u v (fun eq => h (congrArg Sum.inl eq))).mono fun _ w _ => w
    · exact (old_local_unpaired f u v).mono fun _ w _ pair => (w pair).elim
    · exact (old_local_unpaired f v u).mono fun _ w _ pair => (w pair.symm).elim
    · exact (local_continuations f u v (fun eq => h (congrArg Sum.inr eq))).mono fun _ w _ => w

theorem next_cut_parities (f : Frame O) : ∀ᶠ e in 𝓝[>] (0:ℝ),
    beforeCount (nextB f.m f.b e) 0%2=1 ∧
      beforeCount (fun u => -nextB f.m f.b e u/nextM f.m f.b e u) 0%2=0 := by
  have hm (o : O) : f.m o≠0 := f.valid.slope (some o) none (by simp)
  have hb (o : O) : f.b o≠0 := f.valid.offset (some o) none (by simp)
  filter_upwards [preserves_pivot_gap f.matching f.m f.b hm hb f.vertical f.gap,
    self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e gap pos
  let p := f.matching.sum fourMatch
  have cut := old_pivot_ranks p (nextM f.m f.b e) (nextB f.m f.b e)
  rw [←cut.1,←cut.2,next_rank _ _ _ e (ne_of_gt pos) _ _ (by simp),
    next_rank _ _ _ e (ne_of_gt pos) _ _ (by simp)]
  exact gap

set_option maxHeartbeats 1000000 in
theorem Frame.next_frame (f : Frame O) : Nonempty (Frame (Sum O (Fin 4))) := by
  have all := (next_valid f).and ((f.connected fiveCenter).and ((f.omission_test fiveCenter).and
    ((next_cut_parities f).and ((all_continuations f).and (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))))))
  obtain ⟨δ,hδ,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp all
  have positive : (0 : ℝ)<δ := hδ
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn positive
  let e : ℝ := q
  obtain ⟨valid,conn,safe,cuts,opp,pos⟩ := good ⟨hq,hq'⟩
  have ne : e≠0 := ne_of_gt hq
  let p := f.matching.sum fourMatch
  refine ⟨{
    matching := p
    m := nextM f.m f.b e
    b := nextB f.m f.b e
    valid := valid
    even := ?_
    conn := ?_
    safe := ?_
    vertical := cuts.1
    gap := cuts.2
    opposite := ?_ }⟩
  · rw [Fintype.card_sum,Fintype.card_fin]; exact f.even.add (by decide)
  · exact LineMatching.relabelConnected (p.sum axes) (f.matching.sum fiveMatching) nextLabels
      (next_mates f.matching) _ _ (next_order f.m f.b e ne) conn
  · exact LineMatching.relabelSafe (p.sum axes) (f.matching.sum fiveMatching) nextLabels
      (next_mates f.matching) _ _ (next_order f.m f.b e ne) safe
  · intro u v diff pair
    rw [next_marked_rank f e ne u,next_marked_rank f e ne v] at pair
    have h := opp u v diff pair
    rw [next_transverse_rank f e ne u,next_transverse_rank f e ne v]
    exact h

end EvenOrderGeometry.Normalized

/-! The exact maximum for every even number of supporting straight lines. -/

namespace EvenOrderGeometry.Normalized
open OMA.S_even_order_simple_polygon_line_maximum

def hasFrame (n : ℕ) : Prop := ∃ (O : Type) (fi : Fintype O),
  Nonempty (@Frame O fi) ∧ @Fintype.card O fi+2=n ∧ 4≤n ∧ Even n

theorem every_even : ∀ n : ℕ, 4≤n → Even n → IsGreatest (possible n) (n*(n-2)/2) := by
  apply EvenOrderGeometry.even_induction (P:=hasFrame) (Q:=fun n => IsGreatest (possible n) (n*(n-2)/2))
  · exact ⟨Fin 2,inferInstance,⟨fourFrame⟩,by decide,by decide,by decide⟩
  · rintro n ⟨O,fi,⟨f⟩,sz,bound,even⟩
    refine ⟨Sum O (Fin 4),inferInstance,f.next_frame,?_,by omega,even.add (by decide)⟩
    rw [Fintype.card_sum,Fintype.card_fin]; omega
  · rintro n ⟨O,fi,⟨f⟩,sz,bound,even⟩
    exact f.exact sz bound even
  · rintro n ⟨O,fi,⟨f⟩,sz,bound,even⟩
    exact f.enlarged_exact threeCenter (by omega) (by omega) (even.add (by decide))

end EvenOrderGeometry.Normalized

theorem OMA.solution : type_of% @OMA.S_even_order_simple_polygon_line_maximum.main :=
  EvenOrderGeometry.Normalized.every_even
