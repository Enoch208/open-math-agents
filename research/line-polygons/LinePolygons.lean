import Mathlib

/-! Exact certificates for simple polygons supported by prescribed lines.
Coordinates in each witness have been uniformly scaled to integers. -/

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

namespace LinePolygon

abbrev Point := ℤ × ℤ
abbrev Axis := ℤ × ℤ

structure Edge where
  p : Point
  q : Point
  m : ℤ
  b : ℤ
  deriving DecidableEq, Inhabited, Repr

def interp (e : Edge) (t : ℝ) : ℝ × ℝ :=
  ((1-t) * e.p.1 + t * e.q.1, (1-t) * e.p.2 + t * e.q.2)

def proj (a : Axis) (p : Point) : ℤ := a.1 * p.1 + a.2 * p.2

def leftOf (a : Axis) (e f : Edge) : Bool :=
  decide (max (proj a e.p) (proj a e.q) < min (proj a f.p) (proj a f.q))

def apart (e f : Edge) : Bool :=
  let axes : List Axis := [(1, 0), (e.m, -1), (f.m, -1)]
  axes.any fun a => leftOf a e f || leftOf a f e

private theorem projection_interp (a : Axis) (e : Edge) (t : ℝ) :
    (a.1 : ℝ) * (interp e t).1 + (a.2 : ℝ) * (interp e t).2 =
      (1-t) * (proj a e.p : ℝ) + t * (proj a e.q : ℝ) := by
  simp only [interp, proj, Int.cast_add, Int.cast_mul]
  ring

private theorem interp_bounds (u v t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    min u v ≤ (1-t)*u+t*v ∧ (1-t)*u+t*v ≤ max u v := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  constructor
  · calc
      min u v = (1-t)*min u v+t*min u v := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) ht')
                          (mul_le_mul_of_nonneg_left (min_le_right ..) ht.1)
  · calc
      _ ≤ (1-t)*max u v+t*max u v :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ht')
                   (mul_le_mul_of_nonneg_left (le_max_right ..) ht.1)
      _ = _ := by ring

private theorem leftOf_disjoint {a : Axis} {e f : Edge}
    (h : leftOf a e f = true) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    interp e s ≠ interp f t := by
  change decide (_ < _) = true at h
  have hz := of_decide_eq_true h
  have hr : max (proj a e.p : ℝ) (proj a e.q : ℝ) <
      min (proj a f.p : ℝ) (proj a f.q : ℝ) := by exact_mod_cast hz
  have hlt := lt_of_le_of_lt (interp_bounds (proj a e.p) (proj a e.q) s hs).2
    (lt_of_lt_of_le hr (interp_bounds (proj a f.p) (proj a f.q) t ht).1)
  intro eq
  rw [← projection_interp a e s, ← projection_interp a f t, eq] at hlt
  exact (lt_irrefl _ hlt)

theorem apart_disjoint {e f : Edge} (h : apart e f = true) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    interp e s ≠ interp f t := by
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  rcases Bool.or_eq_true_iff.mp ha with h | h
  · exact leftOf_disjoint h hs ht
  · exact (leftOf_disjoint h ht hs).symm

def onSupport (e : Edge) : Bool :=
  decide (e.p.2 = e.m*e.p.1+e.b ∧ e.q.2 = e.m*e.q.1+e.b)

theorem whole_side_on_line {e : Edge} (h : onSupport e = true) (t : ℝ) :
    (interp e t).2 = e.m * (interp e t).1 + e.b := by
  have h' : e.p.2 = e.m*e.p.1+e.b ∧ e.q.2 = e.m*e.q.1+e.b := of_decide_eq_true h
  simp only [interp, h'.1, h'.2, Int.cast_add, Int.cast_mul]
  ring

def joins (e f : Edge) : Bool := e.q == f.p && e.p != e.q && e.m != f.m

def sideTest (allowed : List (ℤ × ℤ)) (e f : Edge) : Bool :=
  onSupport e && allowed.contains (e.m,e.b) && joins e f

/-- The side immediately before and after side i are exempt from disjointness. -/
def neighbor (k i j : ℕ) : Bool :=
  i == j || j == (i+1)%k || i == (j+1)%k

def row (edges : Array Edge) (i : ℕ) : Bool :=
  (List.range i).all fun j =>
    neighbor edges.size i j || apart edges[i]! edges[j]!

def cyclicSupports (lines : List (ℤ × ℤ)) (edges : Array Edge) : Bool :=
  (List.range edges.size).all fun i =>
    sideTest lines edges[i]! edges[(i+1)%edges.size]!

theorem from_row {edges : Array Edge} {i j : ℕ} (h : row edges i = true)
    (hj : j < i) (hn : neighbor edges.size i j = false) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    interp edges[i]! s ≠ interp edges[j]! t := by
  have hp := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simp only [hn, Bool.false_or] at hp
  exact apart_disjoint hp hs ht

theorem neighbor_comm (k i j : Nat) : neighbor k i j = neighbor k j i := by
  unfold neighbor
  rw [show (j == i) = (i == j) from Bool.beq_comm]
  cases (i == j) <;> cases (j == (i+1)%k) <;> cases (i == (j+1)%k) <;> rfl

/-- Split a finite verification into consecutive blocks of rows. -/
def block (edges : Array Edge) (start count : ℕ) : Bool :=
  (List.range count).all fun i => row edges (start+i)

theorem joinBlocks (edges : Array Edge) (start left right : ℕ)
    (hl : block edges start left = true) (hr : block edges (start+left) right = true) :
    block edges start (left+right) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hlt := List.mem_range.mp hi
  by_cases h : i < left
  · exact List.all_eq_true.mp hl i (List.mem_range.mpr h)
  · have hm : i-left < right := by omega
    have hp := List.all_eq_true.mp hr (i-left) (List.mem_range.mpr hm)
    have he : start+left+(i-left) = start+i := by omega
    simpa only [he] using hp


/-- A closed polygon of k genuine sides on n lines, with disjoint nonadjacent
closed real segments. The inequality of slopes at each corner excludes straight angles. -/
structure RealDrawing (n k : ℕ) (lines : List (ℤ × ℤ)) (edges : Array Edge) : Prop where
  lineCount : lines.length = n
  differentLines : lines.Nodup
  sideCount : edges.size = k
  atLeastTriangle : 3 ≤ k
  corners : ∀ i < edges.size,
    let e := edges[i]!
    let f := edges[(i+1)%edges.size]!
    e.q = f.p ∧ e.p ≠ e.q ∧ e.m ≠ f.m
  supported : ∀ i < edges.size,
    let e := edges[i]!
    (e.m,e.b) ∈ lines ∧ ∀ t : ℝ, (interp e t).2 = e.m*(interp e t).1+e.b
  disjoint : ∀ i < edges.size, ∀ j < edges.size, neighbor edges.size i j = false →
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, interp edges[i]! s ≠ interp edges[j]! t

theorem realize {n k : ℕ} {lines : List (ℤ × ℤ)} {edges : Array Edge}
    (hl : lines.length = n) (hd : lines.Nodup) (hk : edges.size = k) (h3 : 3 ≤ k)
    (hs : cyclicSupports lines edges = true)
    (hr : (List.range edges.size).all (row edges) = true) :
    RealDrawing n k lines edges := by
  have each (i : ℕ) (hi : i < edges.size) :=
    List.all_eq_true.mp hs i (List.mem_range.mpr hi)
  refine ⟨hl, hd, hk, h3, ?_, ?_, ?_⟩
  · intro i hi
    have h := each i hi
    simp only [sideTest, joins, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩
  · intro i hi
    have h := each i hi
    simp only [sideTest, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨h.1.2, whole_side_on_line h.1.1⟩
  · intro i hi j hj hn s hs' t ht
    rcases lt_trichotomy j i with h | he | h
    · exact from_row (List.all_eq_true.mp hr i (List.mem_range.mpr hi)) h hn hs' ht
    · subst j
      simp [neighbor] at hn
    · rw [neighbor_comm] at hn
      exact (from_row (List.all_eq_true.mp hr j (List.mem_range.mpr hj)) h hn ht hs').symm

/-- Canonical equations for all real affine lines, including vertical ones. -/
inductive PlaneLine where
  | vertical (c : ℝ)
  | graph (m b : ℝ)

def PlaneLine.on : PlaneLine → ℝ × ℝ → Prop
  | .vertical c, p => p.1 = c
  | .graph m b, p => p.2 = m*p.1+b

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

def nextIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val+1)%k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def asReal (p : Point) : ℝ × ℝ := (p.1, p.2)

def mix (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)

/-- A drawing in the real plane with k distinct corners and sides supported on at
most n lines. Requiring pairwise disjoint closed nonadjacent sides forbids holes,
crossings and self-tangencies. -/
structure PlaneDrawing (n k : ℕ) where
  vertex : Fin k → ℝ × ℝ
  family : Fin n → PlaneLine
  label : Fin k → Fin n
  length_ge : 3 ≤ k
  verticesDistinct : Function.Injective vertex
  turns : ∀ i, family (label i) ≠ family (label (nextIndex i))
  starts : ∀ i, (family (label i)).on (vertex i)
  finishes : ∀ i, (family (label i)).on (vertex (nextIndex i))
  simple : ∀ i j, neighbor k i.val j.val = false →
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1,
      mix (vertex i) (vertex (nextIndex i)) s ≠ mix (vertex j) (vertex (nextIndex j)) t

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

private theorem distinct_starts {n k : ℕ} {lines : List (ℤ × ℤ)} {edges : Array Edge}
    (d : RealDrawing n k lines edges) (i j : Fin edges.size)
    (h : edges[i.val]!.p = edges[j.val]!.p) : i = j := by
  by_contra ne
  have different : i.val ≠ j.val := fun he => ne (Fin.ext he)
  by_cases forward : j.val = (i.val+1)%edges.size
  · have hc := d.corners i i.isLt
    rw [← forward] at hc
    exact hc.2.1 (h.trans hc.1.symm)
  by_cases back : i.val = (j.val+1)%edges.size
  · have hc := d.corners j j.isLt
    rw [← back] at hc
    exact hc.2.1 (h.symm.trans hc.1.symm)
  have hn : neighbor edges.size i.val j.val = false := by
    simp [neighbor, different, forward, back]
  have dis := d.disjoint i i.isLt j j.isLt hn 0 (by constructor <;> norm_num)
    0 (by constructor <;> norm_num)
  apply dis
  calc
    interp edges[i.val]! 0 = asReal edges[i.val]!.p := by simp [interp, asReal]
    _ = asReal edges[j.val]!.p := congrArg asReal h
    _ = interp edges[j.val]! 0 := by simp [interp, asReal]

theorem attainable {n k : ℕ} {lines : List (ℤ × ℤ)} {edges : Array Edge}
    (d : RealDrawing n k lines edges) : Nonempty (PlaneDrawing n k) := by
  classical
  obtain rfl := d.lineCount
  obtain rfl := d.sideCount
  let e (i : Fin edges.size) := edges[i.val]!
  let p (i : Fin edges.size) := asReal (e i).p
  let fam (j : Fin lines.length) := PlaneLine.graph (lines.get j).1 (lines.get j).2
  have hm (i : Fin edges.size) : ((e i).m,(e i).b) ∈ lines := (d.supported i i.isLt).1
  have ex (i : Fin edges.size) : ∃ j : Fin lines.length, lines.get j = ((e i).m,(e i).b) :=
    List.mem_iff_get.mp (hm i)
  let lbl (i : Fin edges.size) := (ex i).choose
  have labelValue (i : Fin edges.size) : fam (lbl i) = PlaneLine.graph (e i).m (e i).b := by
    simp only [fam, lbl, (ex i).choose_spec]
  have joinEq (i : Fin edges.size) : (e i).q = (e (nextIndex i)).p := (d.corners i i.isLt).1
  have along (i : Fin edges.size) (t : ℝ) : mix (p i) (p (nextIndex i)) t = interp (e i) t := by
    change mix (asReal (e i).p) (asReal (e (nextIndex i)).p) t = _
    rw [← joinEq]
    rfl
  refine ⟨⟨p, fam, lbl, d.atLeastTriangle, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    apply distinct_starts d
    apply Prod.ext
    · have h : ((e i).p.1 : ℝ) = ((e j).p.1 : ℝ) := congrArg Prod.fst hij
      exact_mod_cast h
    · have h : ((e i).p.2 : ℝ) = ((e j).p.2 : ℝ) := congrArg Prod.snd hij
      exact_mod_cast h
  · intro i he
    rw [labelValue, labelValue] at he
    have hm := (PlaneLine.graph.inj he).1
    apply (d.corners i i.isLt).2.2
    exact_mod_cast hm
  · intro i
    rw [labelValue]
    have h := (d.supported i i.isLt).2 0
    simpa [p, e, asReal, interp, PlaneLine.on] using h
  · intro i
    rw [labelValue]
    have h := (d.supported i i.isLt).2 1
    change (asReal (e (nextIndex i)).p).2 = _ * (asReal (e (nextIndex i)).p).1 + _
    rw [← joinEq]
    simpa [e, asReal, interp] using h
  · intro i j hn s hs t ht
    rw [along, along]
    exact d.disjoint i i.isLt j j.isLt hn s hs t ht

def possible (n : ℕ) : Set ℕ := {k | Nonempty (PlaneDrawing n k)}

theorem greatest_of_witness {n k : ℕ} (h : Nonempty (PlaneDrawing n k))
    (eq : n*((n-1)/2) = k) : IsGreatest (possible n) k := by
  refine ⟨h, ?_⟩
  intro j hj
  obtain ⟨d⟩ := hj
  exact (upper d).trans_eq eq

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace N22

private def lines : List (ℤ × ℤ) :=
  [(0, -1588343636880), (1, -1541086747200), (2, 3271666638240), (3, -1535732518320), (4, 995188194000), (5, 166213887840), (6, 1463101239600), (7, -2357490255120), (8, 3536584571520), (9, 1873048937760), (10, 3444631510320), (11, -3963991711680), (12, 3378518423280), (13, -4043373974640), (14, -2987892507600), (15, 2742063564240), (16, 3150148921920), (17, -1762006886640), (18, 4588574150160), (19, -523550467440), (20, -1270116207360), (21, 3762393354720)]

private def edges : Array Edge := #[
  ⟨(-645882957720, -1588343636880), (-640616026050, -1588343636880), 0, -1588343636880⟩,
  ⟨(-640616026050, -1588343636880), (-725381616960, -2266468364160), 8, 3536584571520⟩,
  ⟨(-725381616960, -2266468364160), (-600837597360, -2141924344560), 1, -1541086747200⟩,
  ⟨(-600837597360, -2141924344560), (-999611252640, -4534566276240), 6, 1463101239600⟩,
  ⟨(-999611252640, -4534566276240), (-850973203080, -4088652127560), 3, -1535732518320⟩,
  ⟨(-850973203080, -4088652127560), (-655683524496, -3112203734640), 5, 166213887840⟩,
  ⟨(-655683524496, -3112203734640), (-711480575520, -3670174244880), 10, 3444631510320⟩,
  ⟨(-711480575520, -3670174244880), (-568130242680, -3240123246360), 3, -1535732518320⟩,
  ⟨(-568130242680, -3240123246360), (-501823161840, -2643359518800), 9, 1873048937760⟩,
  ⟨(-501823161840, -2643359518800), (-546027882400, -3173816165520), 12, 3378518423280⟩,
  ⟨(-546027882400, -3173816165520), (-408287111232, -2760593852016), 3, -1535732518320⟩,
  ⟨(-408287111232, -2760593852016), (-615503528640, -6490489365360), 18, 4588574150160⟩,
  ⟨(-615503528640, -6490489365360), (-637444227420, -6819599847060), 15, 2742063564240⟩,
  ⟨(-637444227420, -6819599847060), (-631460400480, -6777713058480), 7, -2357490255120⟩,
  ⟨(-631460400480, -6777713058480), (-719212614120, -8357252904000), 18, 4588574150160⟩,
  ⟨(-719212614120, -8357252904000), (-1422828126720, -19615101105600), 16, 3150148921920⟩,
  ⟨(-1422828126720, -19615101105600), (-1221795123120, -17403738066000), 11, -3963991711680⟩,
  ⟨(-1221795123120, -17403738066000), (-1726389624960, -26486439099120), 18, 4588574150160⟩,
  ⟨(-1726389624960, -26486439099120), (-1055481467040, -17764633046160), 13, -4043373974640⟩,
  ⟨(-1055481467040, -17764633046160), (-964326551760, -16488464232240), 14, -2987892507600⟩,
  ⟨(-964326551760, -16488464232240), (-772638506640, -12463015284720), 21, 3762393354720⟩,
  ⟨(-772638506640, -12463015284720), (-430055155530, -8694598422510), 11, -3963991711680⟩,
  ⟨(-430055155530, -8694598422510), (-492868408032, -9888050220048), 19, -523550467440⟩,
  ⟨(-492868408032, -9888050220048), (-408628540320, -8708692072080), 14, -2987892507600⟩,
  ⟨(-408628540320, -8708692072080), (-570341772000, -11457817010640), 17, -1762006886640⟩,
  ⟨(-570341772000, -11457817010640), (-396179681040, -9193709828160), 13, -4043373974640⟩,
  ⟨(-396179681040, -9193709828160), (-5032509562080, -101920307448960), 20, -1270116207360⟩,
  ⟨(-5032509562080, -101920307448960), (-2142971911080, -41240016777960), 21, 3762393354720⟩,
  ⟨(-2142971911080, -41240016777960), (-586637251200, -11669658240240), 19, -523550467440⟩,
  ⟨(-586637251200, -11669658240240), (-975720916170, -16727745884850), 13, -4043373974640⟩,
  ⟨(-975720916170, -16727745884850), (-1381100060340, -25240707912420), 21, 3762393354720⟩,
  ⟨(-1381100060340, -25240707912420), (-6350581036800, -109721884512240), 17, -1762006886640⟩,
  ⟨(-6350581036800, -109721884512240), (-1894116664440, -29505525809760), 18, 4588574150160⟩,
  ⟨(-1894116664440, -29505525809760), (-3069020714760, -45954182514240), 14, -2987892507600⟩,
  ⟨(-3069020714760, -45954182514240), (-2397840965520, -35215306526400), 16, 3150148921920⟩,
  ⟨(-2397840965520, -35215306526400), (-3392718769440, -48148717977360), 13, -4043373974640⟩,
  ⟨(-3392718769440, -48148717977360), (-1676513818980, -22405643720460), 15, 2742063564240⟩,
  ⟨(-1676513818980, -22405643720460), (-7342510134960, -84731603196240), 11, -3963991711680⟩,
  ⟨(-7342510134960, -84731603196240), (-1147201735680, -10387902404880), 12, 3378518423280⟩,
  ⟨(-1147201735680, -10387902404880), (-1934040588480, -15895774374480), 7, -2357490255120⟩,
  ⟨(-1934040588480, -15895774374480), (-1571582572560, -12271194215280), 10, 3444631510320⟩,
  ⟨(-1571582572560, -12271194215280), (-2115269596440, -17164377430200), 9, 1873048937760⟩,
  ⟨(-2115269596440, -17164377430200), (-5894074826640, -43616014041600), 7, -2357490255120⟩,
  ⟨(-5894074826640, -43616014041600), (-1123456894560, -5451070584960), 8, 3536584571520⟩,
  ⟨(-1123456894560, -5451070584960), (-1296887351760, -6318222870960), 5, 166213887840⟩,
  ⟨(-1296887351760, -6318222870960), (-1036741665960, -4757348756160), 6, 1463101239600⟩,
  ⟨(-1036741665960, -4757348756160), (-1014463417968, -4579122772224), 8, 3536584571520⟩,
  ⟨(-1014463417968, -4579122772224), (-2530920712320, -9128494655280), 3, -1535732518320⟩,
  ⟨(-2530920712320, -9128494655280), (-845424980400, -2386511727600), 4, 995188194000⟩,
  ⟨(-845424980400, -2386511727600), (-4812753385440, -6353840132640), 1, -1541086747200⟩,
  ⟨(-4812753385440, -6353840132640), (-82306719495, 3107053199250), 2, 3271666638240⟩,
  ⟨(-82306719495, 3107053199250), (275393598480, 9545658922800), 18, 4588574150160⟩,
  ⟨(275393598480, 9545658922800), (-17369906400, 3397625320320), 21, 3762393354720⟩,
  ⟨(-17369906400, 3397625320320), (-44152988880, 3183360660480), 8, 3536584571520⟩,
  ⟨(-44152988880, 3183360660480), (-25827721920, 3220011194400), 2, 3271666638240⟩,
  ⟨(-25827721920, 3220011194400), (-28887440400, 3155757106320), 21, 3762393354720⟩,
  ⟨(-28887440400, 3155757106320), (-21620609010, 3228425420220), 10, 3444631510320⟩,
  ⟨(-21620609010, 3228425420220), (-10685178504, 3250296281232), 2, 3271666638240⟩,
  ⟨(-10685178504, 3250296281232), (-42652770160, 2866685181360), 12, 3378518423280⟩,
  ⟨(-42652770160, 2866685181360), (-122448886560, 1190966736960), 21, 3762393354720⟩,
  ⟨(-122448886560, 1190966736960), (-168704768232, 450872630208), 16, 3150148921920⟩,
  ⟨(-168704768232, 450872630208), (-153286141008, 543384393552), 6, 1463101239600⟩,
  ⟨(-153286141008, 543384393552), (-157445368080, 456040625040), 21, 3762393354720⟩,
  ⟨(-157445368080, 456040625040), (-144835771080, 569526998040), 9, 1873048937760⟩,
  ⟨(-144835771080, 569526998040), (-158806851840, 359960786640), 15, 2742063564240⟩,
  ⟨(-158806851840, 359960786640), (101249244096, 1400185170384), 4, 995188194000⟩,
  ⟨(101249244096, 1400185170384), (49268882520, 412558300440), 19, -523550467440⟩,
  ⟨(49268882520, 412558300440), (-257584967640, -1121710950360), 5, 166213887840⟩,
  ⟨(-257584967640, -1121710950360), (-170054965080, 191239088040), 15, 2742063564240⟩,
  ⟨(-170054965080, 191239088040), (-162776774160, 344081097360), 21, 3762393354720⟩,
  ⟨(-162776774160, 344081097360), (-175572148752, 292899598992), 4, 995188194000⟩,
  ⟨(-175572148752, 292899598992), (-182442854880, 231063243840), 9, 1873048937760⟩,
  ⟨(-182442854880, 231063243840), (-179580060660, 276867951360), 16, 3150148921920⟩,
  ⟨(-179580060660, 276867951360), (-256670425440, -31493507760), 4, 995188194000⟩,
  ⟨(-256670425440, -31493507760), (-260456075880, -99635215680), 18, 4588574150160⟩,
  ⟨(-260456075880, -99635215680), (-319236197280, -452315944080), 6, 1463101239600⟩,
  ⟨(-319236197280, -452315944080), (-413905171680, -1588343636880), 12, 3378518423280⟩,
  ⟨(-413905171680, -1588343636880), (-384599174960, -1588343636880), 0, -1588343636880⟩,
  ⟨(-384599174960, -1588343636880), (-301725023600, -842476274640), 9, 1873048937760⟩,
  ⟨(-301725023600, -842476274640), (-340181558640, -1534693905360), 18, 4588574150160⟩,
  ⟨(-340181558640, -1534693905360), (-271266821280, -1190120218560), 5, 166213887840⟩,
  ⟨(-271266821280, -1190120218560), (-296155784925, -1588343636880), 16, 3150148921920⟩,
  ⟨(-296155784925, -1588343636880), (-288693813408, -1588343636880), 0, -1588343636880⟩,
  ⟨(-288693813408, -1588343636880), (-305939307960, -1847026055160), 15, 2742063564240⟩,
  ⟨(-305939307960, -1847026055160), (-265174005096, -1806260752296), 1, -1541086747200⟩,
  ⟨(-265174005096, -1806260752296), (-254796999600, -1588343636880), 21, 3762393354720⟩,
  ⟨(-254796999600, -1588343636880), (-56041745760, -1588343636880), 0, -1588343636880⟩,
  ⟨(-56041745760, -1588343636880), (-56529793320, -1597616540520), 19, -523550467440⟩,
  ⟨(-56529793320, -1597616540520), (-47256889680, -1588343636880), 1, -1541086747200⟩,
  ⟨(-47256889680, -1588343636880), (-17537039520, -1588343636880), 0, -1588343636880⟩,
  ⟨(-17537039520, -1588343636880), (-15624488880, -1582605984960), 3, -1535732518320⟩,
  ⟨(-15624488880, -1582605984960), (-15911371476, -1588343636880), 20, -1270116207360⟩,
  ⟨(-15911371476, -1588343636880), (10215485280, -1588343636880), 0, -1588343636880⟩,
  ⟨(10215485280, -1588343636880), (-59548336848, -2774328613056), 17, -1762006886640⟩,
  ⟨(-59548336848, -2774328613056), (90057464640, -1727088002640), 7, -2357490255120⟩,
  ⟨(90057464640, -1727088002640), (99967776480, -1588343636880), 14, -2987892507600⟩,
  ⟨(99967776480, -1588343636880), (109878088320, -1588343636880), 0, -1588343636880⟩,
  ⟨(109878088320, -1588343636880), (136067251320, -1405019495880), 7, -2357490255120⟩,
  ⟨(136067251320, -1405019495880), (111292750800, -1429793996400), 1, -1541086747200⟩,
  ⟨(111292750800, -1429793996400), (132014544480, -1139688884880), 14, -2987892507600⟩,
  ⟨(132014544480, -1139688884880), (16162454880, -1487245153680), 3, -1535732518320⟩,
  ⟨(16162454880, -1487245153680), (13807508715, -1527279238485), 17, -1762006886640⟩,
  ⟨(13807508715, -1527279238485), (-14261607360, -1555348354560), 1, -1541086747200⟩,
  ⟨(-14261607360, -1555348354560), (95755339680, 644990586240), 20, -1270116207360⟩,
  ⟨(95755339680, 644990586240), (160685064540, 969639210540), 5, 166213887840⟩,
  ⟨(160685064540, 969639210540), (212091929280, 1843555911120), 17, -1762006886640⟩,
  ⟨(212091929280, 1843555911120), (141581525085, 1561514294340), 4, 995188194000⟩,
  ⟨(141581525085, 1561514294340), (195229817640, 2634480145440), 20, -1270116207360⟩,
  ⟨(195229817640, 2634480145440), (152819362080, 2380017412080), 6, 1463101239600⟩,
  ⟨(152819362080, 2380017412080), (223248065040, 3718162768320), 19, -523550467440⟩,
  ⟨(223248065040, 3718162768320), (199802528640, 3671271695520), 2, 3271666638240⟩,
  ⟨(199802528640, 3671271695520), (-136649232720, 643205843280), 9, 1873048937760⟩,
  ⟨(-136649232720, 643205843280), (-142106924960, 610459689840), 6, 1463101239600⟩,
  ⟨(-142106924960, 610459689840), (40738698000, 3353144034240), 15, 2742063564240⟩,
  ⟨(40738698000, 3353144034240), (8679836880, 3289026312000), 2, 3271666638240⟩,
  ⟨(8679836880, 3289026312000), (48304456200, 3923020221120), 16, 3150148921920⟩,
  ⟨(48304456200, 3923020221120), (45976530600, 3904396816320), 8, 3536584571520⟩,
  ⟨(45976530600, 3904396816320), (33056543520, 3775196945520), 10, 3444631510320⟩,
  ⟨(33056543520, 3775196945520), (57092375340, 4063626927360), 12, 3378518423280⟩,
  ⟨(57092375340, 4063626927360), (49080431400, 3935435824320), 16, 3150148921920⟩,
  ⟨(49080431400, 3935435824320), (140513589216, 4849767402480), 10, 3444631510320⟩,
  ⟨(140513589216, 4849767402480), (113503001040, 4444608579840), 15, 2742063564240⟩,
  ⟨(113503001040, 4444608579840), (369103185360, 6489410054400), 8, 3536584571520⟩,
  ⟨(369103185360, 6489410054400), (239659940520, 4029988402440), 19, -523550467440⟩,
  ⟨(239659940520, 4029988402440), (285742285920, 4444729511040), 9, 1873048937760⟩,
  ⟨(285742285920, 4444729511040), (252321269200, 3776309176640), 20, -1270116207360⟩,
  ⟨(252321269200, 3776309176640), (335578234992, 3942823108224), 2, 3271666638240⟩,
  ⟨(335578234992, 3942823108224), (293191647840, 3222251126640), 17, -1762006886640⟩,
  ⟨(293191647840, 3222251126640), (452141349660, 4175949337560), 6, 1463101239600⟩,
  ⟨(452141349660, 4175949337560), (521629928820, 4314926495880), 2, 3271666638240⟩,
  ⟨(521629928820, 4314926495880), (556374218400, 4801346550000), 14, -2987892507600⟩,
  ⟨(556374218400, 4801346550000), (786639316320, 6182937137520), 6, 1463101239600⟩,
  ⟨(786639316320, 6182937137520), (1515991709232, 15664518245376), 13, -4043373974640⟩,
  ⟨(1515991709232, 15664518245376), (1087412846520, 12235887343680), 8, 3536584571520⟩,
  ⟨(1087412846520, 12235887343680), (972188289072, 10622743539408), 14, -2987892507600⟩,
  ⟨(972188289072, 10622743539408), (454381978050, 5962486740210), 9, 1873048937760⟩,
  ⟨(454381978050, 5962486740210), (588732384240, 8246443645440), 17, -1762006886640⟩,
  ⟨(588732384240, 8246443645440), (400558398240, 6741051757440), 8, 3536584571520⟩,
  ⟨(400558398240, 6741051757440), (471474771768, 8159379228000), 20, -1270116207360⟩,
  ⟨(471474771768, 8159379228000), (440909108640, 7853722596720), 10, 3444631510320⟩,
  ⟨(440909108640, 7853722596720), (557438412960, 10067779378800), 19, -523550467440⟩,
  ⟨(557438412960, 10067779378800), (212151619680, 5924337859440), 12, 3378518423280⟩,
  ⟨(212151619680, 5924337859440), (802435954320, 14778602879040), 15, 2742063564240⟩,
  ⟨(802435954320, 14778602879040), (2929345178760, 57316787367840), 20, -1270116207360⟩,
  ⟨(2929345178760, 57316787367840), (5112124617600, 96606817266960), 18, 4588574150160⟩,
  ⟨(5112124617600, 96606817266960), (1224566463120, 22743212331840), 19, -523550467440⟩,
  ⟨(1224566463120, 22743212331840), (4912155808560, 81744641858880), 16, 3150148921920⟩,
  ⟨(4912155808560, 81744641858880), (2252035225440, 36522591945840), 17, -1762006886640⟩,
  ⟨(2252035225440, 36522591945840), (816403507920, 14988116183040), 15, 2742063564240⟩,
  ⟨(816403507920, 14988116183040), (746565739920, 13661198591040), 19, -523550467440⟩,
  ⟨(746565739920, 13661198591040), (581079328830, 10351470369240), 20, -1270116207360⟩,
  ⟨(581079328830, 10351470369240), (1028105061984, 15715779167088), 12, 3378518423280⟩,
  ⟨(1028105061984, 15715779167088), (743805485280, 10882686363120), 17, -1762006886640⟩,
  ⟨(743805485280, 10882686363120), (1608131004480, 19525941555120), 10, 3444631510320⟩,
  ⟨(1608131004480, 19525941555120), (3183205465440, 41576984008560), 14, -2987892507600⟩,
  ⟨(3183205465440, 41576984008560), (7421892397920, 92441227198320), 12, 3378518423280⟩,
  ⟨(7421892397920, 92441227198320), (2496001828320, 28404649793520), 13, -4043373974640⟩,
  ⟨(2496001828320, 28404649793520), (7408623222000, 77530863730320), 10, 3444631510320⟩,
  ⟨(7408623222000, 77530863730320), (2918520324720, 28139731860240), 11, -3963991711680⟩,
  ⟨(2918520324720, 28139731860240), (1663535633760, 16844869641600), 9, 1873048937760⟩,
  ⟨(1663535633760, 16844869641600), (2500192094400, 23538121326720), 8, 3536584571520⟩,
  ⟨(2500192094400, 23538121326720), (1085418590256, 7975612781136), 11, -3963991711680⟩,
  ⟨(1085418590256, 7975612781136), (3820591494720, 24386650207920), 6, 1463101239600⟩,
  ⟨(3820591494720, 24386650207920), (1261852071480, 6475474245240), 7, -2357490255120⟩,
  ⟨(1261852071480, 6475474245240), (1035150916800, 5341968471840), 5, 166213887840⟩,
  ⟨(1035150916800, 5341968471840), (1125831378672, 5523329395584), 2, 3271666638240⟩,
  ⟨(1125831378672, 5523329395584), (1117559483040, 5465426126160), 7, -2357490255120⟩,
  ⟨(1117559483040, 5465426126160), (1138239222120, 5548145082480), 4, 995188194000⟩,
  ⟨(1138239222120, 5548145082480), (4807399156560, 12886464951360), 2, 3271666638240⟩,
  ⟨(4807399156560, 12886464951360), (303532399170, -625135320810), 3, -1535732518320⟩,
  ⟨(303532399170, -625135320810), (688367599920, 3608051887440), 11, -3963991711680⟩,
  ⟨(688367599920, 3608051887440), (828974306160, 4311085418640), 5, 166213887840⟩,
  ⟨(828974306160, 4311085418640), (708454272240, 3829005282960), 4, 995188194000⟩,
  ⟨(708454272240, 3829005282960), (803962038880, 4879590716000), 11, -3963991711680⟩,
  ⟨(803962038880, 4879590716000), (665003692080, 4601674022400), 2, 3271666638240⟩,
  ⟨(665003692080, 4601674022400), (559840240960, 3234549157840), 13, -4043373974640⟩,
  ⟨(559840240960, 3234549157840), (398308070160, 2588420474640), 4, 995188194000⟩,
  ⟨(398308070160, 2588420474640), (350456266160, 1918495218640), 14, -2987892507600⟩,
  ⟨(350456266160, 1918495218640), (526198482810, 2797206301890), 5, 166213887840⟩,
  ⟨(526198482810, 2797206301890), (280980619920, -390625915680), 13, -4043373974640⟩,
  ⟨(280980619920, -390625915680), (205439434200, -919414215720), 7, -2357490255120⟩,
  ⟨(205439434200, -919414215720), (250764145632, -783440081424), 3, -1535732518320⟩,
  ⟨(250764145632, -783440081424), (208523935620, -1332562811580), 13, -4043373974640⟩,
  ⟨(208523935620, -1332562811580), (242290496448, -1298796250752), 1, -1541086747200⟩,
  ⟨(242290496448, -1298796250752), (215968006800, -1588343636880), 11, -3963991711680⟩,
  ⟨(215968006800, -1588343636880), (188848487520, -1588343636880), 0, -1588343636880⟩,
  ⟨(188848487520, -1588343636880), (39691131480, -3527389265400), 13, -4043373974640⟩,
  ⟨(39691131480, -3527389265400), (-299319500480, -7256506216960), 11, -3963991711680⟩,
  ⟨(-299319500480, -7256506216960), (-286296050040, -6996037208160), 20, -1270116207360⟩,
  ⟨(-286296050040, -6996037208160), (-325366401360, -7543022126640), 14, -2987892507600⟩,
  ⟨(-325366401360, -7543022126640), (-366997470840, -8000963890920), 11, -3963991711680⟩,
  ⟨(-366997470840, -8000963890920), (-163963559760, -4549387402560), 17, -1762006886640⟩,
  ⟨(-163963559760, -4549387402560), (-83644157520, -2942999357760), 20, -1270116207360⟩,
  ⟨(-83644157520, -2942999357760), (-152828315640, -3427288464600), 7, -2357490255120⟩,
  ⟨(-152828315640, -3427288464600), (-63261378180, -1725516652860), 19, -523550467440⟩,
  ⟨(-63261378180, -1725516652860), (-294340326280, -2418753497160), 3, -1535732518320⟩,
  ⟨(-294340326280, -2418753497160), (-437134543560, -5417432060040), 21, 3762393354720⟩,
  ⟨(-437134543560, -5417432060040), (-611959908560, -6641209615040), 7, -2357490255120⟩,
  ⟨(-611959908560, -6641209615040), (-408085357680, -3379216800960), 16, 3150148921920⟩,
  ⟨(-408085357680, -3379216800960), (-356483006880, -2605181538960), 15, 2742063564240⟩,
  ⟨(-356483006880, -2605181538960), (-360452418480, -2617089773760), 3, -1535732518320⟩,
  ⟨(-360452418480, -2617089773760), (-312749044608, -1853835791808), 16, 3150148921920⟩,
  ⟨(-312749044608, -1853835791808), (-360568288080, -1901655035280), 1, -1541086747200⟩,
  ⟨(-360568288080, -1901655035280), (-343162099280, -1588343636880), 18, 4588574150160⟩,
  ⟨(-343162099280, -1588343636880), (-350911504944, -1588343636880), 0, -1588343636880⟩,
  ⟨(-350911504944, -1588343636880), (-426708762480, -1967329924560), 5, 166213887840⟩,
  ⟨(-426708762480, -1967329924560), (-426766960620, -1967853707820), 9, 1873048937760⟩,
  ⟨(-426766960620, -1967853707820), (-426825158760, -1967911905960), 1, -1541086747200⟩,
  ⟨(-426825158760, -1967911905960), (-458900647920, -2128289351760), 5, 166213887840⟩,
  ⟨(-458900647920, -2128289351760), (-447236833680, -1988323580880), 12, 3378518423280⟩,
  ⟨(-447236833680, -1988323580880), (-553968695280, -2095055442480), 1, -1541086747200⟩,
  ⟨(-553968695280, -2095055442480), (-503297514720, -1588343636880), 10, 3444631510320⟩,
  ⟨(-503297514720, -1588343636880), (-508574146080, -1588343636880), 0, -1588343636880⟩,
  ⟨(-508574146080, -1588343636880), (-495382567680, -1509194166480), 6, 1463101239600⟩,
  ⟨(-495382567680, -1509194166480), (-408240552720, -637774016880), 10, 3444631510320⟩,
  ⟨(-408240552720, -637774016880), (-297916278660, -196476920640), 4, 995188194000⟩,
  ⟨(-297916278660, -196476920640), (-201675954480, 958406969520), 12, 3378518423280⟩,
  ⟨(-201675954480, 958406969520), (-105198957864, 2694992908608), 18, 4588574150160⟩,
  ⟨(-105198957864, 2694992908608), (-635349094380, -1546208183520), 8, 3536584571520⟩,
  ⟨(-635349094380, -1546208183520), (-645882957720, -1588343636880), 4, 995188194000⟩]

private theorem rows0 : block edges 0 8 = true := by decide +kernel
private theorem rows8 : block edges 8 8 = true := by decide +kernel
private theorem rows16 : block edges 16 8 = true := by decide +kernel
private theorem rows24 : block edges 24 8 = true := by decide +kernel
private theorem rows32 : block edges 32 8 = true := by decide +kernel
private theorem rows40 : block edges 40 8 = true := by decide +kernel
private theorem rows48 : block edges 48 8 = true := by decide +kernel
private theorem rows56 : block edges 56 8 = true := by decide +kernel
private theorem rows64 : block edges 64 8 = true := by decide +kernel
private theorem rows72 : block edges 72 8 = true := by decide +kernel
private theorem rows80 : block edges 80 8 = true := by decide +kernel
private theorem rows88 : block edges 88 8 = true := by decide +kernel
private theorem rows96 : block edges 96 8 = true := by decide +kernel
private theorem rows104 : block edges 104 8 = true := by decide +kernel
private theorem rows112 : block edges 112 8 = true := by decide +kernel
private theorem rows120 : block edges 120 8 = true := by decide +kernel
private theorem rows128 : block edges 128 8 = true := by decide +kernel
private theorem rows136 : block edges 136 8 = true := by decide +kernel
private theorem rows144 : block edges 144 8 = true := by decide +kernel
private theorem rows152 : block edges 152 8 = true := by decide +kernel
private theorem rows160 : block edges 160 8 = true := by decide +kernel
private theorem rows168 : block edges 168 8 = true := by decide +kernel
private theorem rows176 : block edges 176 8 = true := by decide +kernel
private theorem rows184 : block edges 184 8 = true := by decide +kernel
private theorem rows192 : block edges 192 8 = true := by decide +kernel
private theorem rows200 : block edges 200 8 = true := by decide +kernel
private theorem rows208 : block edges 208 8 = true := by decide +kernel
private theorem rows216 : block edges 216 4 = true := by decide +kernel

private theorem range8to24 : block edges 8 16 = true :=
  joinBlocks edges 8 8 8 rows8 rows16
private theorem range0to24 : block edges 0 24 = true :=
  joinBlocks edges 0 8 16 rows0 range8to24
private theorem range24to40 : block edges 24 16 = true :=
  joinBlocks edges 24 8 8 rows24 rows32
private theorem range40to56 : block edges 40 16 = true :=
  joinBlocks edges 40 8 8 rows40 rows48
private theorem range24to56 : block edges 24 32 = true :=
  joinBlocks edges 24 16 16 range24to40 range40to56
private theorem range0to56 : block edges 0 56 = true :=
  joinBlocks edges 0 24 32 range0to24 range24to56
private theorem range64to80 : block edges 64 16 = true :=
  joinBlocks edges 64 8 8 rows64 rows72
private theorem range56to80 : block edges 56 24 = true :=
  joinBlocks edges 56 8 16 rows56 range64to80
private theorem range80to96 : block edges 80 16 = true :=
  joinBlocks edges 80 8 8 rows80 rows88
private theorem range96to112 : block edges 96 16 = true :=
  joinBlocks edges 96 8 8 rows96 rows104
private theorem range80to112 : block edges 80 32 = true :=
  joinBlocks edges 80 16 16 range80to96 range96to112
private theorem range56to112 : block edges 56 56 = true :=
  joinBlocks edges 56 24 32 range56to80 range80to112
private theorem range0to112 : block edges 0 112 = true :=
  joinBlocks edges 0 56 56 range0to56 range56to112
private theorem range120to136 : block edges 120 16 = true :=
  joinBlocks edges 120 8 8 rows120 rows128
private theorem range112to136 : block edges 112 24 = true :=
  joinBlocks edges 112 8 16 rows112 range120to136
private theorem range136to152 : block edges 136 16 = true :=
  joinBlocks edges 136 8 8 rows136 rows144
private theorem range152to168 : block edges 152 16 = true :=
  joinBlocks edges 152 8 8 rows152 rows160
private theorem range136to168 : block edges 136 32 = true :=
  joinBlocks edges 136 16 16 range136to152 range152to168
private theorem range112to168 : block edges 112 56 = true :=
  joinBlocks edges 112 24 32 range112to136 range136to168
private theorem range176to192 : block edges 176 16 = true :=
  joinBlocks edges 176 8 8 rows176 rows184
private theorem range168to192 : block edges 168 24 = true :=
  joinBlocks edges 168 8 16 rows168 range176to192
private theorem range192to208 : block edges 192 16 = true :=
  joinBlocks edges 192 8 8 rows192 rows200
private theorem range208to220 : block edges 208 12 = true :=
  joinBlocks edges 208 8 4 rows208 rows216
private theorem range192to220 : block edges 192 28 = true :=
  joinBlocks edges 192 16 12 range192to208 range208to220
private theorem range168to220 : block edges 168 52 = true :=
  joinBlocks edges 168 24 28 range168to192 range192to220
private theorem range112to220 : block edges 112 108 = true :=
  joinBlocks edges 112 56 52 range112to168 range168to220
private theorem range0to220 : block edges 0 220 = true :=
  joinBlocks edges 0 112 108 range0to112 range112to220

private theorem drawing : RealDrawing 22 220 lines edges := by
  have size_eq : edges.size = 220 := by decide
  apply realize (by decide) (by decide) size_eq (by decide) (by decide +kernel)
  rw [size_eq]
  simpa only [block, Nat.zero_add] using range0to220

theorem maximum : IsGreatest (possible 22) 220 :=
  greatest_of_witness (attainable drawing) (by decide)

end N22

namespace N24

private def lines : List (ℤ × ℤ) :=
  [(0, 4593928379040), (1, -66012287861520), (2, 20067649842240), (3, 9027229891680), (4, 8775581134320), (5, -61825280877360), (6, -86406545665440), (7, 59019664944240), (8, -89169327767520), (9, 55084306717440), (10, -80174223249120), (11, 42989103677520), (12, -76817121741360), (13, -54779115671280), (14, 7185375156960), (15, 29255506600320), (16, 50747381324640), (17, 3078681606000), (18, -6591055751280), (19, -67083133637520), (20, -47406342503520), (21, 96563517850800), (22, 43428150445680), (23, 77363253087120)]

private def edges : Array Edge := #[
  ⟨(-7775105223600, 4593928379040), (-7736860731600, 4593928379040), 0, 4593928379040⟩,
  ⟨(-7736860731600, 4593928379040), (-5002379553600, 10062890735040), 2, 20067649842240⟩,
  ⟨(-5002379553600, 10062890735040), (-3456600927780, 23974898367420), 9, 55084306717440⟩,
  ⟨(-3456600927780, 23974898367420), (-2681703779040, 40247738490960), 21, 96563517850800⟩,
  ⟨(-2681703779040, 40247738490960), (-1146474258930, 50994345131730), 7, 59019664944240⟩,
  ⟨(-1146474258930, 50994345131730), (9600132381840, 298166297869440), 23, 77363253087120⟩,
  ⟨(9600132381840, 298166297869440), (53135367405120, 1212406233358320), 21, 96563517850800⟩,
  ⟨(53135367405120, 1212406233358320), (1219871813160, 70265330335200), 22, 43428150445680⟩,
  ⟨(1219871813160, 70265330335200), (919142624400, 65453663315040), 16, 50747381324640⟩,
  ⟨(919142624400, 65453663315040), (1039434299904, 66295705043568), 7, 59019664944240⟩,
  ⟨(1039434299904, 66295705043568), (896627405520, 63153953367120), 22, 43428150445680⟩,
  ⟨(896627405520, 63153953367120), (1967679113400, 72793418738040), 9, 55084306717440⟩,
  ⟨(1967679113400, 72793418738040), (3720519792990, 85063303495170), 7, 59019664944240⟩,
  ⟨(3720519792990, 85063303495170), (4304800019520, 93827506893120), 15, 29255506600320⟩,
  ⟨(4304800019520, 93827506893120), (6047601519960, 109512720397080), 9, 55084306717440⟩,
  ⟨(6047601519960, 109512720397080), (6651737011920, 116158210808640), 11, 42989103677520⟩,
  ⟨(6651737011920, 116158210808640), (6500703138930, 113590634967810), 17, 3078681606000⟩,
  ⟨(6500703138930, 113590634967810), (6852818052080, 116759669186160), 9, 55084306717440⟩,
  ⟨(6852818052080, 116759669186160), (5964610972320, 100771941750480), 18, -6591055751280⟩,
  ⟨(5964610972320, 100771941750480), (7404898541040, 110853954731520), 7, 59019664944240⟩,
  ⟨(7404898541040, 110853954731520), (3444107727060, 55402883335800), 14, 7185375156960⟩,
  ⟨(3444107727060, 55402883335800), (1666169099595, 23399988041430), 18, -6591055751280⟩,
  ⟨(1666169099595, 23399988041430), (3748555130320, 27564760102880), 2, 20067649842240⟩,
  ⟨(3748555130320, 27564760102880), (3511370227365, 22821062043780), 20, -47406342503520⟩,
  ⟨(3511370227365, 22821062043780), (5057247651456, 29004571740144), 4, 8775581134320⟩,
  ⟨(5057247651456, 29004571740144), (4756897720575, 23297923053405), 19, -67083133637520⟩,
  ⟨(4756897720575, 23297923053405), (6380634556296, 28169133560568), 3, 9027229891680⟩,
  ⟨(6380634556296, 28169133560568), (6804251410320, 33676152662880), 13, -54779115671280⟩,
  ⟨(6804251410320, 33676152662880), (9688477158360, 39444604158960), 2, 20067649842240⟩,
  ⟨(9688477158360, 39444604158960), (9538261292560, 37642013769360), 12, -76817121741360⟩,
  ⟨(9538261292560, 37642013769360), (11040419950560, 42148489743360), 3, 9027229891680⟩,
  ⟨(11040419950560, 42148489743360), (18206162934960, 56479975712160), 2, 20067649842240⟩,
  ⟨(18206162934960, 56479975712160), (19639311531840, 67945164487200), 8, -89169327767520⟩,
  ⟨(19639311531840, 67945164487200), (12743064734400, 47256424094880), 3, 9027229891680⟩,
  ⟨(12743064734400, 47256424094880), (14824967397240, 68075450723280), 10, -80174223249120⟩,
  ⟨(14824967397240, 68075450723280), (10699087859460, 51571932572160), 4, 8775581134320⟩,
  ⟨(10699087859460, 51571932572160), (27167357337120, 249191166304080), 12, -76817121741360⟩,
  ⟨(27167357337120, 249191166304080), (18966463435920, 191784908995680), 7, 59019664944240⟩,
  ⟨(18966463435920, 191784908995680), (7061632978400, 37022113047920), 13, -54779115671280⟩,
  ⟨(7061632978400, 37022113047920), (5646034353960, 31359718550160), 4, 8775581134320⟩,
  ⟨(5646034353960, 31359718550160), (5126516675280, 30320683192800), 2, 20067649842240⟩,
  ⟨(5126516675280, 30320683192800), (10508566548480, 132579630783600), 19, -67083133637520⟩,
  ⟨(10508566548480, 132579630783600), (8186615957520, 116325976646880), 7, 59019664944240⟩,
  ⟨(8186615957520, 116325976646880), (9098619610080, 134566049698080), 20, -47406342503520⟩,
  ⟨(9098619610080, 134566049698080), (9579786312096, 141302383526304), 14, 7185375156960⟩,
  ⟨(9579786312096, 141302383526304), (9317331747360, 138940292443680), 9, 55084306717440⟩,
  ⟨(9317331747360, 138940292443680), (10043938464560, 153472426787680), 20, -47406342503520⟩,
  ⟨(10043938464560, 153472426787680), (7082879918400, 120900782779920), 11, 42989103677520⟩,
  ⟨(7082879918400, 120900782779920), (9669737357280, 167464216679760), 18, -6591055751280⟩,
  ⟨(9669737357280, 167464216679760), (13088412497160, 225581694057720), 17, 3078681606000⟩,
  ⟨(13088412497160, 225581694057720), (11948854117200, 208488318358320), 15, 29255506600320⟩,
  ⟨(11948854117200, 208488318358320), (20407643376120, 360746525018880), 18, -6591055751280⟩,
  ⟨(20407643376120, 360746525018880), (24538430957040, 443362276637280), 20, -47406342503520⟩,
  ⟨(24538430957040, 443362276637280), (28669218537960, 509454877932000), 16, 50747381324640⟩,
  ⟨(28669218537960, 509454877932000), (60492077886240, 1082266346201040), 18, -6591055751280⟩,
  ⟨(60492077886240, 1082266346201040), (39276838320720, 679176794456160), 19, -67083133637520⟩,
  ⟨(39276838320720, 679176794456160), (47668699718640, 813446576822880), 16, 50747381324640⟩,
  ⟨(47668699718640, 813446576822880), (16828341369840, 289160484893280), 17, 3078681606000⟩,
  ⟨(16828341369840, 289160484893280), (15332369820768, 259241053911840), 20, -47406342503520⟩,
  ⟨(15332369820768, 259241053911840), (24084660059460, 390525407492220), 15, 29255506600320⟩,
  ⟨(24084660059460, 390525407492220), (14853701758896, 215137199781504), 19, -67083133637520⟩,
  ⟨(14853701758896, 215137199781504), (11934576173520, 174269441586240), 14, 7185375156960⟩,
  ⟨(11934576173520, 174269441586240), (13759029664380, 194338429985700), 11, 42989103677520⟩,
  ⟨(13759029664380, 194338429985700), (12216744035496, 165035003036904), 19, -67083133637520⟩,
  ⟨(12216744035496, 165035003036904), (27465855597180, 302277007092060), 9, 55084306717440⟩,
  ⟨(27465855597180, 302277007092060), (48884109674400, 580714310095920), 13, -54779115671280⟩,
  ⟨(48884109674400, 580714310095920), (119806225418880, 1360857583285200), 11, 42989103677520⟩,
  ⟨(119806225418880, 1360857583285200), (43967142819600, 450788592093840), 12, -76817121741360⟩,
  ⟨(43967142819600, 450788592093840), (135258529966560, 1272411076416480), 9, 55084306717440⟩,
  ⟨(135258529966560, 1272411076416480), (46397962731120, 383805404062080), 10, -80174223249120⟩,
  ⟨(46397962731120, 383805404062080), (148188992711760, 1096342613926560), 7, 59019664944240⟩,
  ⟨(148188992711760, 1096342613926560), (24486227225460, 106720490036160), 8, -89169327767520⟩,
  ⟨(24486227225460, 106720490036160), (70600862011680, 291179029181040), 4, 8775581134320⟩,
  ⟨(70600862011680, 291179029181040), (35426255384520, 115305996045240), 5, -61825280877360⟩,
  ⟨(35426255384520, 115305996045240), (31811258519040, 104461005448800), 3, 9027229891680⟩,
  ⟨(31811258519040, 104461005448800), (26618548876920, 73304747596080), 6, -86406545665440⟩,
  ⟨(26618548876920, 73304747596080), (27297643573200, 74662936988640), 2, 20067649842240⟩,
  ⟨(27297643573200, 74662936988640), (24581264788080, 61081043063040), 5, -61825280877360⟩,
  ⟨(24581264788080, 61081043063040), (15166745674080, 4593928379040), 6, -86406545665440⟩,
  ⟨(15166745674080, 4593928379040), (70606216240560, 4593928379040), 0, 4593928379040⟩,
  ⟨(70606216240560, 4593928379040), (4078851560784, -61933436300736), 1, -66012287861520⟩,
  ⟨(4078851560784, -61933436300736), (1381391051040, -78118199359200), 6, -86406545665440⟩,
  ⟨(1381391051040, -78118199359200), (-2007835830000, -105232014407520), 8, -89169327767520⟩,
  ⟨(-2007835830000, -105232014407520), (-1486416309840, -95325043524480), 19, -67083133637520⟩,
  ⟨(-1486416309840, -95325043524480), (-1558080604080, -95755029289920), 6, -86406545665440⟩,
  ⟨(-1558080604080, -95755029289920), (-1678550753880, -96959730787920), 10, -80174223249120⟩,
  ⟨(-1678550753880, -96959730787920), (-1598237320680, -95995969589520), 12, -76817121741360⟩,
  ⟨(-1598237320680, -95995969589520), (-2785728797280, -103120918449120), 6, -86406545665440⟩,
  ⟨(-2785728797280, -103120918449120), (-1053253309680, -68471408697120), 20, -47406342503520⟩,
  ⟨(-1053253309680, -68471408697120), (-4518204284880, -113515771374720), 13, -54779115671280⟩,
  ⟨(-4518204284880, -113515771374720), (-6651290826180, -126314290622520), 6, -86406545665440⟩,
  ⟨(-6651290826180, -126314290622520), (-4248786548160, -83069213618160), 18, -6591055751280⟩,
  ⟨(-4248786548160, -83069213618160), (-5408663540280, -88868598578760), 5, -61825280877360⟩,
  ⟨(-5408663540280, -88868598578760), (-4318185591720, -70330473453240), 17, 3078681606000⟩,
  ⟨(-4318185591720, -70330473453240), (-5211449443200, -71223737304720), 1, -66012287861520⟩,
  ⟨(-5211449443200, -71223737304720), (-4530346911090, -56239481598300), 22, 43428150445680⟩,
  ⟨(-4530346911090, -56239481598300), (-185103341280, 4593928379040), 14, 7185375156960⟩,
  ⟨(-185103341280, 4593928379040), (-1045413188820, 4593928379040), 0, 4593928379040⟩,
  ⟨(-1045413188820, 4593928379040), (-1861811406000, 1328335510320), 4, 8775581134320⟩,
  ⟨(-1861811406000, 1328335510320), (-2024663406480, -1114444496880), 15, 29255506600320⟩,
  ⟨(-2024663406480, -1114444496880), (-1925142739520, 1075010176240), 22, 43428150445680⟩,
  ⟨(-1925142739520, 1075010176240), (-3497650015860, -5215018929120), 4, 8775581134320⟩,
  ⟨(-3497650015860, -5215018929120), (-3209242417920, -600497362080), 16, 50747381324640⟩,
  ⟨(-3209242417920, -600497362080), (-3416801159772, -1223173587636), 3, 9027229891680⟩,
  ⟨(-3416801159772, -1223173587636), (-3163883682960, 4593928379040), 23, 77363253087120⟩,
  ⟨(-3163883682960, 4593928379040), (-3490470481680, 4593928379040), 0, 4593928379040⟩,
  ⟨(-3490470481680, 4593928379040), (-2546828203920, 14973993434400), 11, 42989103677520⟩,
  ⟨(-2546828203920, 14973993434400), (-2191409391600, 15684831059040), 2, 20067649842240⟩,
  ⟨(-2191409391600, 15684831059040), (-2884590809100, 4593928379040), 16, 50747381324640⟩,
  ⟨(-2884590809100, 4593928379040), (-1765191912120, 4593928379040), 0, 4593928379040⟩,
  ⟨(-1765191912120, 4593928379040), (-1810574766000, 3595505593680), 22, 43428150445680⟩,
  ⟨(-1810574766000, 3595505593680), (-1685689725720, 3970160714520), 3, 9027229891680⟩,
  ⟨(-1685689725720, 3970160714520), (-1644105214752, 4593928379040), 15, 29255506600320⟩,
  ⟨(-1644105214752, 4593928379040), (-1477767170880, 4593928379040), 0, 4593928379040⟩,
  ⟨(-1477767170880, 4593928379040), (167441339520, 9529553910240), 3, 9027229891680⟩,
  ⟨(167441339520, 9529553910240), (159020597736, 9411663525264), 14, 7185375156960⟩,
  ⟨(159020597736, 9411663525264), (251648757360, 9782176163760), 4, 8775581134320⟩,
  ⟨(251648757360, 9782176163760), (424896306120, 10301918810040), 3, 9027229891680⟩,
  ⟨(424896306120, 10301918810040), (89132163120, 4593928379040), 17, 3078681606000⟩,
  ⟨(89132163120, 4593928379040), (621388007240, 4593928379040), 0, 4593928379040⟩,
  ⟨(621388007240, 4593928379040), (-3495366594720, -69507654456240), 18, -6591055751280⟩,
  ⟨(-3495366594720, -69507654456240), (-1046751746040, -67059039607560), 1, -66012287861520⟩,
  ⟨(-1046751746040, -67059039607560), (-961262558256, -66631593668640), 5, -61825280877360⟩,
  ⟨(-961262558256, -66631593668640), (-979260282000, -66991548143520), 20, -47406342503520⟩,
  ⟨(-979260282000, -66991548143520), (-936097682520, -66948385544040), 1, -66012287861520⟩,
  ⟨(-936097682520, -66948385544040), (-880770650760, -66229134131160), 13, -54779115671280⟩,
  ⟨(-880770650760, -66229134131160), (375560911440, -59947476320160), 5, -61825280877360⟩,
  ⟨(375560911440, -59947476320160), (59491432000, -65952796429520), 19, -67083133637520⟩,
  ⟨(59491432000, -65952796429520), (982257625440, -65030030236080), 1, -66012287861520⟩,
  ⟨(982257625440, -65030030236080), (-1390569729120, -93503958490800), 12, -76817121741360⟩,
  ⟨(-1390569729120, -93503958490800), (-1454565512400, -94719878373120), 19, -67083133637520⟩,
  ⟨(-1454565512400, -94719878373120), (1573548376400, -64438739485120), 10, -80174223249120⟩,
  ⟨(1573548376400, -64438739485120), (3308148558000, -62704139303520), 1, -66012287861520⟩,
  ⟨(3308148558000, -62704139303520), (9114682296720, -16251869393760), 8, -89169327767520⟩,
  ⟨(9114682296720, -16251869393760), (13283841851280, 4593928379040), 5, -61825280877360⟩,
  ⟨(13283841851280, 4593928379040), (8476815162816, 4593928379040), 0, 4593928379040⟩,
  ⟨(8476815162816, 4593928379040), (3669788474352, -43476338505600), 10, -80174223249120⟩,
  ⟨(3669788474352, -43476338505600), (2141691552000, -51116823117360), 5, -61825280877360⟩,
  ⟨(2141691552000, -51116823117360), (6784254176700, 4593928379040), 12, -76817121741360⟩,
  ⟨(6784254176700, 4593928379040), (4567157234640, 4593928379040), 0, 4593928379040⟩,
  ⟨(4567157234640, 4593928379040), (2050669661040, -28120410077760), 13, -54779115671280⟩,
  ⟨(2050669661040, -28120410077760), (3772476948240, 4593928379040), 19, -67083133637520⟩,
  ⟨(3772476948240, 4593928379040), (2600013544128, 4593928379040), 0, 4593928379040⟩,
  ⟨(2600013544128, 4593928379040), (3319621905600, 18986095608480), 20, -47406342503520⟩,
  ⟨(3319621905600, 18986095608480), (1041219042864, 12150887020272), 3, 9027229891680⟩,
  ⟨(1041219042864, 12150887020272), (1097616920400, 13166048815920), 18, -6591055751280⟩,
  ⟨(1097616920400, 13166048815920), (438223040640, 10528473296880), 4, 8775581134320⟩,
  ⟨(438223040640, 10528473296880), (1132597882416, 22332845607072), 17, 3078681606000⟩,
  ⟨(1132597882416, 22332845607072), (1073522890440, 22214695623120), 2, 20067649842240⟩,
  ⟨(1073522890440, 22214695623120), (1368897850320, 26349945061440), 14, 7185375156960⟩,
  ⟨(1368897850320, 26349945061440), (5594098333824, 98178353281008), 17, 3078681606000⟩,
  ⟨(5594098333824, 98178353281008), (4007640316680, 87073147161000), 7, 59019664944240⟩,
  ⟨(4007640316680, 87073147161000), (3433399269300, 80756495639820), 11, 42989103677520⟩,
  ⟨(3433399269300, 80756495639820), (-706758212160, 18654133417920), 15, 29255506600320⟩,
  ⟨(-706758212160, 18654133417920), (-1168025030172, 17731599781896), 2, 20067649842240⟩,
  ⟨(-1168025030172, 17731599781896), (-39913342560, 42550056909360), 22, 43428150445680⟩,
  ⟨(-39913342560, 42550056909360), (-1551655529424, 25920892853856), 11, 42989103677520⟩,
  ⟨(-1551655529424, 25920892853856), (619560770400, 60660353651040), 16, 50747381324640⟩,
  ⟨(619560770400, 60660353651040), (-1591353312120, 40762126908360), 9, 55084306717440⟩,
  ⟨(-1591353312120, 40762126908360), (-2728362059280, 14610925723680), 23, 77363253087120⟩,
  ⟨(-2728362059280, 14610925723680), (-4026098316240, 12015453209760), 2, 20067649842240⟩,
  ⟨(-4026098316240, 12015453209760), (-4379504260560, 4593928379040), 21, 96563517850800⟩,
  ⟨(-4379504260560, 4593928379040), (-5610042037600, 4593928379040), 0, 4593928379040⟩,
  ⟨(-5610042037600, 4593928379040), (-7676179470960, -14001308521200), 9, 55084306717440⟩,
  ⟨(-7676179470960, -14001308521200), (-4245234223230, -3708472778010), 3, 9027229891680⟩,
  ⟨(-4245234223230, -3708472778010), (-4887646077600, -10775003176080), 11, 42989103677520⟩,
  ⟨(-4887646077600, -10775003176080), (-3609877471200, -5663928750480), 4, 8775581134320⟩,
  ⟨(-3609877471200, -5663928750480), (-3802267394640, -10088896989600), 23, 77363253087120⟩,
  ⟨(-3802267394640, -10088896989600), (-7783977945744, -73796265807264), 16, 50747381324640⟩,
  ⟨(-7783977945744, -73796265807264), (-6804842461560, -72817130323080), 1, -66012287861520⟩,
  ⟨(-6804842461560, -72817130323080), (-6013468310850, -60946518062430), 15, 29255506600320⟩,
  ⟨(-6013468310850, -60946518062430), (-6517070043120, -72529357904640), 23, 77363253087120⟩,
  ⟨(-6517070043120, -72529357904640), (-5630589462960, -71642877324480), 1, -66012287861520⟩,
  ⟨(-5630589462960, -71642877324480), (-7667850670480, -100164534229760), 14, 7185375156960⟩,
  ⟨(-7667850670480, -100164534229760), (-6191378313120, -92782172442960), 5, -61825280877360⟩,
  ⟨(-6191378313120, -92782172442960), (-8069893767936, -134109512448912), 22, 43428150445680⟩,
  ⟨(-8069893767936, -134109512448912), (-8135020661040, -135216669631680), 17, 3078681606000⟩,
  ⟨(-8135020661040, -135216669631680), (-8114668506945, -135094556707110), 6, -86406545665440⟩,
  ⟨(-8114668506945, -135094556707110), (-9471248443800, -164939315317920), 22, 43428150445680⟩,
  ⟨(-9471248443800, -164939315317920), (-8257827201624, -155231945380512), 8, -89169327767520⟩,
  ⟨(-8257827201624, -155231945380512), (-9197895937230, -172153182621420), 18, -6591055751280⟩,
  ⟨(-9197895937230, -172153182621420), (-8465035859280, -164824581841920), 10, -80174223249120⟩,
  ⟨(-8465035859280, -164824581841920), (-6878042419248, -144193667121504), 13, -54779115671280⟩,
  ⟨(-6878042419248, -144193667121504), (-4497552259200, -125149745841120), 8, -89169327767520⟩,
  ⟨(-4497552259200, -125149745841120), (-3276788074560, -112942103994720), 10, -80174223249120⟩,
  ⟨(-3276788074560, -112942103994720), (-3480248772000, -117011317943520), 20, -47406342503520⟩,
  ⟨(-3480248772000, -117011317943520), (-3088051506540, -113873739819840), 8, -89169327767520⟩,
  ⟨(-3088051506540, -113873739819840), (-3676347404730, -120933290598120), 12, -76817121741360⟩,
  ⟨(-3676347404730, -120933290598120), (-19676791134000, -440942165183520), 20, -47406342503520⟩,
  ⟨(-19676791134000, -440942165183520), (-36111596681160, -753203470579560), 19, -67083133637520⟩,
  ⟨(-36111596681160, -753203470579560), (-41589865196880, -879203646441120), 23, 77363253087120⟩,
  ⟨(-41589865196880, -879203646441120), (-143969860354320, -2926803549589920), 20, -47406342503520⟩,
  ⟨(-143969860354320, -2926803549589920), (-81823325744160, -1621726322776560), 21, 96563517850800⟩,
  ⟨(-81823325744160, -1621726322776560), (-36837094694400, -766987932831120), 19, -67083133637520⟩,
  ⟨(-36837094694400, -766987932831120), (-33935102641440, -703144107666000), 22, 43428150445680⟩,
  ⟨(-33935102641440, -703144107666000), (-16790861767680, -308826567569520), 23, 77363253087120⟩,
  ⟨(-16790861767680, -308826567569520), (-34384857867360, -625518497363760), 18, -6591055751280⟩,
  ⟨(-34384857867360, -625518497363760), (-23371209061200, -394231872434400), 21, 96563517850800⟩,
  ⟨(-23371209061200, -394231872434400), (-15979160669472, -268567049775024), 17, 3078681606000⟩,
  ⟨(-15979160669472, -268567049775024), (-19264515510240, -307991307864240), 12, -76817121741360⟩,
  ⟨(-19264515510240, -307991307864240), (-18917829190260, -300710895144660), 21, 96563517850800⟩,
  ⟨(-18917829190260, -300710895144660), (-22038006070080, -341273194582320), 13, -54779115671280⟩,
  ⟨(-22038006070080, -341273194582320), (-31891125766500, -459510630939360), 12, -76817121741360⟩,
  ⟨(-31891125766500, -459510630939360), (-35175498998640, -512060602653600), 16, 50747381324640⟩,
  ⟨(-35175498998640, -512060602653600), (-61964490828240, -860317496438400), 13, -54779115671280⟩,
  ⟨(-61964490828240, -860317496438400), (-42001248449160, -580832103131280), 14, 7185375156960⟩,
  ⟨(-42001248449160, -580832103131280), (-35357542780560, -501107635108080), 12, -76817121741360⟩,
  ⟨(-35357542780560, -501107635108080), (-22070131443360, -301796465050080), 15, 29255506600320⟩,
  ⟨(-22070131443360, -301796465050080), (-21839899601520, -298573219264320), 14, 7185375156960⟩,
  ⟨(-21839899601520, -298573219264320), (-21820267428960, -298376897538720), 10, -80174223249120⟩,
  ⟨(-21820267428960, -298376897538720), (-21491874724320, -293122614264480), 16, 50747381324640⟩,
  ⟨(-21491874724320, -293122614264480), (-21885945969888, -299033682948000), 15, 29255506600320⟩,
  ⟨(-21885945969888, -299033682948000), (-123163326926640, -1311807492515520), 10, -80174223249120⟩,
  ⟨(-123163326926640, -1311807492515520), (-44052810481680, -441591811620960), 11, 42989103677520⟩,
  ⟨(-44052810481680, -441591811620960), (-144253634484960, -1243198403647200), 8, -89169327767520⟩,
  ⟨(-144253634484960, -1243198403647200), (-47163617460960, -369388250431200), 9, 55084306717440⟩,
  ⟨(-47163617460960, -369388250431200), (-145426210609680, -958963809323520), 6, -86406545665440⟩,
  ⟨(-145426210609680, -958963809323520), (-60422472910800, -363937645431360), 7, 59019664944240⟩,
  ⟨(-60422472910800, -363937645431360), (-17469064092480, -149170601339760), 5, -61825280877360⟩,
  ⟨(-17469064092480, -149170601339760), (-25879129868592, -241681324876992), 11, 42989103677520⟩,
  ⟨(-25879129868592, -241681324876992), (-13715392699008, -168698901859488), 6, -86406545665440⟩,
  ⟨(-13715392699008, -168698901859488), (-17489588636520, -229086036859680), 16, 50747381324640⟩,
  ⟨(-17489588636520, -229086036859680), (-16917833481120, -224511995616480), 8, -89169327767520⟩,
  ⟨(-16917833481120, -224511995616480), (-12851339140640, -163514580509280), 15, 29255506600320⟩,
  ⟨(-12851339140640, -163514580509280), (-12198004234416, -159594571071936), 6, -86406545665440⟩,
  ⟨(-12198004234416, -159594571071936), (-12768306099120, -171570910230720), 21, 96563517850800⟩,
  ⟨(-12768306099120, -171570910230720), (-16059117154080, -217642265000160), 14, 7185375156960⟩,
  ⟨(-16059117154080, -217642265000160), (-14287141970640, -203466463532640), 8, -89169327767520⟩,
  ⟨(-14287141970640, -203466463532640), (-16067067372720, -240844896976320), 21, 96563517850800⟩,
  ⟨(-16067067372720, -240844896976320), (-12118267410480, -201356897353920), 10, -80174223249120⟩,
  ⟨(-12118267410480, -201356897353920), (-12380761913520, -207394270923840), 23, 77363253087120⟩,
  ⟨(-12380761913520, -207394270923840), (-14464449319320, -242816956822440), 17, 3078681606000⟩,
  ⟨(-14464449319320, -242816956822440), (-13214236875840, -226564195057200), 13, -54779115671280⟩,
  ⟨(-13214236875840, -226564195057200), (-14016397711680, -245013894281520), 23, 77363253087120⟩,
  ⟨(-14016397711680, -245013894281520), (-12024527218704, -221111448365808), 12, -76817121741360⟩,
  ⟨(-12024527218704, -221111448365808), (-12504801549240, -231677483637600), 22, 43428150445680⟩,
  ⟨(-12504801549240, -231677483637600), (-9637611984000, -180068071463280), 18, -6591055751280⟩,
  ⟨(-9637611984000, -180068071463280), (-10911918457440, -196634055618000), 13, -54779115671280⟩,
  ⟨(-10911918457440, -196634055618000), (-10300197807900, -183176201328120), 22, 43428150445680⟩,
  ⟨(-10300197807900, -183176201328120), (-11893272122160, -199106944470720), 10, -80174223249120⟩,
  ⟨(-11893272122160, -199106944470720), (-10249778819280, -171167558321760), 17, 3078681606000⟩,
  ⟨(-10249778819280, -171167558321760), (-11102172056976, -177986704223328), 8, -89169327767520⟩,
  ⟨(-11102172056976, -177986704223328), (-9633517573680, -144207651107520), 23, 77363253087120⟩,
  ⟨(-9633517573680, -144207651107520), (-11698990102800, -156600486282240), 6, -86406545665440⟩,
  ⟨(-11698990102800, -156600486282240), (-7797541992240, -101980212734400), 14, 7185375156960⟩,
  ⟨(-7797541992240, -101980212734400), (-7732696331360, -100488762534160), 23, 77363253087120⟩,
  ⟨(-7732696331360, -100488762534160), (-9108078747768, -107365674616200), 5, -61825280877360⟩,
  ⟨(-9108078747768, -107365674616200), (-11218001875080, -139014521525880), 15, 29255506600320⟩,
  ⟨(-11218001875080, -139014521525880), (-9899299920510, -111321780479910), 21, 96563517850800⟩,
  ⟨(-9899299920510, -111321780479910), (-10233878382000, -112994672787360), 5, -61825280877360⟩,
  ⟨(-10233878382000, -112994672787360), (-9163227305232, -95864255559072), 16, 50747381324640⟩,
  ⟨(-9163227305232, -95864255559072), (-8128790285616, -74141078147136), 21, 96563517850800⟩,
  ⟨(-8128790285616, -74141078147136), (-10900139153904, -76912427015424), 1, -66012287861520⟩,
  ⟨(-10900139153904, -76912427015424), (-5357441417328, -15942751913088), 11, 42989103677520⟩,
  ⟨(-5357441417328, -15942751913088), (-5163996277440, -11880403975440), 21, 96563517850800⟩,
  ⟨(-5163996277440, -11880403975440), (-9261745116624, -28271399332176), 4, 8775581134320⟩,
  ⟨(-9261745116624, -28271399332176), (-15137074322370, -81149362183890), 9, 55084306717440⟩,
  ⟨(-15137074322370, -81149362183890), (-24929289665280, -90941577526800), 1, -66012287861520⟩,
  ⟨(-24929289665280, -90941577526800), (-16748027936640, -58216530612240), 4, 8775581134320⟩,
  ⟨(-16748027936640, -58216530612240), (-12498108763140, -28467096397740), 7, 59019664944240⟩,
  ⟨(-12498108763140, -28467096397740), (-37519758876600, -103532046738120), 3, 9027229891680⟩,
  ⟨(-37519758876600, -103532046738120), (-86079937703760, -152092225565280), 1, -66012287861520⟩,
  ⟨(-86079937703760, -152092225565280), (-7790403020400, 4486843801440), 2, 20067649842240⟩,
  ⟨(-7790403020400, 4486843801440), (-7775105223600, 4593928379040), 7, 59019664944240⟩]

private theorem rows0 : block edges 0 8 = true := by decide +kernel
private theorem rows8 : block edges 8 8 = true := by decide +kernel
private theorem rows16 : block edges 16 8 = true := by decide +kernel
private theorem rows24 : block edges 24 8 = true := by decide +kernel
private theorem rows32 : block edges 32 8 = true := by decide +kernel
private theorem rows40 : block edges 40 8 = true := by decide +kernel
private theorem rows48 : block edges 48 8 = true := by decide +kernel
private theorem rows56 : block edges 56 8 = true := by decide +kernel
private theorem rows64 : block edges 64 8 = true := by decide +kernel
private theorem rows72 : block edges 72 8 = true := by decide +kernel
private theorem rows80 : block edges 80 8 = true := by decide +kernel
private theorem rows88 : block edges 88 8 = true := by decide +kernel
private theorem rows96 : block edges 96 8 = true := by decide +kernel
private theorem rows104 : block edges 104 8 = true := by decide +kernel
private theorem rows112 : block edges 112 8 = true := by decide +kernel
private theorem rows120 : block edges 120 8 = true := by decide +kernel
private theorem rows128 : block edges 128 8 = true := by decide +kernel
private theorem rows136 : block edges 136 8 = true := by decide +kernel
private theorem rows144 : block edges 144 8 = true := by decide +kernel
private theorem rows152 : block edges 152 8 = true := by decide +kernel
private theorem rows160 : block edges 160 8 = true := by decide +kernel
private theorem rows168 : block edges 168 8 = true := by decide +kernel
private theorem rows176 : block edges 176 8 = true := by decide +kernel
private theorem rows184 : block edges 184 8 = true := by decide +kernel
private theorem rows192 : block edges 192 8 = true := by decide +kernel
private theorem rows200 : block edges 200 8 = true := by decide +kernel
private theorem rows208 : block edges 208 8 = true := by decide +kernel
private theorem rows216 : block edges 216 8 = true := by decide +kernel
private theorem rows224 : block edges 224 8 = true := by decide +kernel
private theorem rows232 : block edges 232 8 = true := by decide +kernel
private theorem rows240 : block edges 240 8 = true := by decide +kernel
private theorem rows248 : block edges 248 8 = true := by decide +kernel
private theorem rows256 : block edges 256 8 = true := by decide +kernel

private theorem range0to16 : block edges 0 16 = true :=
  joinBlocks edges 0 8 8 rows0 rows8
private theorem range16to32 : block edges 16 16 = true :=
  joinBlocks edges 16 8 8 rows16 rows24
private theorem range0to32 : block edges 0 32 = true :=
  joinBlocks edges 0 16 16 range0to16 range16to32
private theorem range32to48 : block edges 32 16 = true :=
  joinBlocks edges 32 8 8 rows32 rows40
private theorem range48to64 : block edges 48 16 = true :=
  joinBlocks edges 48 8 8 rows48 rows56
private theorem range32to64 : block edges 32 32 = true :=
  joinBlocks edges 32 16 16 range32to48 range48to64
private theorem range0to64 : block edges 0 64 = true :=
  joinBlocks edges 0 32 32 range0to32 range32to64
private theorem range64to80 : block edges 64 16 = true :=
  joinBlocks edges 64 8 8 rows64 rows72
private theorem range80to96 : block edges 80 16 = true :=
  joinBlocks edges 80 8 8 rows80 rows88
private theorem range64to96 : block edges 64 32 = true :=
  joinBlocks edges 64 16 16 range64to80 range80to96
private theorem range96to112 : block edges 96 16 = true :=
  joinBlocks edges 96 8 8 rows96 rows104
private theorem range112to128 : block edges 112 16 = true :=
  joinBlocks edges 112 8 8 rows112 rows120
private theorem range96to128 : block edges 96 32 = true :=
  joinBlocks edges 96 16 16 range96to112 range112to128
private theorem range64to128 : block edges 64 64 = true :=
  joinBlocks edges 64 32 32 range64to96 range96to128
private theorem range0to128 : block edges 0 128 = true :=
  joinBlocks edges 0 64 64 range0to64 range64to128
private theorem range128to144 : block edges 128 16 = true :=
  joinBlocks edges 128 8 8 rows128 rows136
private theorem range144to160 : block edges 144 16 = true :=
  joinBlocks edges 144 8 8 rows144 rows152
private theorem range128to160 : block edges 128 32 = true :=
  joinBlocks edges 128 16 16 range128to144 range144to160
private theorem range160to176 : block edges 160 16 = true :=
  joinBlocks edges 160 8 8 rows160 rows168
private theorem range176to192 : block edges 176 16 = true :=
  joinBlocks edges 176 8 8 rows176 rows184
private theorem range160to192 : block edges 160 32 = true :=
  joinBlocks edges 160 16 16 range160to176 range176to192
private theorem range128to192 : block edges 128 64 = true :=
  joinBlocks edges 128 32 32 range128to160 range160to192
private theorem range192to208 : block edges 192 16 = true :=
  joinBlocks edges 192 8 8 rows192 rows200
private theorem range208to224 : block edges 208 16 = true :=
  joinBlocks edges 208 8 8 rows208 rows216
private theorem range192to224 : block edges 192 32 = true :=
  joinBlocks edges 192 16 16 range192to208 range208to224
private theorem range224to240 : block edges 224 16 = true :=
  joinBlocks edges 224 8 8 rows224 rows232
private theorem range248to264 : block edges 248 16 = true :=
  joinBlocks edges 248 8 8 rows248 rows256
private theorem range240to264 : block edges 240 24 = true :=
  joinBlocks edges 240 8 16 rows240 range248to264
private theorem range224to264 : block edges 224 40 = true :=
  joinBlocks edges 224 16 24 range224to240 range240to264
private theorem range192to264 : block edges 192 72 = true :=
  joinBlocks edges 192 32 40 range192to224 range224to264
private theorem range128to264 : block edges 128 136 = true :=
  joinBlocks edges 128 64 72 range128to192 range192to264
private theorem range0to264 : block edges 0 264 = true :=
  joinBlocks edges 0 128 136 range0to128 range128to264

private theorem drawing : RealDrawing 24 264 lines edges := by
  have size_eq : edges.size = 264 := by decide
  apply realize (by decide) (by decide) size_eq (by decide) (by decide +kernel)
  rw [size_eq]
  simpa only [block, Nat.zero_add] using range0to264

theorem maximum : IsGreatest (possible 24) 264 :=
  greatest_of_witness (attainable drawing) (by decide)

end N24

namespace N26

private def lines : List (ℤ × ℤ) :=
  [(0, -143707503139200), (1, 8539995063600), (2, 238852150336800), (3, 184158702327600), (4, 325162319882400), (5, 301095061066800), (6, -336754225407600), (7, -5595169179600), (8, -328321314921600), (9, 463087255831200), (10, -388717016688000), (11, -156985990761600), (12, -478989315604800), (13, -302835185452800), (14, 62457079885200), (15, 17240616993600), (16, 303531235207200), (17, -159957587790000), (18, 367353643456800), (19, -262946180296800), (20, 391340588839200), (21, 119988269200800), (22, 533013485004000), (23, -116267080129200), (24, 501236136601200), (25, 348399673221600)]

private def edges : Array Edge := #[
  ⟨(-152247498202800, -143707503139200), (-117217455755400, -143707503139200), 0, -143707503139200⟩,
  ⟨(-117217455755400, -143707503139200), (-141003617554800, -238852150336800), 4, 325162319882400⟩,
  ⟨(-141003617554800, -238852150336800), (-109288735155600, -143707503139200), 3, 184158702327600⟩,
  ⟨(-109288735155600, -143707503139200), (-88960512841200, -143707503139200), 0, -143707503139200⟩,
  ⟨(-88960512841200, -143707503139200), (-73138766500800, -64598771437200), 5, 301095061066800⟩,
  ⟨(-73138766500800, -64598771437200), (-56818407595950, -48278412532350), 1, 8539995063600⟩,
  ⟨(-56818407595950, -48278412532350), (-46488092250600, 44694425575800), 9, 463087255831200⟩,
  ⟨(-46488092250600, 44694425575800), (-18360778035600, 129076368220800), 3, 184158702327600⟩,
  ⟨(-18360778035600, 129076368220800), (-14708066733360, 209436016870080), 22, 533013485004000⟩,
  ⟨(-14708066733360, 209436016870080), (-11926544830200, 214999060676400), 2, 238852150336800⟩,
  ⟨(-11926544830200, 214999060676400), (-15098925441600, 138861926002800), 24, 501236136601200⟩,
  ⟨(-15098925441600, 138861926002800), (-12212996075280, 147519714101760), 3, 184158702327600⟩,
  ⟨(-12212996075280, 147519714101760), (-11993472691200, 151471135015200), 18, 367353643456800⟩,
  ⟨(-11993472691200, 151471135015200), (-8471579916800, 221908990503200), 20, 391340588839200⟩,
  ⟨(-8471579916800, 221908990503200), (-8031343320000, 222789463696800), 2, 238852150336800⟩,
  ⟨(-8031343320000, 222789463696800), (-5096814030000, 275610990916800), 18, 367353643456800⟩,
  ⟨(-5096814030000, 275610990916800), (-2365230607740, 289268908028100), 5, 301095061066800⟩,
  ⟨(-2365230607740, 289268908028100), (-4762935777600, 229326278781600), 25, 348399673221600⟩,
  ⟨(-4762935777600, 229326278781600), (-4619934633600, 229612281069600), 2, 238852150336800⟩,
  ⟨(-4619934633600, 229612281069600), (-221470376400, 299987709184800), 16, 303531235207200⟩,
  ⟨(-221470376400, 299987709184800), (11319174491625, 357690933524925), 5, 301095061066800⟩,
  ⟨(11319174491625, 357690933524925), (6255993744000, 251364137824800), 21, 119988269200800⟩,
  ⟨(6255993744000, 251364137824800), (14699589204300, 268251328745400), 2, 238852150336800⟩,
  ⟨(14699589204300, 268251328745400), (19858240001600, 340472439907600), 14, 62457079885200⟩,
  ⟨(19858240001600, 340472439907600), (16910439546000, 272673029428800), 23, -116267080129200⟩,
  ⟨(16910439546000, 272673029428800), (17047041026400, 272946232389600), 2, 238852150336800⟩,
  ⟨(17047041026400, 272946232389600), (16688462140350, 267567549098850), 15, 17240616993600⟩,
  ⟨(16688462140350, 267567549098850), (15021289122840, 229222569696120), 23, -116267080129200⟩,
  ⟨(15021289122840, 229222569696120), (11063783858400, 217350053902800), 3, 184158702327600⟩,
  ⟨(11063783858400, 217350053902800), (-4147468063200, 4392527000400), 14, 62457079885200⟩,
  ⟨(-4147468063200, 4392527000400), (-5572413706860, 2967581356740), 1, 8539995063600⟩,
  ⟨(-5572413706860, 2967581356740), (3565024062600, 194853774515400), 21, 119988269200800⟩,
  ⟨(3565024062600, 194853774515400), (-7465498677000, 161762206296600), 3, 184158702327600⟩,
  ⟨(-7465498677000, 161762206296600), (-4985382001600, 223765123181600), 25, 348399673221600⟩,
  ⟨(-4985382001600, 223765123181600), (-9182502529200, 156611194740000), 16, 303531235207200⟩,
  ⟨(-9182502529200, 156611194740000), (-12187169794800, 147597192943200), 3, 184158702327600⟩,
  ⟨(-12187169794800, 147597192943200), (-20147399672400, -11607404608800), 20, 391340588839200⟩,
  ⟨(-20147399672400, -11607404608800), (-21106685199600, -12566690136000), 1, 8539995063600⟩,
  ⟨(-21106685199600, -12566690136000), (-22313748857400, -34293835976400), 18, 367353643456800⟩,
  ⟨(-22313748857400, -34293835976400), (-21421571371200, -12881576307600), 24, 501236136601200⟩,
  ⟨(-21421571371200, -12881576307600), (-24974928092400, -16434933028800), 1, 8539995063600⟩,
  ⟨(-24974928092400, -16434933028800), (-30760044915600, -143707503139200), 22, 533013485004000⟩,
  ⟨(-30760044915600, -143707503139200), (-67421639885600, -143707503139200), 0, -143707503139200⟩,
  ⟨(-67421639885600, -143707503139200), (-234341212505400, -1645983656717400), 9, 463087255831200⟩,
  ⟨(-234341212505400, -1645983656717400), (-331159056228000, -2323708562775600), 7, -5595169179600⟩,
  ⟨(-331159056228000, -2323708562775600), (-266613827079600, -1936437187885200), 6, -336754225407600⟩,
  ⟨(-266613827079600, -1936437187885200), (-791408570752800, -6659589880944000), 9, 463087255831200⟩,
  ⟨(-791408570752800, -6659589880944000), (-78981568766100, -960173865050400), 8, -328321314921600⟩,
  ⟨(-78981568766100, -960173865050400), (-92103445193760, -1170123887892960), 16, 303531235207200⟩,
  ⟨(-92103445193760, -1170123887892960), (-231731025926400, -2706027275952000), 11, -156985990761600⟩,
  ⟨(-231731025926400, -2706027275952000), (-112793524143300, -1516652258121000), 10, -388717016688000⟩,
  ⟨(-112793524143300, -1516652258121000), (-120537077661000, -1625062007368800), 14, 62457079885200⟩,
  ⟨(-120537077661000, -1625062007368800), (-195630137703000, -2826550968040800), 16, 303531235207200⟩,
  ⟨(-195630137703000, -2826550968040800), (-270723197745000, -3727667688544800), 12, -478989315604800⟩,
  ⟨(-270723197745000, -3727667688544800), (-365292265338000, -5051634634846800), 14, 62457079885200⟩,
  ⟨(-365292265338000, -5051634634846800), (-202122140220000, -2930423008312800), 13, -302835185452800⟩,
  ⟨(-202122140220000, -2930423008312800), (-286290618213600, -4277118656210400), 16, 303531235207200⟩,
  ⟨(-286290618213600, -4277118656210400), (-165409977532800, -2463909045998400), 15, 17240616993600⟩,
  ⟨(-165409977532800, -2463909045998400), (-176154130152000, -2592838877428800), 12, -478989315604800⟩,
  ⟨(-176154130152000, -2592838877428800), (-160037901223200, -2383327901354400), 13, -302835185452800⟩,
  ⟨(-160037901223200, -2383327901354400), (-116704342154400, -1733324515322400), 15, 17240616993600⟩,
  ⟨(-116704342154400, -1733324515322400), (-134037765781920, -2045326140617760), 18, 367353643456800⟩,
  ⟨(-134037765781920, -2045326140617760), (-99167967756000, -1592018766280800), 13, -302835185452800⟩,
  ⟨(-99167967756000, -1592018766280800), (-108791238055500, -1784484172270800), 20, 391340588839200⟩,
  ⟨(-108791238055500, -1784484172270800), (-141057159843600, -2171675233728000), 12, -478989315604800⟩,
  ⟨(-141057159843600, -2171675233728000), (-527311231246800, -9124248518985600), 18, 367353643456800⟩,
  ⟨(-527311231246800, -9124248518985600), (-183766058876400, -3283980588688800), 17, -159957587790000⟩,
  ⟨(-183766058876400, -3283980588688800), (-654286769136000, -12694394793880800), 20, 391340588839200⟩,
  ⟨(-654286769136000, -12694394793880800), (-265319888433600, -5304024060535200), 19, -262946180296800⟩,
  ⟨(-265319888433600, -5304024060535200), (-413025215803200, -8553541262666400), 22, 533013485004000⟩,
  ⟨(-413025215803200, -8553541262666400), (-191467224748800, -3900823450524000), 21, 119988269200800⟩,
  ⟨(-191467224748800, -3900823450524000), (-152836463379600, -3166838984509200), 19, -262946180296800⟩,
  ⟨(-152836463379600, -3166838984509200), (-617503216730400, -14318841064928400), 24, 501236136601200⟩,
  ⟨(-617503216730400, -14318841064928400), (-232333376675400, -5459934743663400), 23, -116267080129200⟩,
  ⟨(-232333376675400, -5459934743663400), (-101890975586400, -2198874716438400), 25, 348399673221600⟩,
  ⟨(-101890975586400, -2198874716438400), (-30863305044000, -849348976132800), 19, -262946180296800⟩,
  ⟨(-30863305044000, -849348976132800), (23705848366200, -194519135210400), 12, -478989315604800⟩,
  ⟨(23705848366200, -194519135210400), (12990697820100, -258810038487000), 6, -336754225407600⟩,
  ⟨(12990697820100, -258810038487000), (-13974537376800, -528462390456000), 10, -388717016688000⟩,
  ⟨(-13974537376800, -528462390456000), (-6648167526000, -389261363290800), 19, -262946180296800⟩,
  ⟨(-6648167526000, -389261363290800), (-5097225893760, -369099122071680), 13, -302835185452800⟩,
  ⟨(-5097225893760, -369099122071680), (-5943194056800, -375866867376000), 8, -328321314921600⟩,
  ⟨(-5943194056800, -375866867376000), (-5677541931600, -370819476997200), 19, -262946180296800⟩,
  ⟨(-5677541931600, -370819476997200), (-12969832075200, -414573217858800), 6, -336754225407600⟩,
  ⟨(-12969832075200, -414573217858800), (-7281751276800, -283747359495600), 23, -116267080129200⟩,
  ⟨(-7281751276800, -283747359495600), (495266171400, -151538062876200), 17, -159957587790000⟩,
  ⟨(495266171400, -151538062876200), (-3393242552700, -194311658841300), 11, -156985990761600⟩,
  ⟨(-3393242552700, -194311658841300), (-1193061870000, -143707503139200), 23, -116267080129200⟩,
  ⟨(-1193061870000, -143707503139200), (-10729874675520, -143707503139200), 0, -143707503139200⟩,
  ⟨(-10729874675520, -143707503139200), (-17124608701200, -239628513524400), 15, 17240616993600⟩,
  ⟨(-17124608701200, -239628513524400), (-12556941540000, -143707503139200), 21, 119988269200800⟩,
  ⟨(-12556941540000, -143707503139200), (-14726041644600, -143707503139200), 0, -143707503139200⟩,
  ⟨(-14726041644600, -143707503139200), (-25994781212400, -301469857088400), 14, 62457079885200⟩,
  ⟨(-25994781212400, -301469857088400), (-19684287054432, -143707503139200), 25, 348399673221600⟩,
  ⟨(-19684287054432, -143707503139200), (-19730333422800, -143707503139200), 0, -143707503139200⟩,
  ⟨(-19730333422800, -143707503139200), (-29813606222400, -214290412736400), 7, -5595169179600⟩,
  ⟨(-29813606222400, -214290412736400), (-27473886940500, -158137149970800), 24, 501236136601200⟩,
  ⟨(-27473886940500, -158137149970800), (-30533519847600, -219329808112800), 20, 391340588839200⟩,
  ⟨(-30533519847600, -219329808112800), (-33904437512400, -242926231766400), 7, -5595169179600⟩,
  ⟨(-33904437512400, -242926231766400), (-41414960386800, -378115643505600), 18, 367353643456800⟩,
  ⟨(-41414960386800, -378115643505600), (-58819550639850, -761016629072700), 22, 533013485004000⟩,
  ⟨(-58819550639850, -761016629072700), (-65129732467800, -849359174664000), 14, 62457079885200⟩,
  ⟨(-65129732467800, -849359174664000), (-61523914280400, -820512629164800), 8, -328321314921600⟩,
  ⟨(-61523914280400, -820512629164800), (-62727225069600, -846985466527200), 22, 533013485004000⟩,
  ⟨(-62727225069600, -846985466527200), (-60925175511200, -827162921384800), 11, -156985990761600⟩,
  ⟨(-60925175511200, -827162921384800), (-70836448082400, -1025388372808800), 20, 391340588839200⟩,
  ⟨(-70836448082400, -1025388372808800), (-73681838287200, -1087986957314400), 22, 533013485004000⟩,
  ⟨(-73681838287200, -1087986957314400), (-53777279956400, -789418582352400), 15, 17240616993600⟩,
  ⟨(-53777279956400, -789418582352400), (-63568082377800, -1024397840466000), 24, 501236136601200⟩,
  ⟨(-63568082377800, -1024397840466000), (-49141112660640, -880128143294400), 10, -388717016688000⟩,
  ⟨(-49141112660640, -880128143294400), (-57102851005200, -1079171601908400), 25, 348399673221600⟩,
  ⟨(-57102851005200, -1079171601908400), (-52852931831700, -989923299264900), 21, 119988269200800⟩,
  ⟨(-52852931831700, -989923299264900), (-35719399415700, -767187377856900), 13, -302835185452800⟩,
  ⟨(-35719399415700, -767187377856900), (-32679918414000, -715516200828000), 17, -159957587790000⟩,
  ⟨(-32679918414000, -715516200828000), (-46245935080800, -851176367496000), 10, -388717016688000⟩,
  ⟨(-46245935080800, -851176367496000), (-34485352624800, -604204135920000), 21, 119988269200800⟩,
  ⟨(-34485352624800, -604204135920000), (-39807116949600, -646778250518400), 8, -328321314921600⟩,
  ⟨(-39807116949600, -646778250518400), (-36098975998800, -554074726748400), 25, 348399673221600⟩,
  ⟨(-36098975998800, -554074726748400), (-43556651938800, -636109162088400), 11, -156985990761600⟩,
  ⟨(-43556651938800, -636109162088400), (-49365990273600, -723249237110400), 15, 17240616993600⟩,
  ⟨(-49365990273600, -723249237110400), (-51847340720175, -743100040683000), 8, -328321314921600⟩,
  ⟨(-51847340720175, -743100040683000), (-50632471335600, -713943175453200), 24, 501236136601200⟩,
  ⟨(-50632471335600, -713943175453200), (-57111774720000, -785215512681600), 11, -156985990761600⟩,
  ⟨(-57111774720000, -785215512681600), (-59971825313400, -808095917428800), 8, -328321314921600⟩,
  ⟨(-59971825313400, -808095917428800), (-52006772446200, -648794860084800), 20, 391340588839200⟩,
  ⟨(-52006772446200, -648794860084800), (-49901413161600, -636162704377200), 6, -336754225407600⟩,
  ⟨(-49901413161600, -636162704377200), (-43877905671600, -551833599517200), 14, 62457079885200⟩,
  ⟨(-43877905671600, -551833599517200), (-46555020111600, -616084346077200), 24, 501236136601200⟩,
  ⟨(-46555020111600, -616084346077200), (-39332760266800, -572750787008400), 6, -336754225407600⟩,
  ⟨(-39332760266800, -572750787008400), (-33115905622800, -479497967348400), 15, 17240616993600⟩,
  ⟨(-33115905622800, -479497967348400), (-36060731506800, -553118614448400), 25, 348399673221600⟩,
  ⟨(-36060731506800, -553118614448400), (-35953646929200, -552476106982800), 6, -336754225407600⟩,
  ⟨(-35953646929200, -552476106982800), (-27697425996240, -461657676720240), 11, -156985990761600⟩,
  ⟨(-27697425996240, -461657676720240), (-30449499640560, -519451223250960), 21, 119988269200800⟩,
  ⟨(-30449499640560, -519451223250960), (-16072421601600, -433188755017200), 6, -336754225407600⟩,
  ⟨(-16072421601600, -433188755017200), (-18707080792400, -477977961260800), 17, -159957587790000⟩,
  ⟨(-18707080792400, -477977961260800), (-14136948986160, -441416906810880), 8, -328321314921600⟩,
  ⟨(-14136948986160, -441416906810880), (-18656810532360, -545373722373480), 23, -116267080129200⟩,
  ⟨(-18656810532360, -545373722373480), (-28627277078400, -674989787472000), 13, -302835185452800⟩,
  ⟨(-28627277078400, -674989787472000), (-20957687427600, -598293890964000), 10, -388717016688000⟩,
  ⟨(-20957687427600, -598293890964000), (-32974748679600, -874686299760000), 23, -116267080129200⟩,
  ⟨(-32974748679600, -874686299760000), (-63645306832800, -1242732997598400), 12, -478989315604800⟩,
  ⟨(-63645306832800, -1242732997598400), (-63544657626450, -1240216767439650), 25, 348399673221600⟩,
  ⟨(-63544657626450, -1240216767439650), (-63806345562960, -1244665462360320), 17, -159957587790000⟩,
  ⟨(-63806345562960, -1244665462360320), (-66553064978400, -1277626095345600), 12, -478989315604800⟩,
  ⟨(-66553064978400, -1277626095345600), (-127082622466800, -2548746802602000), 21, 119988269200800⟩,
  ⟨(-127082622466800, -2548746802602000), (-94456246341600, -1765713775597200), 24, 501236136601200⟩,
  ⟨(-94456246341600, -1765713775597200), (-138594214558800, -2516059235289600), 17, -159957587790000⟩,
  ⟨(-138594214558800, -2516059235289600), (-101200280060880, -1693392676335360), 22, 533013485004000⟩,
  ⟨(-101200280060880, -1693392676335360), (-81685454350500, -1459214767810800), 12, -478989315604800⟩,
  ⟨(-81685454350500, -1459214767810800), (-73097392914000, -1253101293334800), 24, 501236136601200⟩,
  ⟨(-73097392914000, -1253101293334800), (-92872074495200, -1510172153890400), 13, -302835185452800⟩,
  ⟨(-92872074495200, -1510172153890400), (-76810875141000, -1156825768098000), 22, 533013485004000⟩,
  ⟨(-76810875141000, -1156825768098000), (-78005760552720, -1168774622215200), 10, -388717016688000⟩,
  ⟨(-78005760552720, -1168774622215200), (-74819994369120, -1105059298543200), 20, 391340588839200⟩,
  ⟨(-74819994369120, -1105059298543200), (-81191526736320, -1200632284051200), 15, 17240616993600⟩,
  ⟨(-81191526736320, -1200632284051200), (-94508832518100, -1333805341869000), 10, -388717016688000⟩,
  ⟨(-94508832518100, -1333805341869000), (-76224140892900, -1004680892615400), 18, 367353643456800⟩,
  ⟨(-76224140892900, -1004680892615400), (-73147690215600, -961610583133200), 14, 62457079885200⟩,
  ⟨(-73147690215600, -961610583133200), (-74905662031200, -980948273104800), 11, -156985990761600⟩,
  ⟨(-74905662031200, -980948273104800), (-58675655738700, -688808159839800), 18, 367353643456800⟩,
  ⟨(-58675655738700, -688808159839800), (-64028546061480, -720925501776480), 6, -336754225407600⟩,
  ⟨(-64028546061480, -720925501776480), (-38247041632800, -308421430917600), 16, 303531235207200⟩,
  ⟨(-38247041632800, -308421430917600), (-35907243612240, -256945874465280), 22, 533013485004000⟩,
  ⟨(-35907243612240, -256945874465280), (-34347378265200, -246026817036000), 7, -5595169179600⟩,
  ⟨(-34347378265200, -246026817036000), (-31911204124800, -207048030789600), 16, 303531235207200⟩,
  ⟨(-31911204124800, -207048030789600), (-28392285922000, -143707503139200), 18, 367353643456800⟩,
  ⟨(-28392285922000, -143707503139200), (-27952421146650, -143707503139200), 0, -143707503139200⟩,
  ⟨(-27952421146650, -143707503139200), (-24713112674250, -91878567580800), 16, 303531235207200⟩,
  ⟨(-24713112674250, -91878567580800), (-26872651655850, -143707503139200), 24, 501236136601200⟩,
  ⟨(-26872651655850, -143707503139200), (-26752404598920, -143707503139200), 0, -143707503139200⟩,
  ⟨(-26752404598920, -143707503139200), (-21952338408000, -47706179320800), 20, 391340588839200⟩,
  ⟨(-21952338408000, -47706179320800), (-19666082676240, -11126087612640), 16, 303531235207200⟩,
  ⟨(-19666082676240, -11126087612640), (-14160819923250, -5620824859650), 1, 8539995063600⟩,
  ⟨(-14160819923250, -5620824859650), (-19666380133400, -143259830113400), 25, 348399673221600⟩,
  ⟨(-19666380133400, -143259830113400), (-9721749866400, -73647418244400), 7, -5595169179600⟩,
  ⟨(-9721749866400, -73647418244400), (-8218741330800, -52605298746000), 14, 62457079885200⟩,
  ⟨(-8218741330800, -52605298746000), (-8970245598600, -68386888369800), 21, 119988269200800⟩,
  ⟨(-8970245598600, -68386888369800), (-2854473271650, -25576482081150), 7, -5595169179600⟩,
  ⟨(-2854473271650, -25576482081150), (-621472995000, 7918522068600), 15, 17240616993600⟩,
  ⟨(-621472995000, 7918522068600), (2355860707200, 10895855770800), 1, 8539995063600⟩,
  ⟨(2355860707200, 10895855770800), (6916994434350, 42823791860850), 7, -5595169179600⟩,
  ⟨(6916994434350, 42823791860850), (5673048872400, 14213043936000), 23, -116267080129200⟩,
  ⟨(5673048872400, 14213043936000), (10531098928350, 19071093991950), 1, 8539995063600⟩,
  ⟨(10531098928350, 19071093991950), (955887332400, -143707503139200), 17, -159957587790000⟩,
  ⟨(955887332400, -143707503139200), (1207135238400, -143707503139200), 0, -143707503139200⟩,
  ⟨(1207135238400, -143707503139200), (13245023691900, -11290730150700), 11, -156985990761600⟩,
  ⟨(13245023691900, -11290730150700), (6275719850400, -143707503139200), 19, -262946180296800⟩,
  ⟨(6275719850400, -143707503139200), (12240590947200, -143707503139200), 0, -143707503139200⟩,
  ⟨(12240590947200, -143707503139200), (-4845577136400, -365827688226000), 13, -302835185452800⟩,
  ⟨(-4845577136400, -365827688226000), (-4216455243000, -362052956865600), 6, -336754225407600⟩,
  ⟨(-4216455243000, -362052956865600), (23076726472800, -143707503139200), 8, -328321314921600⟩,
  ⟨(23076726472800, -143707503139200), (24500951354880, -143707503139200), 0, -143707503139200⟩,
  ⟨(24500951354880, -143707503139200), (30197850883200, -86738507856000), 10, -388717016688000⟩,
  ⟨(30197850883200, -86738507856000), (37667000170800, -26985313555200), 8, -328321314921600⟩,
  ⟨(37667000170800, -26985313555200), (27940151038800, -143707503139200), 12, -478989315604800⟩,
  ⟨(27940151038800, -143707503139200), (32174453711400, -143707503139200), 0, -143707503139200⟩,
  ⟨(32174453711400, -143707503139200), (69058844094240, 77598839157840), 6, -336754225407600⟩,
  ⟨(69058844094240, 77598839157840), (48123044283600, 56663039347200), 1, 8539995063600⟩,
  ⟨(48123044283600, 56663039347200), (94528910876400, 427909972089600), 8, -328321314921600⟩,
  ⟨(94528910876400, 427909972089600), (143901593936100, 526655338209000), 2, 238852150336800⟩,
  ⟨(143901593936100, 526655338209000), (173637642578400, 705071630062800), 6, -336754225407600⟩,
  ⟨(173637642578400, 705071630062800), (102496003449840, 491646712677120), 3, 184158702327600⟩,
  ⟨(102496003449840, 491646712677120), (163370908701000, 978645954686400), 8, -328321314921600⟩,
  ⟨(163370908701000, 978645954686400), (330958272645000, 1648995410462400), 4, 325162319882400⟩,
  ⟨(330958272645000, 1648995410462400), (637849286474400, 3490341493438800), 6, -336754225407600⟩,
  ⟨(637849286474400, 3490341493438800), (209805458662800, 1350122354380800), 5, 301095061066800⟩,
  ⟨(209805458662800, 1350122354380800), (322726145742000, 2253487851014400), 8, -328321314921600⟩,
  ⟨(322726145742000, 2253487851014400), (127707282502800, 888355808340000), 7, -5595169179600⟩,
  ⟨(127707282502800, 888355808340000), (118979889428400, 801081877596000), 10, -388717016688000⟩,
  ⟨(118979889428400, 801081877596000), (110252496354000, 766172305298400), 4, 325162319882400⟩,
  ⟨(110252496354000, 766172305298400), (94678829285040, 657156635815680), 7, -5595169179600⟩,
  ⟨(94678829285040, 657156635815680), (73683113103600, 405208041638400), 12, -478989315604800⟩,
  ⟨(73683113103600, 405208041638400), (81839388430800, 429676867620000), 3, 184158702327600⟩,
  ⟨(81839388430800, 429676867620000), (78446145878100, 395744442093000), 10, -388717016688000⟩,
  ⟨(78446145878100, 395744442093000), (71784146594160, 382420443525120), 2, 238852150336800⟩,
  ⟨(71784146594160, 382420443525120), (45136149458400, 62644477896000), 12, -478989315604800⟩,
  ⟨(45136149458400, 62644477896000), (44139667972400, 52679663036000), 10, -388717016688000⟩,
  ⟨(44139667972400, 52679663036000), (25947931709700, 34487926773300), 1, 8539995063600⟩,
  ⟨(25947931709700, 34487926773300), (48699388778040, 330256868661720), 13, -302835185452800⟩,
  ⟨(48699388778040, 330256868661720), (54693448009200, 348239046355200), 3, 184158702327600⟩,
  ⟨(54693448009200, 348239046355200), (49244303253600, 337340756844000), 2, 238852150336800⟩,
  ⟨(49244303253600, 337340756844000), (49540002712200, 341184849805800), 13, -302835185452800⟩,
  ⟨(49540002712200, 341184849805800), (48889463903280, 336631078143360), 7, -5595169179600⟩,
  ⟨(48889463903280, 336631078143360), (43982015677600, 326816181692000), 2, 238852150336800⟩,
  ⟨(43982015677600, 326816181692000), (42643086636150, 312087962236050), 11, -156985990761600⟩,
  ⟨(42643086636150, 312087962236050), (47438467876800, 326474105958000), 3, 184158702327600⟩,
  ⟨(47438467876800, 326474105958000), (37847705395500, 259338768588900), 7, -5595169179600⟩,
  ⟨(37847705395500, 259338768588900), (16552598582520, 25092593646120), 11, -156985990761600⟩,
  ⟨(16552598582520, 25092593646120), (15082565297800, 23622560361400), 1, 8539995063600⟩,
  ⟨(15082565297800, 23622560361400), (21445917593100, 144526253972100), 19, -262946180296800⟩,
  ⟨(21445917593100, 144526253972100), (15436241861040, 102458523847680), 7, -5595169179600⟩,
  ⟨(15436241861040, 102458523847680), (24579735008400, 257897907352800), 17, -159957587790000⟩,
  ⟨(24579735008400, 257897907352800), (27944055164025, 267990867819675), 3, 184158702327600⟩,
  ⟨(27944055164025, 267990867819675), (29517548860800, 297887248058400), 19, -262946180296800⟩,
  ⟨(29517548860800, 297887248058400), (26587315875120, 292026782087040), 2, 238852150336800⟩,
  ⟨(26587315875120, 292026782087040), (37316915974800, 474429983781600), 17, -159957587790000⟩,
  ⟨(37316915974800, 474429983781600), (27992882080800, 437133848205600), 4, 325162319882400⟩,
  ⟨(27992882080800, 437133848205600), (28385444407320, 443022283103400), 15, 17240616993600⟩,
  ⟨(28385444407320, 443022283103400), (26515331242400, 433671717278800), 5, 301095061066800⟩,
  ⟨(26515331242400, 433671717278800), (26270523999720, 430244415881280), 14, 62457079885200⟩,
  ⟨(26270523999720, 430244415881280), (24067258815600, 421431355144800), 4, 325162319882400⟩,
  ⟨(24067258815600, 421431355144800), (23186785622000, 417028989176800), 5, 301095061066800⟩,
  ⟨(23186785622000, 417028989176800), (23233126316400, 418094825148000), 23, -116267080129200⟩,
  ⟨(23233126316400, 418094825148000), (12069061804800, 373438567101600), 4, 325162319882400⟩,
  ⟨(12069061804800, 373438567101600), (28591582219200, 720411495804000), 21, 119988269200800⟩,
  ⟨(28591582219200, 720411495804000), (22793717232000, 668230710919200), 9, 463087255831200⟩,
  ⟨(22793717232000, 668230710919200), (1802590389600, 332372681440800), 16, 303531235207200⟩,
  ⟨(1802590389600, 332372681440800), (-1106540635200, 320736157341600), 4, 325162319882400⟩,
  ⟨(-1106540635200, 320736157341600), (2707710033600, 416092424061600), 25, 348399673221600⟩,
  ⟨(2707710033600, 416092424061600), (-3013665969600, 313107656004000), 18, 367353643456800⟩,
  ⟨(-3013665969600, 313107656004000), (-4136141809800, 308617752643200), 4, 325162319882400⟩,
  ⟨(-4136141809800, 308617752643200), (-6016368518160, 271013218476000), 20, 391340588839200⟩,
  ⟨(-6016368518160, 271013218476000), (-10533740817600, 248426356978800), 5, 301095061066800⟩,
  ⟨(-10533740817600, 248426356978800), (-2543258718000, 440197927369200), 24, 501236136601200⟩,
  ⟨(-2543258718000, 440197927369200), (6522424272000, 521789074279200), 9, 463087255831200⟩,
  ⟨(6522424272000, 521789074279200), (8588183123520, 563104251309600), 20, 391340588839200⟩,
  ⟨(8588183123520, 563104251309600), (7167973913100, 527599021049100), 25, 348399673221600⟩,
  ⟨(7167973913100, 527599021049100), (10637068041600, 558820868205600), 9, 463087255831200⟩,
  ⟨(10637068041600, 558820868205600), (82455124752000, 1851545888992800), 18, 367353643456800⟩,
  ⟨(82455124752000, 1851545888992800), (36708593201280, 890868726427680), 21, 119988269200800⟩,
  ⟨(36708593201280, 890868726427680), (59971187905200, 1263070241690400), 16, 303531235207200⟩,
  ⟨(59971187905200, 1263070241690400), (41382452568600, 835529328948600), 23, -116267080129200⟩,
  ⟨(41382452568600, 835529328948600), (72603343612800, 1116517348346400), 9, 463087255831200⟩,
  ⟨(72603343612800, 1116517348346400), (70046699322600, 1067941106832600), 19, -262946180296800⟩,
  ⟨(70046699322600, 1067941106832600), (45216462891600, 695487560367600), 15, 17240616993600⟩,
  ⟨(45216462891600, 695487560367600), (65080652036400, 973586208394800), 14, 62457079885200⟩,
  ⟨(65080652036400, 973586208394800), (51494296253400, 715445448517800), 19, -262946180296800⟩,
  ⟨(51494296253400, 715445448517800), (38421054071400, 493200331423800), 17, -159957587790000⟩,
  ⟨(38421054071400, 493200331423800), (40288660097400, 502538361553800), 5, 301095061066800⟩,
  ⟨(40288660097400, 502538361553800), (39207233345280, 481991253263520), 19, -262946180296800⟩,
  ⟨(39207233345280, 481991253263520), (68878330092000, 600675640250400), 4, 325162319882400⟩,
  ⟨(68878330092000, 600675640250400), (72924597345600, 645184580040000), 11, -156985990761600⟩,
  ⟨(72924597345600, 645184580040000), (69777500592800, 604272322253600), 13, -302835185452800⟩,
  ⟨(69777500592800, 604272322253600), (100518954435900, 727238137626000), 4, 325162319882400⟩,
  ⟨(100518954435900, 727238137626000), (111440625238800, 858298187260800), 12, -478989315604800⟩,
  ⟨(111440625238800, 858298187260800), (137962415550960, 990907138821600), 5, 301095061066800⟩,
  ⟨(137962415550960, 990907138821600), (851804272519200, 8129325708504000), 10, -388717016688000⟩,
  ⟨(851804272519200, 8129325708504000), (314025523812000, 3289316970139200), 9, 463087255831200⟩,
  ⟨(314025523812000, 3289316970139200), (322003324843200, 3385050582513600), 12, -478989315604800⟩,
  ⟨(322003324843200, 3385050582513600), (76346841971400, 682829270923800), 11, -156985990761600⟩,
  ⟨(76346841971400, 682829270923800), (75491280814950, 678551465141550), 5, 301095061066800⟩,
  ⟨(75491280814950, 678551465141550), (191480610321000, 2186412748720200), 13, -302835185452800⟩,
  ⟨(191480610321000, 2186412748720200), (80126035189200, 1184221572534000), 9, 463087255831200⟩,
  ⟨(80126035189200, 1184221572534000), (74138222558400, 1100392195702800), 14, 62457079885200⟩,
  ⟨(74138222558400, 1100392195702800), (77880605452650, 1164012704905050), 17, -159957587790000⟩,
  ⟨(77880605452650, 1164012704905050), (74307773139600, 1131857214087600), 9, 463087255831200⟩,
  ⟨(74307773139600, 1131857214087600), (88599102391800, 1346227152870600), 15, 17240616993600⟩,
  ⟨(88599102391800, 1346227152870600), (463488822997200, 7719352403162400), 17, -159957587790000⟩,
  ⟨(463488822997200, 7719352403162400), (188825805168000, 3324744117895200), 16, 303531235207200⟩,
  ⟨(188825805168000, 3324744117895200), (630299823753600, 11712750471021600), 19, -262946180296800⟩,
  ⟨(630299823753600, 11712750471021600), (96724144717200, 2108388248366400), 18, 367353643456800⟩,
  ⟨(96724144717200, 2108388248366400), (118127674665000, 2600669437165800), 23, -116267080129200⟩,
  ⟨(118127674665000, 2600669437165800), (271352319638400, 5818386981607200), 21, 119988269200800⟩,
  ⟨(271352319638400, 5818386981607200), (169202556322800, 3775391715295200), 20, 391340588839200⟩,
  ⟨(169202556322800, 3775391715295200), (649280565133200, 14817185917934400), 23, -116267080129200⟩,
  ⟨(649280565133200, 14817185917934400), (61537937260800, 1886848104741600), 22, 533013485004000⟩,
  ⟨(61537937260800, 1886848104741600), (152836463379600, 4169311257711600), 25, 348399673221600⟩,
  ⟨(152836463379600, 4169311257711600), (15888674201400, 882564317434800), 24, 501236136601200⟩,
  ⟨(15888674201400, 882564317434800), (-5378940705600, 414676789480800), 22, 533013485004000⟩,
  ⟨(-5378940705600, 414676789480800), (-27584987189760, 214822371123360), 9, 463087255831200⟩,
  ⟨(-27584987189760, 214822371123360), (-11547286951200, 278973172077600), 4, 325162319882400⟩,
  ⟨(-11547286951200, 278973172077600), (-13642260231600, 232883759908800), 22, 533013485004000⟩,
  ⟨(-13642260231600, 232883759908800), (-20747636910000, 197356876516800), 5, 301095061066800⟩,
  ⟨(-20747636910000, 197356876516800), (-32033586499200, 174784977338400), 2, 238852150336800⟩,
  ⟨(-32033586499200, 174784977338400), (-40498048691100, 98604817611300), 9, 463087255831200⟩,
  ⟨(-40498048691100, 98604817611300), (-58468179369600, 8754164218800), 5, 301095061066800⟩,
  ⟨(-58468179369600, 8754164218800), (-87809353632000, -79269358568400), 3, 184158702327600⟩,
  ⟨(-87809353632000, -79269358568400), (-105540774939600, -97000779876000), 1, 8539995063600⟩,
  ⟨(-105540774939600, -97000779876000), (-43155084772800, 152541980791200), 4, 325162319882400⟩,
  ⟨(-43155084772800, 152541980791200), (-230312155273200, -221772160209600), 2, 238852150336800⟩,
  ⟨(-230312155273200, -221772160209600), (-152247498202800, -143707503139200), 1, 8539995063600⟩]

private theorem rows0 : block edges 0 8 = true := by decide +kernel
private theorem rows8 : block edges 8 8 = true := by decide +kernel
private theorem rows16 : block edges 16 8 = true := by decide +kernel
private theorem rows24 : block edges 24 8 = true := by decide +kernel
private theorem rows32 : block edges 32 8 = true := by decide +kernel
private theorem rows40 : block edges 40 8 = true := by decide +kernel
private theorem rows48 : block edges 48 8 = true := by decide +kernel
private theorem rows56 : block edges 56 8 = true := by decide +kernel
private theorem rows64 : block edges 64 8 = true := by decide +kernel
private theorem rows72 : block edges 72 8 = true := by decide +kernel
private theorem rows80 : block edges 80 8 = true := by decide +kernel
private theorem rows88 : block edges 88 8 = true := by decide +kernel
private theorem rows96 : block edges 96 8 = true := by decide +kernel
private theorem rows104 : block edges 104 8 = true := by decide +kernel
private theorem rows112 : block edges 112 8 = true := by decide +kernel
private theorem rows120 : block edges 120 8 = true := by decide +kernel
private theorem rows128 : block edges 128 8 = true := by decide +kernel
private theorem rows136 : block edges 136 8 = true := by decide +kernel
private theorem rows144 : block edges 144 8 = true := by decide +kernel
private theorem rows152 : block edges 152 8 = true := by decide +kernel
private theorem rows160 : block edges 160 8 = true := by decide +kernel
private theorem rows168 : block edges 168 8 = true := by decide +kernel
private theorem rows176 : block edges 176 8 = true := by decide +kernel
private theorem rows184 : block edges 184 8 = true := by decide +kernel
private theorem rows192 : block edges 192 8 = true := by decide +kernel
private theorem rows200 : block edges 200 8 = true := by decide +kernel
private theorem rows208 : block edges 208 8 = true := by decide +kernel
private theorem rows216 : block edges 216 8 = true := by decide +kernel
private theorem rows224 : block edges 224 8 = true := by decide +kernel
private theorem rows232 : block edges 232 8 = true := by decide +kernel
private theorem rows240 : block edges 240 8 = true := by decide +kernel
private theorem rows248 : block edges 248 8 = true := by decide +kernel
private theorem rows256 : block edges 256 8 = true := by decide +kernel
private theorem rows264 : block edges 264 8 = true := by decide +kernel
private theorem rows272 : block edges 272 8 = true := by decide +kernel
private theorem rows280 : block edges 280 8 = true := by decide +kernel
private theorem rows288 : block edges 288 8 = true := by decide +kernel
private theorem rows296 : block edges 296 8 = true := by decide +kernel
private theorem rows304 : block edges 304 8 = true := by decide +kernel

private theorem range0to16 : block edges 0 16 = true :=
  joinBlocks edges 0 8 8 rows0 rows8
private theorem range16to32 : block edges 16 16 = true :=
  joinBlocks edges 16 8 8 rows16 rows24
private theorem range0to32 : block edges 0 32 = true :=
  joinBlocks edges 0 16 16 range0to16 range16to32
private theorem range32to48 : block edges 32 16 = true :=
  joinBlocks edges 32 8 8 rows32 rows40
private theorem range56to72 : block edges 56 16 = true :=
  joinBlocks edges 56 8 8 rows56 rows64
private theorem range48to72 : block edges 48 24 = true :=
  joinBlocks edges 48 8 16 rows48 range56to72
private theorem range32to72 : block edges 32 40 = true :=
  joinBlocks edges 32 16 24 range32to48 range48to72
private theorem range0to72 : block edges 0 72 = true :=
  joinBlocks edges 0 32 40 range0to32 range32to72
private theorem range72to88 : block edges 72 16 = true :=
  joinBlocks edges 72 8 8 rows72 rows80
private theorem range96to112 : block edges 96 16 = true :=
  joinBlocks edges 96 8 8 rows96 rows104
private theorem range88to112 : block edges 88 24 = true :=
  joinBlocks edges 88 8 16 rows88 range96to112
private theorem range72to112 : block edges 72 40 = true :=
  joinBlocks edges 72 16 24 range72to88 range88to112
private theorem range112to128 : block edges 112 16 = true :=
  joinBlocks edges 112 8 8 rows112 rows120
private theorem range136to152 : block edges 136 16 = true :=
  joinBlocks edges 136 8 8 rows136 rows144
private theorem range128to152 : block edges 128 24 = true :=
  joinBlocks edges 128 8 16 rows128 range136to152
private theorem range112to152 : block edges 112 40 = true :=
  joinBlocks edges 112 16 24 range112to128 range128to152
private theorem range72to152 : block edges 72 80 = true :=
  joinBlocks edges 72 40 40 range72to112 range112to152
private theorem range0to152 : block edges 0 152 = true :=
  joinBlocks edges 0 72 80 range0to72 range72to152
private theorem range152to168 : block edges 152 16 = true :=
  joinBlocks edges 152 8 8 rows152 rows160
private theorem range176to192 : block edges 176 16 = true :=
  joinBlocks edges 176 8 8 rows176 rows184
private theorem range168to192 : block edges 168 24 = true :=
  joinBlocks edges 168 8 16 rows168 range176to192
private theorem range152to192 : block edges 152 40 = true :=
  joinBlocks edges 152 16 24 range152to168 range168to192
private theorem range192to208 : block edges 192 16 = true :=
  joinBlocks edges 192 8 8 rows192 rows200
private theorem range216to232 : block edges 216 16 = true :=
  joinBlocks edges 216 8 8 rows216 rows224
private theorem range208to232 : block edges 208 24 = true :=
  joinBlocks edges 208 8 16 rows208 range216to232
private theorem range192to232 : block edges 192 40 = true :=
  joinBlocks edges 192 16 24 range192to208 range208to232
private theorem range152to232 : block edges 152 80 = true :=
  joinBlocks edges 152 40 40 range152to192 range192to232
private theorem range232to248 : block edges 232 16 = true :=
  joinBlocks edges 232 8 8 rows232 rows240
private theorem range256to272 : block edges 256 16 = true :=
  joinBlocks edges 256 8 8 rows256 rows264
private theorem range248to272 : block edges 248 24 = true :=
  joinBlocks edges 248 8 16 rows248 range256to272
private theorem range232to272 : block edges 232 40 = true :=
  joinBlocks edges 232 16 24 range232to248 range248to272
private theorem range272to288 : block edges 272 16 = true :=
  joinBlocks edges 272 8 8 rows272 rows280
private theorem range296to312 : block edges 296 16 = true :=
  joinBlocks edges 296 8 8 rows296 rows304
private theorem range288to312 : block edges 288 24 = true :=
  joinBlocks edges 288 8 16 rows288 range296to312
private theorem range272to312 : block edges 272 40 = true :=
  joinBlocks edges 272 16 24 range272to288 range288to312
private theorem range232to312 : block edges 232 80 = true :=
  joinBlocks edges 232 40 40 range232to272 range272to312
private theorem range152to312 : block edges 152 160 = true :=
  joinBlocks edges 152 80 80 range152to232 range232to312
private theorem range0to312 : block edges 0 312 = true :=
  joinBlocks edges 0 152 160 range0to152 range152to312

private theorem drawing : RealDrawing 26 312 lines edges := by
  have size_eq : edges.size = 312 := by decide
  apply realize (by decide) (by decide) size_eq (by decide) (by decide +kernel)
  rw [size_eq]
  simpa only [block, Nat.zero_add] using range0to312

theorem maximum : IsGreatest (possible 26) 312 :=
  greatest_of_witness (attainable drawing) (by decide)

end N26

namespace N28

private def lines : List (ℤ × ℤ) :=
  [(0, -207931478554800), (1, -1031786676320400), (2, 801126496170000), (3, 425982449692800), (4, 757435988509200), (5, -1513586962087200), (6, 1093788646750800), (7, -846102018762000), (8, -385665106226400), (9, 74852119742400), (10, 1047769049527200), (11, -1222129513004400), (12, 825702406729200), (13, -1599120768445200), (14, 1075396870548000), (15, -533281196448000), (16, 1190807274056400), (17, -1526276484532800), (18, 690133331487600), (19, -571831644384000), (20, 1382435125671600), (21, 551191092051600), (22, 1317140304480000), (23, 1240601602640400), (24, -172834508246400), (25, 680495719503600), (26, 897502616010000), (27, -757676928808800)]

private def edges : Array Edge := #[
  ⟨(-241341866766000, -207931478554800), (-216953354217600, -207931478554800), 0, -207931478554800⟩,
  ⟨(-216953354217600, -207931478554800), (-222602065686000, -241823747365200), 6, 1093788646750800⟩,
  ⟨(-222602065686000, -241823747365200), (-211304642749200, -207931478554800), 3, 425982449692800⟩,
  ⟨(-211304642749200, -207931478554800), (-125570052808200, -207931478554800), 0, -207931478554800⟩,
  ⟨(-125570052808200, -207931478554800), (-88826657119200, 159502478335200), 10, 1047769049527200⟩,
  ⟨(-88826657119200, 159502478335200), (-59037674623200, 248869425823200), 3, 425982449692800⟩,
  ⟨(-59037674623200, 248869425823200), (-57705201754200, 267524045989200), 14, 1075396870548000⟩,
  ⟨(-57705201754200, 267524045989200), (-58832678797200, 249484413301200), 16, 1190807274056400⟩,
  ⟨(-58832678797200, 249484413301200), (-56261922116400, 257196683343600), 3, 425982449692800⟩,
  ⟨(-56261922116400, 257196683343600), (-69591589867800, -9396671684400), 20, 1382435125671600⟩,
  ⟨(-69591589867800, -9396671684400), (-49143789775080, 235976929428240), 12, 825702406729200⟩,
  ⟨(-49143789775080, 235976929428240), (-69321444683400, -207931478554800), 22, 1317140304480000⟩,
  ⟨(-69321444683400, -207931478554800), (-62979699182400, -207931478554800), 0, -207931478554800⟩,
  ⟨(-62979699182400, -207931478554800), (-40730957647380, 303789576750660), 23, 1240601602640400⟩,
  ⟨(-40730957647380, 303789576750660), (-20500876796400, 364479819303600), 3, 425982449692800⟩,
  ⟨(-20500876796400, 364479819303600), (-25921160565300, 223552441312200), 26, 897502616010000⟩,
  ⟨(-25921160565300, 223552441312200), (-17610058786320, 373152273333840), 18, 690133331487600⟩,
  ⟨(-17610058786320, 373152273333840), (-11568784991400, 391276094718600), 3, 425982449692800⟩,
  ⟨(-11568784991400, 391276094718600), (-32326156863000, -127658202071400), 25, 680495719503600⟩,
  ⟨(-32326156863000, -127658202071400), (-36148693838400, -207931478554800), 21, 551191092051600⟩,
  ⟨(-36148693838400, -207931478554800), (-35537087922336, -207931478554800), 0, -207931478554800⟩,
  ⟨(-35537087922336, -207931478554800), (-37852724985075, -265822405123275), 25, 680495719503600⟩,
  ⟨(-37852724985075, -265822405123275), (-48391205662800, -360668731222800), 9, 74852119742400⟩,
  ⟨(-48391205662800, -360668731222800), (-42516695944800, -207931478554800), 26, 897502616010000⟩,
  ⟨(-42516695944800, -207931478554800), (-49892489446800, -207931478554800), 0, -207931478554800⟩,
  ⟨(-49892489446800, -207931478554800), (-68364579082800, -540429092002800), 18, 690133331487600⟩,
  ⟨(-68364579082800, -540429092002800), (-83267820207000, -674558262120600), 9, 74852119742400⟩,
  ⟨(-83267820207000, -674558262120600), (-103290376316400, -1135077052636800), 23, 1240601602640400⟩,
  ⟨(-103290376316400, -1135077052636800), (-111853665752400, -1143640342072800), 1, -1031786676320400⟩,
  ⟨(-111853665752400, -1143640342072800), (-95560629595200, -785193546614400), 22, 1317140304480000⟩,
  ⟨(-95560629595200, -785193546614400), (-118871182357200, -994988521472400), 9, 74852119742400⟩,
  ⟨(-118871182357200, -994988521472400), (-79518330211320, -207931478554800), 20, 1382435125671600⟩,
  ⟨(-79518330211320, -207931478554800), (-86136157107000, -207931478554800), 0, -207931478554800⟩,
  ⟨(-86136157107000, -207931478554800), (-91276216831800, -269612195252400), 12, 825702406729200⟩,
  ⟨(-91276216831800, -269612195252400), (-87421172038200, -207931478554800), 16, 1190807274056400⟩,
  ⟨(-87421172038200, -207931478554800), (-91666310650200, -207931478554800), 0, -207931478554800⟩,
  ⟨(-91666310650200, -207931478554800), (-162091042066800, -1193877718387200), 14, 1075396870548000⟩,
  ⟨(-162091042066800, -1193877718387200), (-148172930025120, -1179959606345520), 1, -1031786676320400⟩,
  ⟨(-148172930025120, -1179959606345520), (-159422164902000, -1359947364375600), 16, 1190807274056400⟩,
  ⟨(-159422164902000, -1359947364375600), (-138329849507850, -1170116525828250), 9, 74852119742400⟩,
  ⟨(-138329849507850, -1170116525828250), (-127064305368000, -1158850981688400), 1, -1031786676320400⟩,
  ⟨(-127064305368000, -1158850981688400), (-147341685991500, -1564398594158400), 20, 1382435125671600⟩,
  ⟨(-147341685991500, -1564398594158400), (-121628957907600, -1358696769487200), 8, -385665106226400⟩,
  ⟨(-121628957907600, -1358696769487200), (-144216154882800, -1855615102941600), 22, 1317140304480000⟩,
  ⟨(-144216154882800, -1855615102941600), (-139657759113600, -1823706332557200), 7, -846102018762000⟩,
  ⟨(-139657759113600, -1823706332557200), (-110093654230560, -1291552444662480), 18, 690133331487600⟩,
  ⟨(-110093654230560, -1291552444662480), (-108417780591120, -1253007350955360), 23, 1240601602640400⟩,
  ⟨(-108417780591120, -1253007350955360), (-107579843771400, -1246303856397600), 8, -385665106226400⟩,
  ⟨(-107579843771400, -1246303856397600), (-101289412224000, -1133076088544400), 18, 690133331487600⟩,
  ⟨(-101289412224000, -1133076088544400), (-92303081442000, -1124089757762400), 1, -1031786676320400⟩,
  ⟨(-92303081442000, -1124089757762400), (-72065861406000, -962191997474400), 8, -385665106226400⟩,
  ⟨(-72065861406000, -962191997474400), (-69262304791680, -903317308573680), 21, 551191092051600⟩,
  ⟨(-69262304791680, -903317308573680), (-71287095679800, -955961871664800), 26, 897502616010000⟩,
  ⟨(-71287095679800, -955961871664800), (-62715342690000, -887387847746400), 8, -385665106226400⟩,
  ⟨(-62715342690000, -887387847746400), (-71345099826000, -1103131776146400), 25, 680495719503600⟩,
  ⟨(-71345099826000, -1103131776146400), (-37345746438000, -1069132422758400), 1, -1031786676320400⟩,
  ⟨(-37345746438000, -1069132422758400), (-39603971206800, -1123329817209600), 24, -172834508246400⟩,
  ⟨(-39603971206800, -1123329817209600), (-39102602789250, -1119820238286750), 7, -846102018762000⟩,
  ⟨(-39102602789250, -1119820238286750), (-40049632022400, -1134025676784000), 15, -533281196448000⟩,
  ⟨(-40049632022400, -1134025676784000), (-70565918623200, -1866416555203200), 24, -172834508246400⟩,
  ⟨(-70565918623200, -1866416555203200), (-67268236978800, -1849928146981200), 5, -1513586962087200⟩,
  ⟨(-67268236978800, -1849928146981200), (-79799427227520, -2088020761706880), 19, -571831644384000⟩,
  ⟨(-79799427227520, -2088020761706880), (-80715000366000, -2109994517030400), 24, -172834508246400⟩,
  ⟨(-80715000366000, -2109994517030400), (-48576241513800, -1756468169656200), 11, -1222129513004400⟩,
  ⟨(-48576241513800, -1756468169656200), (-34359546967200, -1685384696923200), 5, -1513586962087200⟩,
  ⟨(-34359546967200, -1685384696923200), (-10542682596600, -1042329358917000), 27, -757676928808800⟩,
  ⟨(-10542682596600, -1042329358917000), (-25553057329800, -1057339733650200), 1, -1031786676320400⟩,
  ⟨(-25553057329800, -1057339733650200), (-22855864531500, -1006093070482500), 19, -571831644384000⟩,
  ⟨(-22855864531500, -1006093070482500), (-30947442926400, -1062734119246800), 7, -846102018762000⟩,
  ⟨(-30947442926400, -1062734119246800), (-35607534276600, -1067394210597000), 1, -1031786676320400⟩,
  ⟨(-35607534276600, -1067394210597000), (9637611984000, -388717016688000), 15, -533281196448000⟩,
  ⟨(9637611984000, -388717016688000), (16924230741600, -250271260293600), 19, -571831644384000⟩,
  ⟨(16924230741600, -250271260293600), (-13301912373750, -492080405216400), 8, -385665106226400⟩,
  ⟨(-13301912373750, -492080405216400), (-1462373762850, -207931478554800), 24, -172834508246400⟩,
  ⟨(-1462373762850, -207931478554800), (-31420399810800, -207931478554800), 0, -207931478554800⟩,
  ⟨(-31420399810800, -207931478554800), (16512441865920, 223464096535680), 9, 74852119742400⟩,
  ⟨(16512441865920, 223464096535680), (28515093235200, 511527729398400), 24, -172834508246400⟩,
  ⟨(28515093235200, 511527729398400), (-6956035686600, 405114342633000), 3, 425982449692800⟩,
  ⟨(-6956035686600, 405114342633000), (12132052732800, 805964199440400), 21, 551191092051600⟩,
  ⟨(12132052732800, 805964199440400), (4807332644400, 776665319086800), 4, 757435988509200⟩,
  ⟨(4807332644400, 776665319086800), (1376801712000, 714915762303600), 18, 690133331487600⟩,
  ⟨(1376801712000, 714915762303600), (3663822333600, 772091277843600), 25, 680495719503600⟩,
  ⟨(3663822333600, 772091277843600), (-6366664886400, 731969328963600), 4, 757435988509200⟩,
  ⟨(-6366664886400, 731969328963600), (-5128586377200, 764159370202800), 26, 897502616010000⟩,
  ⟨(-5128586377200, 764159370202800), (-8533302277500, 723302779399200), 12, 825702406729200⟩,
  ⟨(-8533302277500, 723302779399200), (-25429769164800, 655716911850000), 4, 757435988509200⟩,
  ⟨(-25429769164800, 655716911850000), (-37718108719200, 373085102098800), 23, 1240601602640400⟩,
  ⟨(-37718108719200, 373085102098800), (-44413328559600, 292742464014000), 12, 825702406729200⟩,
  ⟨(-44413328559600, 292742464014000), (-46903044988800, 285273314726400), 3, 425982449692800⟩,
  ⟨(-46903044988800, 285273314726400), (-31094684220600, 633057251626800), 22, 1317140304480000⟩,
  ⟨(-31094684220600, 633057251626800), (-31796088203880, 630251635693680), 4, 757435988509200⟩,
  ⟨(-31796088203880, 630251635693680), (-51173042520600, 358974275259600), 14, 1075396870548000⟩,
  ⟨(-51173042520600, 358974275259600), (-39062446072650, 601186204218600), 20, 1382435125671600⟩,
  ⟨(-39062446072650, 601186204218600), (-36114273795600, 612978893326800), 4, 757435988509200⟩,
  ⟨(-36114273795600, 612978893326800), (-27834341277600, 745457813614800), 16, 1190807274056400⟩,
  ⟨(-27834341277600, 745457813614800), (-25800690415500, 749525115339000), 2, 801126496170000⟩,
  ⟨(-25800690415500, 749525115339000), (-30217929241500, 652345861167000), 22, 1317140304480000⟩,
  ⟨(-30217929241500, 652345861167000), (-22855864531500, 755414767107000), 14, 1075396870548000⟩,
  ⟨(-22855864531500, 755414767107000), (-20927386022400, 759271724125200), 2, 801126496170000⟩,
  ⟨(-20927386022400, 759271724125200), (-18356081343600, 818411731737600), 23, 1240601602640400⟩,
  ⟨(-18356081343600, 818411731737600), (-6906955255200, 978699496975200), 14, 1075396870548000⟩,
  ⟨(-6906955255200, 978699496975200), (9391652094825, 1141685570475450), 10, 1047769049527200⟩,
  ⟨(9391652094825, 1141685570475450), (-4015671660000, 793095152850000), 26, 897502616010000⟩,
  ⟨(-4015671660000, 793095152850000), (-2457591055920, 796211314058160), 2, 801126496170000⟩,
  ⟨(-2457591055920, 796211314058160), (11169745171200, 959739348783600), 12, 825702406729200⟩,
  ⟨(11169745171200, 959739348783600), (5244816376800, 811616128923600), 25, 680495719503600⟩,
  ⟨(5244816376800, 811616128923600), (6937072792650, 815000641755300), 2, 801126496170000⟩,
  ⟨(6937072792650, 815000641755300), (22594845873600, 1096840557212400), 18, 690133331487600⟩,
  ⟨(22594845873600, 1096840557212400), (30501257186400, 1191717492966000), 12, 825702406729200⟩,
  ⟨(30501257186400, 1191717492966000), (13154494953600, 827435486077200), 21, 551191092051600⟩,
  ⟨(13154494953600, 827435486077200), (21845253830400, 844817003830800), 2, 801126496170000⟩,
  ⟨(21845253830400, 844817003830800), (46513524837780, 943490087860320), 4, 757435988509200⟩,
  ⟨(46513524837780, 943490087860320), (44270954746200, 889668405662400), 24, -172834508246400⟩,
  ⟨(44270954746200, 889668405662400), (62352136999152, 925830770168304), 2, 801126496170000⟩,
  ⟨(62352136999152, 925830770168304), (49319140770900, 573939872005500), 27, -757676928808800⟩,
  ⟨(49319140770900, 573939872005500), (58521721658400, 601547614668000), 3, 425982449692800⟩,
  ⟨(58521721658400, 601547614668000), (46251613808400, 491116644018000), 9, 74852119742400⟩,
  ⟨(46251613808400, 491116644018000), (23230660553100, -130449093875100), 27, -757676928808800⟩,
  ⟨(23230660553100, -130449093875100), (19152640306800, -207931478554800), 19, -571831644384000⟩,
  ⟨(19152640306800, -207931478554800), (20360942602000, -207931478554800), 0, -207931478554800⟩,
  ⟨(20360942602000, -207931478554800), (19579569609600, -229028549349600), 27, -757676928808800⟩,
  ⟨(19579569609600, -229028549349600), (21088012888800, -216961003116000), 8, -385665106226400⟩,
  ⟨(21088012888800, -216961003116000), (18699644363400, -252786530997000), 15, -533281196448000⟩,
  ⟨(18699644363400, -252786530997000), (-4421254497660, -877050800245620), 27, -757676928808800⟩,
  ⟨(-4421254497660, -877050800245620), (68017446577080, -369979892722440), 7, -846102018762000⟩,
  ⟨(68017446577080, -369979892722440), (50691161921400, -664526731869000), 17, -1526276484532800⟩,
  ⟨(50691161921400, -664526731869000), (19034283668400, -1012752392652000), 11, -1222129513004400⟩,
  ⟨(19034283668400, -1012752392652000), (30905613013275, -1000881063307125), 1, -1031786676320400⟩,
  ⟨(30905613013275, -1000881063307125), (1057460203800, -1508299661068200), 17, -1526276484532800⟩,
  ⟨(1057460203800, -1508299661068200), (10691725794750, -1460128333113450), 5, -1513586962087200⟩,
  ⟨(10691725794750, -1460128333113450), (-18211070978100, -1835864691160500), 13, -1599120768445200⟩,
  ⟨(-18211070978100, -1835864691160500), (-76859955572400, -2832895729263600), 17, -1526276484532800⟩,
  ⟨(-76859955572400, -2832895729263600), (-60103131402600, -2380461476679000), 27, -757676928808800⟩,
  ⟨(-60103131402600, -2380461476679000), (-129662387290800, -3284731803225600), 13, -1599120768445200⟩,
  ⟨(-129662387290800, -3284731803225600), (-193348853755200, -4813206998371200), 24, -172834508246400⟩,
  ⟨(-193348853755200, -4813206998371200), (-269308788949200, -6104525896669200), 17, -1526276484532800⟩,
  ⟨(-269308788949200, -6104525896669200), (-535168562128200, -13016879999323200), 26, 897502616010000⟩,
  ⟨(-535168562128200, -13016879999323200), (-853330227750000, -20652759974246400), 24, -172834508246400⟩,
  ⟨(-853330227750000, -20652759974246400), (-275846525504550, -6215667418110150), 25, 680495719503600⟩,
  ⟨(-275846525504550, -6215667418110150), (-461146347862200, -9365764398190200), 17, -1526276484532800⟩,
  ⟨(-461146347862200, -9365764398190200), (-453108311756100, -9180889567749900), 23, 1240601602640400⟩,
  ⟨(-453108311756100, -9180889567749900), (-209904894342000, -4560024636882000), 19, -571831644384000⟩,
  ⟨(-209904894342000, -4560024636882000), (-217006896506400, -4744676693156400), 26, 897502616010000⟩,
  ⟨(-217006896506400, -4744676693156400), (-208721227314600, -4537534963361400), 25, 680495719503600⟩,
  ⟨(-208721227314600, -4537534963361400), (-81287233577550, -2116289082357450), 19, -571831644384000⟩,
  ⟨(-81287233577550, -2116289082357450), (-135901802322000, -2717049338546400), 11, -1222129513004400⟩,
  ⟨(-135901802322000, -2717049338546400), (-189968040662400, -4068705297056400), 25, 680495719503600⟩,
  ⟨(-189968040662400, -4068705297056400), (-192047952650400, -4095744152900400), 13, -1599120768445200⟩,
  ⟨(-192047952650400, -4095744152900400), (-141308808600960, -2776526407614960), 26, 897502616010000⟩,
  ⟨(-141308808600960, -2776526407614960), (-172212079139100, -3116462383534500), 11, -1222129513004400⟩,
  ⟨(-172212079139100, -3116462383534500), (-180745381416600, -3244461917697000), 15, -533281196448000⟩,
  ⟨(-180745381416600, -3244461917697000), (-268788982562100, -5093377541752500), 21, 551191092051600⟩,
  ⟨(-268788982562100, -5093377541752500), (-283972237108560, -5290759850856480), 13, -1599120768445200⟩,
  ⟨(-283972237108560, -5290759850856480), (-344705255294400, -6687619269130800), 23, 1240601602640400⟩,
  ⟨(-344705255294400, -6687619269130800), (-519366894146100, -10355513685016500), 21, 551191092051600⟩,
  ⟨(-519366894146100, -10355513685016500), (-477222420074400, -9639057625797600), 17, -1526276484532800⟩,
  ⟨(-477222420074400, -9639057625797600), (-561511368217800, -11240547640522200), 19, -571831644384000⟩,
  ⟨(-561511368217800, -11240547640522200), (-765949212428400, -15533742368944800), 21, 551191092051600⟩,
  ⟨(-765949212428400, -15533742368944800), (-629657316288000, -12535320653856000), 22, 1317140304480000⟩,
  ⟨(-629657316288000, -12535320653856000), (-1954266770055600, -37702900275440400), 19, -571831644384000⟩,
  ⟨(-1954266770055600, -37702900275440400), (-969570536734800, -18008975609024400), 20, 1382435125671600⟩,
  ⟨(-969570536734800, -18008975609024400), (-568683357802560, -11193893567176320), 17, -1526276484532800⟩,
  ⟨(-568683357802560, -11193893567176320), (-324029008102800, -5811497873781600), 22, 1317140304480000⟩,
  ⟨(-324029008102800, -5811497873781600), (-425936556302400, -7136296000376400), 13, -1599120768445200⟩,
  ⟨(-425936556302400, -7136296000376400), (-383143264423920, -6280430162806800), 20, 1382435125671600⟩,
  ⟨(-383143264423920, -6280430162806800), (-407804842645200, -6650353836126000), 15, -533281196448000⟩,
  ⟨(-407804842645200, -6650353836126000), (-457850819986560, -7551181428270480), 18, 690133331487600⟩,
  ⟨(-457850819986560, -7551181428270480), (-532919785998600, -8527077986427000), 13, -1599120768445200⟩,
  ⟨(-532919785998600, -8527077986427000), (-1724088470504400, -26394608254014000), 15, -533281196448000⟩,
  ⟨(-1724088470504400, -26394608254014000), (-929976014167200, -13688808952618800), 16, 1190807274056400⟩,
  ⟨(-929976014167200, -13688808952618800), (-2674517638993200, -36367850075356800), 13, -1599120768445200⟩,
  ⟨(-2674517638993200, -36367850075356800), (-765842127850800, -9646392919363200), 14, 1075396870548000⟩,
  ⟨(-765842127850800, -9646392919363200), (-2047831919733600, -23748280630074000), 11, -1222129513004400⟩,
  ⟨(-2047831919733600, -23748280630074000), (-334360885098240, -3186628214449680), 12, 825702406729200⟩,
  ⟨(-334360885098240, -3186628214449680), (-460436912535600, -4069160406511200), 7, -846102018762000⟩,
  ⟨(-460436912535600, -4069160406511200), (-460517225968800, -4069802913976800), 8, -385665106226400⟩,
  ⟨(-460517225968800, -4069802913976800), (-972916929784800, -8681400248320800), 9, 74852119742400⟩,
  ⟨(-972916929784800, -8681400248320800), (-631290356096400, -5265134511436800), 10, 1047769049527200⟩,
  ⟨(-631290356096400, -5265134511436800), (-460477069252200, -4069441503527400), 7, -846102018762000⟩,
  ⟨(-460477069252200, -4069441503527400), (-397109770457400, -3499135814374200), 9, 74852119742400⟩,
  ⟨(-397109770457400, -3499135814374200), (-375973951953600, -3393456721855200), 5, -1513586962087200⟩,
  ⟨(-375973951953600, -3393456721855200), (-302841878238900, -2808400132137600), 8, -385665106226400⟩,
  ⟨(-302841878238900, -2808400132137600), (-334184195545200, -3184507939813200), 12, 825702406729200⟩,
  ⟨(-334184195545200, -3184507939813200), (-333742471662600, -3182299320400200), 5, -1513586962087200⟩,
  ⟨(-333742471662600, -3182299320400200), (-274499841330000, -2767600908072000), 7, -846102018762000⟩,
  ⟨(-274499841330000, -2767600908072000), (-287664870292800, -2951911313551200), 14, 1075396870548000⟩,
  ⟨(-287664870292800, -2951911313551200), (-245854021467600, -2742857069425200), 5, -1513586962087200⟩,
  ⟨(-245854021467600, -2742857069425200), (-482587357412160, -6530590444538160), 16, 1190807274056400⟩,
  ⟨(-482587357412160, -6530590444538160), (-289396070964000, -4405486293608400), 11, -1222129513004400⟩,
  ⟨(-289396070964000, -4405486293608400), (-346150897092000, -5540582816168400), 20, 1382435125671600⟩,
  ⟨(-346150897092000, -5540582816168400), (-273180406356000, -4227113982920400), 18, 690133331487600⟩,
  ⟨(-273180406356000, -4227113982920400), (-230842710680400, -3761399330488800), 11, -1222129513004400⟩,
  ⟨(-230842710680400, -3761399330488800), (-264345928704000, -4498470127008000), 22, 1317140304480000⟩,
  ⟨(-264345928704000, -4498470127008000), (-221735349886050, -3859311444738750), 15, -533281196448000⟩,
  ⟨(-221735349886050, -3859311444738750), (-205227592970400, -3479633035678800), 23, 1240601602640400⟩,
  ⟨(-205227592970400, -3479633035678800), (-177332060505600, -3172782178566000), 11, -1222129513004400⟩,
  ⟨(-177332060505600, -3172782178566000), (-129048628383675, -2158830104005575), 21, 551191092051600⟩,
  ⟨(-129048628383675, -2158830104005575), (-114813789433200, -2087655909253200), 5, -1513586962087200⟩,
  ⟨(-114813789433200, -2087655909253200), (-130071255678000, -2484350031618000), 26, 897502616010000⟩,
  ⟨(-130071255678000, -2484350031618000), (-98030576563920, -2003739844906800), 15, -533281196448000⟩,
  ⟨(-98030576563920, -2003739844906800), (-109704134079540, -2062107632484900), 5, -1513586962087200⟩,
  ⟨(-109704134079540, -2062107632484900), (-84810985459200, -1439778916976400), 25, 680495719503600⟩,
  ⟨(-84810985459200, -1439778916976400), (-91768664988000, -1488482673678000), 7, -846102018762000⟩,
  ⟨(-91768664988000, -1488482673678000), (-77171571693216, -1108958248013616), 26, 897502616010000⟩,
  ⟨(-77171571693216, -1108958248013616), (-79148888418600, -1110935564739000), 1, -1031786676320400⟩,
  ⟨(-79148888418600, -1110935564739000), (-99806650772400, -1544748574168800), 21, 551191092051600⟩,
  ⟨(-99806650772400, -1544748574168800), (-130418976337650, -1759034853125550), 7, -846102018762000⟩,
  ⟨(-130418976337650, -1759034853125550), (-153010475818200, -2278639341178200), 23, 1240601602640400⟩,
  ⟨(-153010475818200, -2278639341178200), (-166513368621600, -2346153805195200), 5, -1513586962087200⟩,
  ⟨(-166513368621600, -2346153805195200), (-156751743248100, -2131398046978200), 22, 1317140304480000⟩,
  ⟨(-156751743248100, -2131398046978200), (-169516945659600, -2361171690385200), 18, 690133331487600⟩,
  ⟨(-169516945659600, -2361171690385200), (-193068139183920, -2478927658006800), 5, -1513586962087200⟩,
  ⟨(-193068139183920, -2478927658006800), (-171425934187200, -2046083558072400), 20, 1382435125671600⟩,
  ⟨(-171425934187200, -2046083558072400), (-226323254757600, -2430364802065200), 7, -846102018762000⟩,
  ⟨(-226323254757600, -2430364802065200), (-197059047535350, -1962137486509200), 16, 1190807274056400⟩,
  ⟨(-197059047535350, -1962137486509200), (-243510329462400, -2333747741925600), 8, -385665106226400⟩,
  ⟨(-243510329462400, -2333747741925600), (-200108950161120, -1726128431707680), 14, 1075396870548000⟩,
  ⟨(-200108950161120, -1726128431707680), (-250283428995600, -2177698741218000), 9, 74852119742400⟩,
  ⟨(-250283428995600, -2177698741218000), (-168862643913600, -1200649320234000), 12, 825702406729200⟩,
  ⟨(-168862643913600, -1200649320234000), (-231061747316400, -1262848423636800), 1, -1031786676320400⟩,
  ⟨(-231061747316400, -1262848423636800), (-512271202322880, -4074942973701600), 10, 1047769049527200⟩,
  ⟨(-512271202322880, -4074942973701600), (-2607375608838000, -14550465006277200), 5, -1513586962087200⟩,
  ⟨(-2607375608838000, -14550465006277200), (-425115064614240, -1456901740934640), 6, 1093788646750800⟩,
  ⟨(-425115064614240, -1456901740934640), (-596407554943200, -1628194231263600), 1, -1031786676320400⟩,
  ⟨(-596407554943200, -1628194231263600), (-331453538816400, -568378166756400), 4, 757435988509200⟩,
  ⟨(-331453538816400, -568378166756400), (-728884563006600, -1760671239327000), 3, 425982449692800⟩,
  ⟨(-728884563006600, -1760671239327000), (-1832913172490400, -2864699848810800), 1, -1031786676320400⟩,
  ⟨(-1832913172490400, -2864699848810800), (-73165537645200, 654795420879600), 2, 801126496170000⟩,
  ⟨(-73165537645200, 654795420879600), (-20617605637200, 970083012927600), 6, 1093788646750800⟩,
  ⟨(-20617605637200, 970083012927600), (32647410595800, 2035383337587600), 20, 1382435125671600⟩,
  ⟨(32647410595800, 2035383337587600), (-13959478608075, 1010031775102350), 22, 1317140304480000⟩,
  ⟨(-13959478608075, 1010031775102350), (-9701862730560, 1035577470367440), 6, 1093788646750800⟩,
  ⟨(-9701862730560, 1035577470367440), (-7113475512000, 1076991665864400), 16, 1190807274056400⟩,
  ⟨(-7113475512000, 1076991665864400), (47277841010400, 2327991945879600), 23, 1240601602640400⟩,
  ⟨(47277841010400, 2327991945879600), (80822084943600, 2998876824543600), 20, 1382435125671600⟩,
  ⟨(80822084943600, 2998876824543600), (29330465804640, 1660094726930640), 26, 897502616010000⟩,
  ⟨(29330465804640, 1660094726930640), (56701283839200, 2098027815483600), 16, 1190807274056400⟩,
  ⟨(56701283839200, 2098027815483600), (35900104640400, 1577998335513600), 25, 680495719503600⟩,
  ⟨(35900104640400, 1577998335513600), (74886539785200, 2123808427540800), 14, 1075396870548000⟩,
  ⟨(74886539785200, 2123808427540800), (46314079812000, 1523786768103600), 21, 551191092051600⟩,
  ⟨(46314079812000, 1523786768103600), (96315884765100, 2423819257259400), 18, 690133331487600⟩,
  ⟨(96315884765100, 2423819257259400), (124823137879440, 2822920800860160), 14, 1075396870548000⟩,
  ⟨(124823137879440, 2822920800860160), (87185968412400, 1919628733651200), 24, -172834508246400⟩,
  ⟨(87185968412400, 1919628733651200), (106202704608000, 2109796095607200), 10, 1047769049527200⟩,
  ⟨(106202704608000, 2109796095607200), (105558622369200, 2092405875159600), 27, -757676928808800⟩,
  ⟨(105558622369200, 2092405875159600), (111033321399000, 2158102263517200), 12, 825702406729200⟩,
  ⟨(111033321399000, 2158102263517200), (179955632656800, 2847325376095200), 10, 1047769049527200⟩,
  ⟨(179955632656800, 2847325376095200), (128124637779600, 1862536473428400), 19, -571831644384000⟩,
  ⟨(128124637779600, 1862536473428400), (180785538133200, 2178501875550000), 6, 1093788646750800⟩,
  ⟨(180785538133200, 2178501875550000), (117337925905200, 1226787692130000), 15, -533281196448000⟩,
  ⟨(117337925905200, 1226787692130000), (136516773753360, 1303503083522640), 4, 757435988509200⟩,
  ⟨(136516773753360, 1303503083522640), (103753482346800, 1008633460863600), 9, 74852119742400⟩,
  ⟨(103753482346800, 1008633460863600), (155160198713520, 1111446893597040), 2, 801126496170000⟩,
  ⟨(155160198713520, 1111446893597040), (139447066730400, 844323649884000), 17, -1526276484532800⟩,
  ⟨(139447066730400, 844323649884000), (162329511183840, 912970983244320), 3, 425982449692800⟩,
  ⟨(162329511183840, 912970983244320), (197798600399400, 1196723696968800), 8, -385665106226400⟩,
  ⟨(197798600399400, 1196723696968800), (218204296783200, 1237535089736400), 2, 801126496170000⟩,
  ⟨(218204296783200, 1237535089736400), (202510321813800, 1033513415134200), 13, -1599120768445200⟩,
  ⟨(202510321813800, 1033513415134200), (206013995337150, 1044024435704250), 3, 425982449692800⟩,
  ⟨(206013995337150, 1044024435704250), (188495627720400, 851322391920000), 11, -1222129513004400⟩,
  ⟨(188495627720400, 851322391920000), (125503124947200, 32419855868400), 13, -1599120768445200⟩,
  ⟨(125503124947200, 32419855868400), (329445702986400, 1460017902142800), 7, -846102018762000⟩,
  ⟨(329445702986400, 1460017902142800), (224806223241600, 1250738942653200), 2, 801126496170000⟩,
  ⟨(224806223241600, 1250738942653200), (278821468926000, 1844906645181600), 11, -1222129513004400⟩,
  ⟨(278821468926000, 1844906645181600), (242691132443760, 1555863953323680), 8, -385665106226400⟩,
  ⟨(242691132443760, 1555863953323680), (261839639661600, 1804794547155600), 13, -1599120768445200⟩,
  ⟨(261839639661600, 1804794547155600), (175670190234000, 1460116749445200), 4, 757435988509200⟩,
  ⟨(175670190234000, 1460116749445200), (200141075534400, 1876121799552000), 17, -1526276484532800⟩,
  ⟨(200141075534400, 1876121799552000), (339645509002800, 3131661700767600), 9, 74852119742400⟩,
  ⟨(339645509002800, 3131661700767600), (238187739207600, 2522915081996400), 6, 1093788646750800⟩,
  ⟨(238187739207600, 2522915081996400), (367720790580000, 4724976955327200), 17, -1526276484532800⟩,
  ⟨(367720790580000, 4724976955327200), (316210049195040, 4209869541477600), 10, 1047769049527200⟩,
  ⟨(316210049195040, 4209869541477600), (452994534392400, 6261636819438000), 15, -533281196448000⟩,
  ⟨(452994534392400, 6261636819438000), (199647721587600, 3221475065780400), 12, 825702406729200⟩,
  ⟨(199647721587600, 3221475065780400), (329445702986400, 5687636712357600), 19, -571831644384000⟩,
  ⟨(329445702986400, 5687636712357600), (141005676873600, 3049476346778400), 14, 1075396870548000⟩,
  ⟨(141005676873600, 3049476346778400), (160867806699600, 3585753852080400), 27, -757676928808800⟩,
  ⟨(160867806699600, 3585753852080400), (143827973289000, 3279036850689600), 18, 690133331487600⟩,
  ⟨(143827973289000, 3279036850689600), (170455222787850, 3918090838662000), 24, -172834508246400⟩,
  ⟨(170455222787850, 3918090838662000), (127923236400960, 3237579056471760), 16, 1190807274056400⟩,
  ⟨(127923236400960, 3237579056471760), (218144670143400, 5132229165063000), 21, 551191092051600⟩,
  ⟨(218144670143400, 5132229165063000), (305730293497200, 7497040995615600), 27, -757676928808800⟩,
  ⟨(305730293497200, 7497040995615600), (140387881233600, 4190192750343600), 20, 1382435125671600⟩,
  ⟨(140387881233600, 4190192750343600), (212214861658800, 5985867260973600), 25, 680495719503600⟩,
  ⟨(212214861658800, 5985867260973600), (76538701839600, 3000991744951200), 22, 1317140304480000⟩,
  ⟨(76538701839600, 3000991744951200), (114366328876800, 3871027166806800), 23, 1240601602640400⟩,
  ⟨(114366328876800, 3871027166806800), (1655179544818800, 43932170781298800), 26, 897502616010000⟩,
  ⟨(1655179544818800, 43932170781298800), (719086324156200, 18657653823408600), 27, -757676928808800⟩,
  ⟨(719086324156200, 18657653823408600), (280052941568400, 7681819258713600), 25, 680495719503600⟩,
  ⟨(280052941568400, 7681819258713600), (499569632862300, 12730703158473300), 23, 1240601602640400⟩,
  ⟨(499569632862300, 12730703158473300), (414963446657760, 10446336130950720), 27, -757676928808800⟩,
  ⟨(414963446657760, 10446336130950720), (744987406363200, 17706863244470400), 22, 1317140304480000⟩,
  ⟨(744987406363200, 17706863244470400), (388817408479500, 9158783295261600), 24, -172834508246400⟩,
  ⟨(388817408479500, 9158783295261600), (831244033620000, 18007315798071600), 20, 1382435125671600⟩,
  ⟨(831244033620000, 18007315798071600), (241341866766000, 5619370294137600), 21, 551191092051600⟩,
  ⟨(241341866766000, 5619370294137600), (194947473520800, 4505904856252800), 24, -172834508246400⟩,
  ⟨(194947473520800, 4505904856252800), (177134927533200, 4024966114587600), 27, -757676928808800⟩,
  ⟨(177134927533200, 4024966114587600), (250336971284400, 5196198814606800), 16, 1190807274056400⟩,
  ⟨(250336971284400, 5196198814606800), (1261964975871600, 23405502897176400), 18, 690133331487600⟩,
  ⟨(1261964975871600, 23405502897176400), (587546306146800, 10591548172405200), 19, -571831644384000⟩,
  ⟨(587546306146800, 10591548172405200), (2717083758589200, 44664147411483600), 16, 1190807274056400⟩,
  ⟨(2717083758589200, 44664147411483600), (867224451693600, 13216539194258400), 17, -1526276484532800⟩,
  ⟨(867224451693600, 13216539194258400), (1608678066996000, 23596889808492000), 14, 1075396870548000⟩,
  ⟨(1608678066996000, 23596889808492000), (496497644042400, 6914183464188000), 15, -533281196448000⟩,
  ⟨(496497644042400, 6914183464188000), (470395778252400, 6470451745758000), 17, -1526276484532800⟩,
  ⟨(470395778252400, 6470451745758000), (2424823175174400, 29923580508822000), 12, 825702406729200⟩,
  ⟨(2424823175174400, 29923580508822000), (882296605990800, 9870735109435200), 13, -1599120768445200⟩,
  ⟨(882296605990800, 9870735109435200), (2269898562531600, 23746754674843200), 10, 1047769049527200⟩,
  ⟨(2269898562531600, 23746754674843200), (648490816373400, 5911269467103000), 11, -1222129513004400⟩,
  ⟨(648490816373400, 5911269467103000), (418493222046900, 3841291118164500), 9, 74852119742400⟩,
  ⟨(418493222046900, 3841291118164500), (384701345028000, 3401996716918800), 13, -1599120768445200⟩,
  ⟨(384701345028000, 3401996716918800), (463183631951040, 3872890438457040), 6, 1093788646750800⟩,
  ⟨(463183631951040, 3872890438457040), (282795071644800, 1888616275088400), 11, -1222129513004400⟩,
  ⟨(282795071644800, 1888616275088400), (285775273683900, 1900537083244800), 4, 757435988509200⟩,
  ⟨(285775273683900, 1900537083244800), (739726876488600, 5532149905682400), 8, -385665106226400⟩,
  ⟨(739726876488600, 5532149905682400), (1939890665512800, 12733132639827600), 6, 1093788646750800⟩,
  ⟨(1939890665512800, 12733132639827600), (534512669090400, 2895486664870800), 7, -846102018762000⟩,
  ⟨(534512669090400, 2895486664870800), (2271022950596400, 9841527790894800), 4, 757435988509200⟩,
  ⟨(2271022950596400, 9841527790894800), (969784705890000, 3335336567362800), 5, -1513586962087200⟩,
  ⟨(969784705890000, 3335336567362800), (375144046477200, 1551414589124400), 3, 425982449692800⟩,
  ⟨(375144046477200, 1551414589124400), (771571152752400, 2344268801674800), 2, 801126496170000⟩,
  ⟨(771571152752400, 2344268801674800), (261131096706480, -207931478554800), 5, -1513586962087200⟩,
  ⟨(261131096706480, -207931478554800), (823855197765600, -207931478554800), 0, -207931478554800⟩,
  ⟨(823855197765600, -207931478554800), (47277841010400, -984508835310000), 1, -1031786676320400⟩,
  ⟨(47277841010400, -984508835310000), (107014560760800, -207931478554800), 13, -1599120768445200⟩,
  ⟨(107014560760800, -207931478554800), (92199821313600, -207931478554800), 0, -207931478554800⟩,
  ⟨(92199821313600, -207931478554800), (94006873560600, -188053903837800), 11, -1222129513004400⟩,
  ⟨(94006873560600, -188053903837800), (91167220029600, -207931478554800), 7, -846102018762000⟩,
  ⟨(91167220029600, -207931478554800), (77549706234000, -207931478554800), 0, -207931478554800⟩,
  ⟨(77549706234000, -207931478554800), (126734597589600, 628211674490400), 17, -1526276484532800⟩,
  ⟨(126734597589600, 628211674490400), (22216703458950, -207931478554800), 8, -385665106226400⟩,
  ⟨(22216703458950, -207931478554800), (21689981192880, -207931478554800), 0, -207931478554800⟩,
  ⟨(21689981192880, -207931478554800), (79938637178400, 665798361228000), 15, -533281196448000⟩,
  ⟨(79938637178400, 665798361228000), (62363380879800, 613072592332200), 3, 425982449692800⟩,
  ⟨(62363380879800, 613072592332200), (64668376412640, 656867507456160), 19, -571831644384000⟩,
  ⟨(64668376412640, 656867507456160), (101355552698400, 987052094028000), 9, 74852119742400⟩,
  ⟨(101355552698400, 987052094028000), (102646745586000, 1006419987342000), 15, -533281196448000⟩,
  ⟨(102646745586000, 1006419987342000), (80762243562000, 962650983294000), 2, 801126496170000⟩,
  ⟨(80762243562000, 962650983294000), (88617842192880, 1111907357280720), 19, -571831644384000⟩,
  ⟨(88617842192880, 1111907357280720), (65874474666000, 1020933887173200), 4, 757435988509200⟩,
  ⟨(65874474666000, 1020933887173200), (88165027407600, 1622778811196400), 27, -757676928808800⟩,
  ⟨(88165027407600, 1622778811196400), (70367953055400, 1515996365083200), 6, 1093788646750800⟩,
  ⟨(70367953055400, 1515996365083200), (83211409581300, 1824239321704800), 24, -172834508246400⟩,
  ⟨(83211409581300, 1824239321704800), (44681040003600, 1361874886772400), 12, 825702406729200⟩,
  ⟨(44681040003600, 1361874886772400), (36173170313280, 1310827668630480), 6, 1093788646750800⟩,
  ⟨(36173170313280, 1310827668630480), (45143450679600, 1499203556323200), 21, 551191092051600⟩,
  ⟨(45143450679600, 1499203556323200), (44704464754950, 1494813697076700), 10, 1047769049527200⟩,
  ⟨(44704464754950, 1494813697076700), (33637942938600, 1295616304382400), 18, 690133331487600⟩,
  ⟨(33637942938600, 1295616304382400), (21752259328800, 1224302202723600), 6, 1093788646750800⟩,
  ⟨(21752259328800, 1224302202723600), (24484888668240, 1292617936209600), 25, 680495719503600⟩,
  ⟨(24484888668240, 1292617936209600), (11504899305900, 1162818042586200), 10, 1047769049527200⟩,
  ⟨(11504899305900, 1162818042586200), (9814301537040, 1152674455973040), 6, 1093788646750800⟩,
  ⟨(9814301537040, 1152674455973040), (14824521211500, 1282940167509000), 26, 897502616010000⟩,
  ⟨(14824521211500, 1282940167509000), (2298972025350, 1107582478902900), 14, 1075396870548000⟩,
  ⟨(2298972025350, 1107582478902900), (-8636056228800, 1041972309378000), 6, 1093788646750800⟩,
  ⟨(-8636056228800, 1041972309378000), (-14833273316400, 899436316363200), 23, 1240601602640400⟩,
  ⟨(-14833273316400, 899436316363200), (-22447604579400, 823293003733200), 10, 1047769049527200⟩,
  ⟨(-22447604579400, 823293003733200), (-21055505070600, 853919192926800), 22, 1317140304480000⟩,
  ⟨(-21055505070600, 853919192926800), (-23839704088200, 809372008645200), 16, 1190807274056400⟩,
  ⟨(-23839704088200, 809372008645200), (-30830319169650, 739465857830700), 10, 1047769049527200⟩,
  ⟨(-30830319169650, 739465857830700), (-32294923861200, 736536648447600), 2, 801126496170000⟩,
  ⟨(-32294923861200, 736536648447600), (-33466607614440, 713102973382800), 20, 1382435125671600⟩,
  ⟨(-33466607614440, 713102973382800), (-48388843503000, 563880614497200), 10, 1047769049527200⟩,
  ⟨(-48388843503000, 563880614497200), (-241341866766000, -207931478554800), 4, 757435988509200⟩]

private theorem rows0 : block edges 0 8 = true := by decide +kernel
private theorem rows8 : block edges 8 8 = true := by decide +kernel
private theorem rows16 : block edges 16 8 = true := by decide +kernel
private theorem rows24 : block edges 24 8 = true := by decide +kernel
private theorem rows32 : block edges 32 8 = true := by decide +kernel
private theorem rows40 : block edges 40 8 = true := by decide +kernel
private theorem rows48 : block edges 48 8 = true := by decide +kernel
private theorem rows56 : block edges 56 8 = true := by decide +kernel
private theorem rows64 : block edges 64 8 = true := by decide +kernel
private theorem rows72 : block edges 72 8 = true := by decide +kernel
private theorem rows80 : block edges 80 8 = true := by decide +kernel
private theorem rows88 : block edges 88 8 = true := by decide +kernel
private theorem rows96 : block edges 96 8 = true := by decide +kernel
private theorem rows104 : block edges 104 8 = true := by decide +kernel
private theorem rows112 : block edges 112 8 = true := by decide +kernel
private theorem rows120 : block edges 120 8 = true := by decide +kernel
private theorem rows128 : block edges 128 8 = true := by decide +kernel
private theorem rows136 : block edges 136 8 = true := by decide +kernel
private theorem rows144 : block edges 144 8 = true := by decide +kernel
private theorem rows152 : block edges 152 8 = true := by decide +kernel
private theorem rows160 : block edges 160 8 = true := by decide +kernel
private theorem rows168 : block edges 168 8 = true := by decide +kernel
private theorem rows176 : block edges 176 8 = true := by decide +kernel
private theorem rows184 : block edges 184 8 = true := by decide +kernel
private theorem rows192 : block edges 192 8 = true := by decide +kernel
private theorem rows200 : block edges 200 8 = true := by decide +kernel
private theorem rows208 : block edges 208 8 = true := by decide +kernel
private theorem rows216 : block edges 216 8 = true := by decide +kernel
private theorem rows224 : block edges 224 8 = true := by decide +kernel
private theorem rows232 : block edges 232 8 = true := by decide +kernel
private theorem rows240 : block edges 240 8 = true := by decide +kernel
private theorem rows248 : block edges 248 8 = true := by decide +kernel
private theorem rows256 : block edges 256 8 = true := by decide +kernel
private theorem rows264 : block edges 264 8 = true := by decide +kernel
private theorem rows272 : block edges 272 8 = true := by decide +kernel
private theorem rows280 : block edges 280 8 = true := by decide +kernel
private theorem rows288 : block edges 288 8 = true := by decide +kernel
private theorem rows296 : block edges 296 8 = true := by decide +kernel
private theorem rows304 : block edges 304 8 = true := by decide +kernel
private theorem rows312 : block edges 312 8 = true := by decide +kernel
private theorem rows320 : block edges 320 8 = true := by decide +kernel
private theorem rows328 : block edges 328 8 = true := by decide +kernel
private theorem rows336 : block edges 336 8 = true := by decide +kernel
private theorem rows344 : block edges 344 8 = true := by decide +kernel
private theorem rows352 : block edges 352 8 = true := by decide +kernel
private theorem rows360 : block edges 360 4 = true := by decide +kernel

private theorem range0to16 : block edges 0 16 = true :=
  joinBlocks edges 0 8 8 rows0 rows8
private theorem range24to40 : block edges 24 16 = true :=
  joinBlocks edges 24 8 8 rows24 rows32
private theorem range16to40 : block edges 16 24 = true :=
  joinBlocks edges 16 8 16 rows16 range24to40
private theorem range0to40 : block edges 0 40 = true :=
  joinBlocks edges 0 16 24 range0to16 range16to40
private theorem range48to64 : block edges 48 16 = true :=
  joinBlocks edges 48 8 8 rows48 rows56
private theorem range40to64 : block edges 40 24 = true :=
  joinBlocks edges 40 8 16 rows40 range48to64
private theorem range72to88 : block edges 72 16 = true :=
  joinBlocks edges 72 8 8 rows72 rows80
private theorem range64to88 : block edges 64 24 = true :=
  joinBlocks edges 64 8 16 rows64 range72to88
private theorem range40to88 : block edges 40 48 = true :=
  joinBlocks edges 40 24 24 range40to64 range64to88
private theorem range0to88 : block edges 0 88 = true :=
  joinBlocks edges 0 40 48 range0to40 range40to88
private theorem range96to112 : block edges 96 16 = true :=
  joinBlocks edges 96 8 8 rows96 rows104
private theorem range88to112 : block edges 88 24 = true :=
  joinBlocks edges 88 8 16 rows88 range96to112
private theorem range120to136 : block edges 120 16 = true :=
  joinBlocks edges 120 8 8 rows120 rows128
private theorem range112to136 : block edges 112 24 = true :=
  joinBlocks edges 112 8 16 rows112 range120to136
private theorem range88to136 : block edges 88 48 = true :=
  joinBlocks edges 88 24 24 range88to112 range112to136
private theorem range144to160 : block edges 144 16 = true :=
  joinBlocks edges 144 8 8 rows144 rows152
private theorem range136to160 : block edges 136 24 = true :=
  joinBlocks edges 136 8 16 rows136 range144to160
private theorem range168to184 : block edges 168 16 = true :=
  joinBlocks edges 168 8 8 rows168 rows176
private theorem range160to184 : block edges 160 24 = true :=
  joinBlocks edges 160 8 16 rows160 range168to184
private theorem range136to184 : block edges 136 48 = true :=
  joinBlocks edges 136 24 24 range136to160 range160to184
private theorem range88to184 : block edges 88 96 = true :=
  joinBlocks edges 88 48 48 range88to136 range136to184
private theorem range0to184 : block edges 0 184 = true :=
  joinBlocks edges 0 88 96 range0to88 range88to184
private theorem range184to200 : block edges 184 16 = true :=
  joinBlocks edges 184 8 8 rows184 rows192
private theorem range208to224 : block edges 208 16 = true :=
  joinBlocks edges 208 8 8 rows208 rows216
private theorem range200to224 : block edges 200 24 = true :=
  joinBlocks edges 200 8 16 rows200 range208to224
private theorem range184to224 : block edges 184 40 = true :=
  joinBlocks edges 184 16 24 range184to200 range200to224
private theorem range232to248 : block edges 232 16 = true :=
  joinBlocks edges 232 8 8 rows232 rows240
private theorem range224to248 : block edges 224 24 = true :=
  joinBlocks edges 224 8 16 rows224 range232to248
private theorem range256to272 : block edges 256 16 = true :=
  joinBlocks edges 256 8 8 rows256 rows264
private theorem range248to272 : block edges 248 24 = true :=
  joinBlocks edges 248 8 16 rows248 range256to272
private theorem range224to272 : block edges 224 48 = true :=
  joinBlocks edges 224 24 24 range224to248 range248to272
private theorem range184to272 : block edges 184 88 = true :=
  joinBlocks edges 184 40 48 range184to224 range224to272
private theorem range280to296 : block edges 280 16 = true :=
  joinBlocks edges 280 8 8 rows280 rows288
private theorem range272to296 : block edges 272 24 = true :=
  joinBlocks edges 272 8 16 rows272 range280to296
private theorem range304to320 : block edges 304 16 = true :=
  joinBlocks edges 304 8 8 rows304 rows312
private theorem range296to320 : block edges 296 24 = true :=
  joinBlocks edges 296 8 16 rows296 range304to320
private theorem range272to320 : block edges 272 48 = true :=
  joinBlocks edges 272 24 24 range272to296 range296to320
private theorem range328to344 : block edges 328 16 = true :=
  joinBlocks edges 328 8 8 rows328 rows336
private theorem range320to344 : block edges 320 24 = true :=
  joinBlocks edges 320 8 16 rows320 range328to344
private theorem range352to364 : block edges 352 12 = true :=
  joinBlocks edges 352 8 4 rows352 rows360
private theorem range344to364 : block edges 344 20 = true :=
  joinBlocks edges 344 8 12 rows344 range352to364
private theorem range320to364 : block edges 320 44 = true :=
  joinBlocks edges 320 24 20 range320to344 range344to364
private theorem range272to364 : block edges 272 92 = true :=
  joinBlocks edges 272 48 44 range272to320 range320to364
private theorem range184to364 : block edges 184 180 = true :=
  joinBlocks edges 184 88 92 range184to272 range272to364
private theorem range0to364 : block edges 0 364 = true :=
  joinBlocks edges 0 184 180 range0to184 range184to364

private theorem drawing : RealDrawing 28 364 lines edges := by
  have size_eq : edges.size = 364 := by decide
  apply realize (by decide) (by decide) size_eq (by decide) (by decide +kernel)
  rw [size_eq]
  simpa only [block, Nat.zero_add] using range0to364

theorem maximum : IsGreatest (possible 28) 364 :=
  greatest_of_witness (attainable drawing) (by decide)

end N28

namespace N30

private def lines : List (ℤ × ℤ) :=
  [(0, -12232378383825600), (1, 34328451066109200), (2, 393616136113200), (3, 45284488369520400), (4, -9353623684204800), (5, 37649732782662000), (6, -41944573936465200), (7, 26085803103360000), (8, 18141278604649200), (9, 15581609175132000), (10, 33108008135202000), (11, 38101576157845200), (12, -15472141965680400), (13, -39105413759412000), (14, -36622604285467200), (15, -11102769945867600), (16, -3612417911902800), (17, -26761239076572000), (18, 23800966242253200), (19, -12090303920494800), (20, 7448428421834400), (21, -40943065424461200), (22, 31656985337577600), (23, 2983563729946800), (24, 42182141071870800), (25, 33860304063986400), (26, 27476269572351600), (27, -29868244553347200), (28, 19741363134292800), (29, -43949920050036000)]

private def edges : Array Edge := #[
  ⟨(-46560829449934800, -12232378383825600), (-19172288917782000, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-19172288917782000, -12232378383825600), (-44890872233407200, -89388128330701200), 3, 45284488369520400⟩,
  ⟨(-44890872233407200, -89388128330701200), (-12418705548849600, -24443794961586000), 2, 393616136113200⟩,
  ⟨(-12418705548849600, -24443794961586000), (-47003356466866800, -197367049551672000), 5, 37649732782662000⟩,
  ⟨(-47003356466866800, -197367049551672000), (-11813142262521600, -56606192734291200), 4, -9353623684204800⟩,
  ⟨(-11813142262521600, -56606192734291200), (-68030377039825200, -450126836175416400), 7, 26085803103360000⟩,
  ⟨(-68030377039825200, -450126836175416400), (-30042926270557200, -222202131559808400), 6, -41944573936465200⟩,
  ⟨(-30042926270557200, -222202131559808400), (-7483364765276400, -41725639517562000), 8, 18141278604649200⟩,
  ⟨(-7483364765276400, -41725639517562000), (-17526398960070000, -142155981465498000), 10, 33108008135202000⟩,
  ⟨(-17526398960070000, -142155981465498000), (-19175394370532400, -156996940159659600), 9, 15581609175132000⟩,
  ⟨(-19175394370532400, -156996940159659600), (-16009230018862080, -137999954049637680), 6, -41944573936465200⟩,
  ⟨(-16009230018862080, -137999954049637680), (-11259983491356600, -85758242247077400), 11, 38101576157845200⟩,
  ⟨(-11259983491356600, -85758242247077400), (-4987046571867360, -29301809971674240), 9, 15581609175132000⟩,
  ⟨(-4987046571867360, -29301809971674240), (-6779314263150000, -36470880736804800), 4, -9353623684204800⟩,
  ⟨(-6779314263150000, -36470880736804800), (-6653432517732000, -35086181537206800), 11, 38101576157845200⟩,
  ⟨(-6653432517732000, -35086181537206800), (-6873725572213500, -36848525973058800), 8, 18141278604649200⟩,
  ⟨(-6873725572213500, -36848525973058800), (-7076938636567800, -37661378230476000), 4, -9353623684204800⟩,
  ⟨(-7076938636567800, -37661378230476000), (-4993568022643200, -16827672091230000), 10, 33108008135202000⟩,
  ⟨(-4993568022643200, -16827672091230000), (-4575814049242800, -12232378383825600), 11, 38101576157845200⟩,
  ⟨(-4575814049242800, -12232378383825600), (-4534038651902760, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-4534038651902760, -12232378383825600), (-4089298999886100, -7784981863659000), 10, 33108008135202000⟩,
  ⟨(-4089298999886100, -7784981863659000), (-2957943744756000, -5522271353398800), 2, 393616136113200⟩,
  ⟨(-2957943744756000, -5522271353398800), (-3796707123559350, -12232378383825600), 8, 18141278604649200⟩,
  ⟨(-3796707123559350, -12232378383825600), (-3090443062106400, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-3090443062106400, -12232378383825600), (-2169713291288400, -3945810446463600), 9, 15581609175132000⟩,
  ⟨(-2169713291288400, -3945810446463600), (-1899478406170800, -3405340676228400), 2, 393616136113200⟩,
  ⟨(-1899478406170800, -3405340676228400), (-1773368793115920, -378709962911280), 24, 42182141071870800⟩,
  ⟨(-1773368793115920, -378709962911280), (-1236567397111200, 4452502601131200), 9, 15581609175132000⟩,
  ⟨(-1236567397111200, 4452502601131200), (-965407623780600, 10418017614404400), 22, 31656985337577600⟩,
  ⟨(-965407623780600, 10418017614404400), (-1502553904201350, 6120847371038400), 8, 18141278604649200⟩,
  ⟨(-1502553904201350, 6120847371038400), (-946843409912400, 19457899233973200), 24, 42182141071870800⟩,
  ⟨(-946843409912400, 19457899233973200), (-431916720034800, 23062386063116400), 7, 26085803103360000⟩,
  ⟨(-431916720034800, 23062386063116400), (-50153061918960, 32606477516012400), 25, 33860304063986400⟩,
  ⟨(-50153061918960, 32606477516012400), (120918566468700, 34317193799889000), 10, 33108008135202000⟩,
  ⟨(120918566468700, 34317193799889000), (127212653739600, 34455663719848800), 22, 31656985337577600⟩,
  ⟨(127212653739600, 34455663719848800), (135604770100800, 34464055836210000), 1, 34328451066109200⟩,
  ⟨(135604770100800, 34464055836210000), (351983660178150, 36627844736983500), 10, 33108008135202000⟩,
  ⟨(351983660178150, 36627844736983500), (274087259750304, 34602538325859504), 26, 27476269572351600⟩,
  ⟨(274087259750304, 34602538325859504), (540262515993200, 34868713582102400), 1, 34328451066109200⟩,
  ⟨(540262515993200, 34868713582102400), (405960310796040, 31108251836581920), 28, 19741363134292800⟩,
  ⟨(405960310796040, 31108251836581920), (619263813168000, 34947714879277200), 18, 23800966242253200⟩,
  ⟨(619263813168000, 34947714879277200), (1373774660458200, 35702225726567400), 1, 34328451066109200⟩,
  ⟨(1373774660458200, 35702225726567400), (1433644206271200, 36121312547258400), 7, 26085803103360000⟩,
  ⟨(1433644206271200, 36121312547258400), (1488288230629200, 37214193034418400), 20, 7448428421834400⟩,
  ⟨(1488288230629200, 37214193034418400), (1925898280706400, 47279224186194000), 23, 2983563729946800⟩,
  ⟨(1925898280706400, 47279224186194000), (2013420290721840, 47716834236271200), 5, 37649732782662000⟩,
  ⟨(2013420290721840, 47716834236271200), (2225650585158000, 51961440124994400), 20, 7448428421834400⟩,
  ⟨(2225650585158000, 51961440124994400), (3131363871786150, 54678579984878850), 3, 45284488369520400⟩,
  ⟨(3131363871786150, 54678579984878850), (3704485452267600, 70152862657878000), 27, -29868244553347200⟩,
  ⟨(3704485452267600, 70152862657878000), (4055680430802000, 73664812443222000), 10, 33108008135202000⟩,
  ⟨(4055680430802000, 73664812443222000), (4558416455993400, 88244157173772600), 29, -43949920050036000⟩,
  ⟨(4558416455993400, 88244157173772600), (6273985009792500, 107115411265562700), 11, 38101576157845200⟩,
  ⟨(6273985009792500, 107115411265562700), (5022034672855200, 83328354863754000), 19, -12090303920494800⟩,
  ⟨(5022034672855200, 83328354863754000), (6120071007850800, 94308718213710000), 10, 33108008135202000⟩,
  ⟨(6120071007850800, 94308718213710000), (7466129502511680, 115845654128284080), 16, -3612417911902800⟩,
  ⟨(7466129502511680, 115845654128284080), (6731915778151200, 100427165916714000), 21, -40943065424461200⟩,
  ⟨(6731915778151200, 100427165916714000), (8552749601682000, 118635504152022000), 10, 33108008135202000⟩,
  ⟨(8552749601682000, 118635504152022000), (7829234565352200, 106335748534415400), 17, -26761239076572000⟩,
  ⟨(7829234565352200, 106335748534415400), (4875250272852960, 62025984146926800), 15, -11102769945867600⟩,
  ⟨(4875250272852960, 62025984146926800), (3817377793429200, 56736621749808000), 5, 37649732782662000⟩,
  ⟨(3817377793429200, 56736621749808000), (4698938192949000, 59381302948367400), 3, 45284488369520400⟩,
  ⟨(4698938192949000, 59381302948367400), (4648571631153450, 58625804521434150), 15, -11102769945867600⟩,
  ⟨(4648571631153450, 58625804521434150), (3299802335029200, 49184419448564400), 7, 26085803103360000⟩,
  ⟨(3299802335029200, 49184419448564400), (3102884779856400, 46033738565799600), 16, -3612417911902800⟩,
  ⟨(3102884779856400, 46033738565799600), (2976576461258400, 42370797326457600), 29, -43949920050036000⟩,
  ⟨(2976576461258400, 42370797326457600), (2767191309562680, 40486330961196120), 9, 15581609175132000⟩,
  ⟨(2767191309562680, 40486330961196120), (2748325684104000, 40127884077481200), 19, -12090303920494800⟩,
  ⟨(2748325684104000, 40127884077481200), (2719212064569000, 39894975121201200), 8, 18141278604649200⟩,
  ⟨(2719212064569000, 39894975121201200), (2529391265200800, 36857842331310000), 16, -3612417911902800⟩,
  ⟨(2529391265200800, 36857842331310000), (2578819721478000, 36907270787587200), 1, 34328451066109200⟩,
  ⟨(2578819721478000, 36907270787587200), (2222242579106550, 30132305082529650), 19, -12090303920494800⟩,
  ⟨(2222242579106550, 30132305082529650), (1563789550623300, 12354073313481900), 27, -29868244553347200⟩,
  ⟨(1563789550623300, 12354073313481900), (884337390921600, 2162290917956400), 15, -11102769945867600⟩,
  ⟨(884337390921600, 2162290917956400), (734348238624000, 1862312613361200), 2, 393616136113200⟩,
  ⟨(734348238624000, 1862312613361200), (246883493656800, -7399517541015600), 19, -12090303920494800⟩,
  ⟨(246883493656800, -7399517541015600), (159013296514800, -8717570498145600), 15, -11102769945867600⟩,
  ⟨(159013296514800, -8717570498145600), (-478433814358500, -11267358941638800), 4, -9353623684204800⟩,
  ⟨(-478433814358500, -11267358941638800), (-538747529495175, -12232378383825600), 16, -3612417911902800⟩,
  ⟨(-538747529495175, -12232378383825600), (-661562700598800, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-661562700598800, -12232378383825600), (-942283091692800, -18688947378987600), 23, 2983563729946800⟩,
  ⟨(-942283091692800, -18688947378987600), (-1946148420516300, -34750792640163600), 16, -3612417911902800⟩,
  ⟨(-1946148420516300, -34750792640163600), (-1536616839057300, -23283908359311600), 28, 19741363134292800⟩,
  ⟨(-1536616839057300, -23283908359311600), (-2765211583434300, -47855803246851600), 20, 7448428421834400⟩,
  ⟨(-2765211583434300, -47855803246851600), (-2964931013444400, -51051314127013200), 16, -3612417911902800⟩,
  ⟨(-2964931013444400, -51051314127013200), (-3067743681288000, -52285066141136400), 12, -15472141965680400⟩,
  ⟨(-3067743681288000, -52285066141136400), (-1674086057116200, -16049967912669600), 26, 27476269572351600⟩,
  ⟨(-1674086057116200, -16049967912669600), (-2057806083247200, -17584848017193600), 4, -9353623684204800⟩,
  ⟨(-2057806083247200, -17584848017193600), (-3794803540743600, -61009784454603600), 25, 33860304063986400⟩,
  ⟨(-3794803540743600, -61009784454603600), (-4412071995130800, -68417005907250000), 12, -15472141965680400⟩,
  ⟨(-4412071995130800, -68417005907250000), (-4600097454627675, -69545158664231250), 6, -41944573936465200⟩,
  ⟨(-4600097454627675, -69545158664231250), (-1994971078245600, -12232378383825600), 22, 31656985337577600⟩,
  ⟨(-1994971078245600, -12232378383825600), (-1843707297912480, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-1843707297912480, -12232378383825600), (-1455073388168400, -2516530640223600), 25, 33860304063986400⟩,
  ⟨(-1455073388168400, -2516530640223600), (-1128443893176600, -1863271650240000), 2, 393616136113200⟩,
  ⟨(-1128443893176600, -1863271650240000), (-1527255690622200, -12232378383825600), 26, 27476269572351600⟩,
  ⟨(-1527255690622200, -12232378383825600), (-1141919339932800, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-1141919339932800, -12232378383825600), (-1212291117437400, -14202788153954400), 28, 19741363134292800⟩,
  ⟨(-1212291117437400, -14202788153954400), (-1050128256627450, -13554136710714600), 4, -9353623684204800⟩,
  ⟨(-1050128256627450, -13554136710714600), (-984040340283000, -12232378383825600), 20, 7448428421834400⟩,
  ⟨(-984040340283000, -12232378383825600), (-719688674905200, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-719688674905200, -12232378383825600), (-649325653376400, -11950926297710400), 4, -9353623684204800⟩,
  ⟨(-649325653376400, -11950926297710400), (-123330837801600, 146954460510000), 23, 2983563729946800⟩,
  ⟨(-123330837801600, 146954460510000), (286145289144000, 965906714401200), 2, 393616136113200⟩,
  ⟨(286145289144000, 965906714401200), (2386893331040400, 34577875384743600), 16, -3612417911902800⟩,
  ⟨(2386893331040400, 34577875384743600), (2469103677671400, 36797554743780600), 27, -29868244553347200⟩,
  ⟨(2469103677671400, 36797554743780600), (2343355236372150, 36671806302481350), 1, 34328451066109200⟩,
  ⟨(2343355236372150, 36671806302481350), (2524991873804400, 38306536039371600), 9, 15581609175132000⟩,
  ⟨(2524991873804400, 38306536039371600), (2526817008315600, 38355814671174000), 27, -29868244553347200⟩,
  ⟨(2526817008315600, 38355814671174000), (2559669429517200, 38618634040786800), 8, 18141278604649200⟩,
  ⟨(2559669429517200, 38618634040786800), (2742003869576400, 40259644001319600), 9, 15581609175132000⟩,
  ⟨(2742003869576400, 40259644001319600), (2825962002864000, 41602974133921200), 16, -3612417911902800⟩,
  ⟨(2825962002864000, 41602974133921200), (3181342251987900, 48355198867275300), 19, -12090303920494800⟩,
  ⟨(3181342251987900, 48355198867275300), (3183441961518000, 48369896833986000), 7, 26085803103360000⟩,
  ⟨(3183441961518000, 48369896833986000), (3185961612954120, 48442966725633480), 29, -43949920050036000⟩,
  ⟨(3185961612954120, 48442966725633480), (3552859764511200, 55414031605218000), 19, -12090303920494800⟩,
  ⟨(3552859764511200, 55414031605218000), (3751104608596800, 56405255825646000), 5, 37649732782662000⟩,
  ⟨(3751104608596800, 56405255825646000), (3761300483186400, 56568389819079600), 16, -3612417911902800⟩,
  ⟨(3761300483186400, 56568389819079600), (3432092631521400, 55580766264084600), 3, 45284488369520400⟩,
  ⟨(3432092631521400, 55580766264084600), (3399985534695750, 54649660456140750), 29, -43949920050036000⟩,
  ⟨(3399985534695750, 54649660456140750), (3068998969818600, 52994727631755000), 5, 37649732782662000⟩,
  ⟨(3068998969818600, 52994727631755000), (2797702382835360, 45669719783207520), 27, -29868244553347200⟩,
  ⟨(2797702382835360, 45669719783207520), (1443889960838325, 36193032829228275), 7, 26085803103360000⟩,
  ⟨(1443889960838325, 36193032829228275), (1424767606189200, 35753218672298400), 23, 2983563729946800⟩,
  ⟨(1424767606189200, 35753218672298400), (1414738033909200, 35743189100018400), 1, 34328451066109200⟩,
  ⟨(1414738033909200, 35743189100018400), (891070848567900, 25269845393192400), 20, 7448428421834400⟩,
  ⟨(891070848567900, 25269845393192400), (1010514324980160, 26225393204490480), 8, 18141278604649200⟩,
  ⟨(1010514324980160, 26225393204490480), (899860388941800, 23680352675608200), 23, 2983563729946800⟩,
  ⟨(899860388941800, 23680352675608200), (739380068481600, 22236029791466400), 9, 15581609175132000⟩,
  ⟨(739380068481600, 22236029791466400), (-391934015873400, -390251895633600), 20, 7448428421834400⟩,
  ⟨(-391934015873400, -390251895633600), (-744144115314600, -1094672094516000), 2, 393616136113200⟩,
  ⟨(-744144115314600, -1094672094516000), (-218934418903200, 13611199405003200), 28, 19741363134292800⟩,
  ⟨(-218934418903200, 13611199405003200), (-699685905718800, 9284436023662800), 9, 15581609175132000⟩,
  ⟨(-699685905718800, 9284436023662800), (-518610609316800, 13992393730114800), 26, 27476269572351600⟩,
  ⟨(-518610609316800, 13992393730114800), (-80004226482180, 17501244792791760), 8, 18141278604649200⟩,
  ⟨(-80004226482180, 17501244792791760), (302116189003200, 28200616426382400), 28, 19741363134292800⟩,
  ⟨(302116189003200, 28200616426382400), (207712441918800, 27539790196791600), 7, 26085803103360000⟩,
  ⟨(207712441918800, 27539790196791600), (-459412916262300, 15531533749531800), 18, 23800966242253200⟩,
  ⟨(-459412916262300, 15531533749531800), (-73182445736400, 25573525983205200), 26, 27476269572351600⟩,
  ⟨(-73182445736400, 25573525983205200), (-371412148947840, 23485918060725120), 7, 26085803103360000⟩,
  ⟨(-371412148947840, 23485918060725120), (-734439575469600, 15499314677246400), 22, 31656985337577600⟩,
  ⟨(-734439575469600, 15499314677246400), (-924648556431600, 10744090153196400), 25, 33860304063986400⟩,
  ⟨(-924648556431600, 10744090153196400), (-565968763760400, 13613528494566000), 8, 18141278604649200⟩,
  ⟨(-565968763760400, 13613528494566000), (-913261896346800, 7362252108010800), 18, 23800966242253200⟩,
  ⟨(-913261896346800, 7362252108010800), (-1142418430553400, 5299843300151400), 9, 15581609175132000⟩,
  ⟨(-1142418430553400, 5299843300151400), (-1437048260247600, -2065902442203600), 25, 33860304063986400⟩,
  ⟨(-1437048260247600, -2065902442203600), (-1462959381633750, -2532302627154300), 18, 23800966242253200⟩,
  ⟨(-1462959381633750, -2532302627154300), (-1563168460073220, -2732720784033240), 2, 393616136113200⟩,
  ⟨(-1563168460073220, -2732720784033240), (-1964004773831100, -11551119686706600), 22, 31656985337577600⟩,
  ⟨(-1964004773831100, -11551119686706600), (-2001852479226600, -12232378383825600), 18, 23800966242253200⟩,
  ⟨(-2001852479226600, -12232378383825600), (-2267271643987350, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-2267271643987350, -12232378383825600), (-2576788237803780, -19660776635419920), 24, 42182141071870800⟩,
  ⟨(-2576788237803780, -19660776635419920), (-2368184994747000, -18826363663192800), 4, -9353623684204800⟩,
  ⟨(-2368184994747000, -18826363663192800), (-3063529138269600, -31342558246599600), 18, 23800966242253200⟩,
  ⟨(-3063529138269600, -31342558246599600), (-4673706389352000, -69986812272577200), 24, 42182141071870800⟩,
  ⟨(-4673706389352000, -69986812272577200), (-5478795014893200, -74817344025824400), 6, -41944573936465200⟩,
  ⟨(-5478795014893200, -74817344025824400), (-6545518034655600, -94018358381547600), 18, 23800966242253200⟩,
  ⟨(-6545518034655600, -94018358381547600), (-4712912730325800, -72027094729590000), 12, -15472141965680400⟩,
  ⟨(-4712912730325800, -72027094729590000), (-5262577867146600, -84119727739647600), 22, 31656985337577600⟩,
  ⟨(-5262577867146600, -84119727739647600), (-5724319872971700, -95201535879450000), 24, 42182141071870800⟩,
  ⟨(-5724319872971700, -95201535879450000), (-4163635775098800, -70230590313483600), 16, -3612417911902800⟩,
  ⟨(-4163635775098800, -70230590313483600), (-3989730421076400, -65882956462923600), 25, 33860304063986400⟩,
  ⟨(-3989730421076400, -65882956462923600), (-3833215602456240, -64943867551202640), 6, -41944573936465200⟩,
  ⟨(-3833215602456240, -64943867551202640), (-3108868748425440, -53354317886709840), 16, -3612417911902800⟩,
  ⟨(-3108868748425440, -53354317886709840), (-3337973525086200, -59311042079889600), 26, 27476269572351600⟩,
  ⟨(-3337973525086200, -59311042079889600), (-2865071298439350, -49852997546952600), 20, 7448428421834400⟩,
  ⟨(-2865071298439350, -49852997546952600), (-2200844068748325, -41882270790660300), 12, -15472141965680400⟩,
  ⟨(-2200844068748325, -41882270790660300), (-2372625621550800, -46692154269129600), 28, 19741363134292800⟩,
  ⟨(-2372625621550800, -46692154269129600), (-1760791709476800, -37514645588019600), 15, -11102769945867600⟩,
  ⟨(-1760791709476800, -37514645588019600), (-1677791426875200, -35605639088182800), 23, 2983563729946800⟩,
  ⟨(-1677791426875200, -35605639088182800), (-1456457339937600, -32949630044931600), 12, -15472141965680400⟩,
  ⟨(-1456457339937600, -32949630044931600), (-75307229197200, -12232378383825600), 15, -11102769945867600⟩,
  ⟨(-75307229197200, -12232378383825600), (-7477603333200, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-7477603333200, -12232378383825600), (182445349086000, -8623842287860800), 19, -12090303920494800⟩,
  ⟨(182445349086000, -8623842287860800), (764814785184450, -6294364543467000), 4, -9353623684204800⟩,
  ⟨(764814785184450, -6294364543467000), (959740172511120, -3955259895546960), 12, -15472141965680400⟩,
  ⟨(959740172511120, -3955259895546960), (1210474427578416, 2814564991270032), 27, -29868244553347200⟩,
  ⟨(1210474427578416, 2814564991270032), (1586575810179360, 3566767756471920), 2, 393616136113200⟩,
  ⟨(1586575810179360, 3566767756471920), (1675163416726800, 4629819035041200), 12, -15472141965680400⟩,
  ⟨(1675163416726800, 4629819035041200), (2346225007440600, 24090605165741400), 29, -43949920050036000⟩,
  ⟨(2346225007440600, 24090605165741400), (3245087215141200, 37573538281250400), 15, -11102769945867600⟩,
  ⟨(3245087215141200, 37573538281250400), (2795656111290900, 37124107177400100), 1, 34328451066109200⟩,
  ⟨(2795656111290900, 37124107177400100), (2956723745461200, 41795068568338800), 29, -43949920050036000⟩,
  ⟨(2956723745461200, 41795068568338800), (4177721221502400, 51563048376668400), 8, 18141278604649200⟩,
  ⟨(4177721221502400, 51563048376668400), (4447396520166600, 55608177856631400), 15, -11102769945867600⟩,
  ⟨(4447396520166600, 55608177856631400), (4710389549966100, 57975115124826900), 9, 15581609175132000⟩,
  ⟨(4710389549966100, 57975115124826900), (4787776323415800, 59600237367270600), 21, -40943065424461200⟩,
  ⟨(4787776323415800, 59600237367270600), (4799671316540100, 59683502319140700), 7, 26085803103360000⟩,
  ⟨(4799671316540100, 59683502319140700), (4790419655221200, 59655747335184000), 3, 45284488369520400⟩,
  ⟨(4790419655221200, 59655747335184000), (4912049887945200, 62209982222388000), 21, -40943065424461200⟩,
  ⟨(4912049887945200, 62209982222388000), (5367580988269500, 64487637724009500), 5, 37649732782662000⟩,
  ⟨(5367580988269500, 64487637724009500), (5292856031463000, 63217313458299000), 17, -26761239076572000⟩,
  ⟨(5292856031463000, 63217313458299000), (10351250380270800, 108742862597569200), 9, 15581609175132000⟩,
  ⟨(10351250380270800, 108742862597569200), (8403355142582400, 85368119745308400), 12, -15472141965680400⟩,
  ⟨(8403355142582400, 85368119745308400), (7944524498710800, 81697474594335600), 8, 18141278604649200⟩,
  ⟨(7944524498710800, 81697474594335600), (8311589013808080, 84266926200016560), 7, 26085803103360000⟩,
  ⟨(8311589013808080, 84266926200016560), (7588839249763200, 75593929031478000), 12, -15472141965680400⟩,
  ⟨(7588839249763200, 75593929031478000), (8252481896458800, 78912142264956000), 5, 37649732782662000⟩,
  ⟨(8252481896458800, 78912142264956000), (7446099332271600, 67622786366335200), 14, -36622604285467200⟩,
  ⟨(7446099332271600, 67622786366335200), (8438990212893240, 70601459008200120), 3, 45284488369520400⟩,
  ⟨(8438990212893240, 70601459008200120), (6119488735460100, 40447939801569300), 13, -39105413759412000⟩,
  ⟨(6119488735460100, 40447939801569300), (14560691583438000, 48889142649547200), 1, 34328451066109200⟩,
  ⟨(14560691583438000, 48889142649547200), (4873619910159000, 10140855956431200), 4, -9353623684204800⟩,
  ⟨(4873619910159000, 10140855956431200), (3590820899593200, 7575257935299600), 2, 393616136113200⟩,
  ⟨(3590820899593200, 7575257935299600), (3305754452800800, 3869394126998400), 13, -39105413759412000⟩,
  ⟨(3305754452800800, 3869394126998400), (2726898060126240, 1553968556300160), 4, -9353623684204800⟩,
  ⟨(2726898060126240, 1553968556300160), (1742158992974400, -12232378383825600), 14, -36622604285467200⟩,
  ⟨(1742158992974400, -12232378383825600), (1367175573363600, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(1367175573363600, -12232378383825600), (617208734142000, -27981682007479200), 21, -40943065424461200⟩,
  ⟨(617208734142000, -27981682007479200), (488487717637920, -29783776238536320), 14, -36622604285467200⟩,
  ⟨(488487717637920, -29783776238536320), (375856828196850, -33050072032327350), 29, -43949920050036000⟩,
  ⟨(375856828196850, -33050072032327350), (229706458131150, -36119229803707050), 21, -40943065424461200⟩,
  ⟨(229706458131150, -36119229803707050), (-405594311007600, -44378139802510800), 13, -39105413759412000⟩,
  ⟨(-405594311007600, -44378139802510800), (-575063303958000, -45394953760213200), 6, -41944573936465200⟩,
  ⟨(-575063303958000, -45394953760213200), (-659797800433200, -47682785165043600), 27, -29868244553347200⟩,
  ⟨(-659797800433200, -47682785165043600), (-2482809473944800, -71381936920694400), 13, -39105413759412000⟩,
  ⟨(-2482809473944800, -71381936920694400), (-3287121736298400, -82642308593644800), 14, -36622604285467200⟩,
  ⟨(-3287121736298400, -82642308593644800), (-4227509291896800, -98628897038817600), 17, -26761239076572000⟩,
  ⟨(-4227509291896800, -98628897038817600), (-4025997672840000, -92986571705227200), 28, 19741363134292800⟩,
  ⟨(-4025997672840000, -92986571705227200), (-4400685335046000, -98232198976111200), 14, -36622604285467200⟩,
  ⟨(-4400685335046000, -98232198976111200), (-4957467134419800, -111038180361708600), 23, 2983563729946800⟩,
  ⟨(-4957467134419800, -111038180361708600), (-6026389849880400, -129209866524538800), 17, -26761239076572000⟩,
  ⟨(-6026389849880400, -129209866524538800), (-5652367641835200, -119485289115363600), 26, 27476269572351600⟩,
  ⟨(-5652367641835200, -119485289115363600), (-7335467578038600, -151464187903228200), 19, -12090303920494800⟩,
  ⟨(-7335467578038600, -151464187903228200), (-7577692892569800, -155582018250258600), 17, -26761239076572000⟩,
  ⟨(-7577692892569800, -155582018250258600), (-7658434664080200, -157600562538018600), 25, 33860304063986400⟩,
  ⟨(-7658434664080200, -157600562538018600), (-10854488998473120, -218325594891484080), 19, -12090303920494800⟩,
  ⟨(-10854488998473120, -218325594891484080), (-9849054306920400, -194195162294218800), 24, 42182141071870800⟩,
  ⟨(-9849054306920400, -194195162294218800), (-11403222499468800, -220616021567541600), 17, -26761239076572000⟩,
  ⟨(-11403222499468800, -220616021567541600), (-8683428162509100, -166220134828347600), 20, 7448428421834400⟩,
  ⟨(-8683428162509100, -166220134828347600), (-7880474535733800, -146949247785740400), 24, 42182141071870800⟩,
  ⟨(-7880474535733800, -146949247785740400), (-6407537122677600, -126328124002953600), 14, -36622604285467200⟩,
  ⟨(-6407537122677600, -126328124002953600), (-6080476485283200, -118151608068093600), 25, 33860304063986400⟩,
  ⟨(-6080476485283200, -118151608068093600), (-5121667948597200, -105687097091175600), 13, -39105413759412000⟩,
  ⟨(-5121667948597200, -105687097091175600), (-5341572821484900, -111404623786255800), 26, 27476269572351600⟩,
  ⟨(-5341572821484900, -111404623786255800), (-4906460072994480, -105313045307389920), 14, -36622604285467200⟩,
  ⟨(-4906460072994480, -105313045307389920), (-4502518306486200, -97638151743732600), 19, -12090303920494800⟩,
  ⟨(-4502518306486200, -97638151743732600), (-4208897748935880, -93821084495578440), 13, -39105413759412000⟩,
  ⟨(-4208897748935880, -93821084495578440), (-3768466912610400, -83691175260092400), 23, 2983563729946800⟩,
  ⟨(-3768466912610400, -83691175260092400), (-3536851894976400, -79290489925046400), 19, -12090303920494800⟩,
  ⟨(-3536851894976400, -79290489925046400), (-3923118459580320, -90105953733956160), 28, 19741363134292800⟩,
  ⟨(-3923118459580320, -90105953733956160), (-3086043670710000, -79223981478642000), 13, -39105413759412000⟩,
  ⟨(-3086043670710000, -79223981478642000), (-1380303169081200, -50226392950952400), 17, -26761239076572000⟩,
  ⟨(-1380303169081200, -50226392950952400), (-665246206374750, -45936051174713700), 6, -41944573936465200⟩,
  ⟨(-665246206374750, -45936051174713700), (-519566133240000, -43896530150827200), 14, -36622604285467200⟩,
  ⟨(-519566133240000, -43896530150827200), (310700547677520, -21479329766054160), 27, -29868244553347200⟩,
  ⟨(310700547677520, -21479329766054160), (854638864279200, -12232378383825600), 17, -26761239076572000⟩,
  ⟨(854638864279200, -12232378383825600), (1093708333317600, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(1093708333317600, -12232378383825600), (1383851854633248, -3818216265671808), 29, -43949920050036000⟩,
  ⟨(1383851854633248, -3818216265671808), (1858202455309200, -1920813862968000), 4, -9353623684204800⟩,
  ⟨(1858202455309200, -1920813862968000), (2175614818977600, 4744845774068400), 21, -40943065424461200⟩,
  ⟨(2175614818977600, 4744845774068400), (3084685035131700, 6562986206376600), 2, 393616136113200⟩,
  ⟨(3084685035131700, 6562986206376600), (5457773488582800, 39786224554692000), 14, -36622604285467200⟩,
  ⟨(5457773488582800, 39786224554692000), (4527326639253600, 38855777705362800), 1, 34328451066109200⟩,
  ⟨(4527326639253600, 38855777705362800), (6750736703911200, 65536698481254000), 12, -15472141965680400⟩,
  ⟨(6750736703911200, 65536698481254000), (5428641952974240, 61570414228443120), 3, 45284488369520400⟩,
  ⟨(5428641952974240, 61570414228443120), (6502818059337600, 70163823079350000), 8, 18141278604649200⟩,
  ⟨(6502818059337600, 70163823079350000), (5781964839651000, 66559556980917000), 5, 37649732782662000⟩,
  ⟨(5781964839651000, 66559556980917000), (5252096964114000, 62850481852158000), 7, 26085803103360000⟩,
  ⟨(5252096964114000, 62850481852158000), (4950479865731400, 60135927966714600), 9, 15581609175132000⟩,
  ⟨(4950479865731400, 60135927966714600), (5146123389006600, 60722858536540200), 3, 45284488369520400⟩,
  ⟨(5146123389006600, 60722858536540200), (4989168631246800, 58054627654623600), 17, -26761239076572000⟩,
  ⟨(4989168631246800, 58054627654623600), (4544949540700800, 54500874930255600), 8, 18141278604649200⟩,
  ⟨(4544949540700800, 54500874930255600), (3763575824528520, 38092026890637720), 21, -40943065424461200⟩,
  ⟨(3763575824528520, 38092026890637720), (3818105633917575, 38146556700026775), 1, 34328451066109200⟩,
  ⟨(3818105633917575, 38146556700026775), (3545456586972300, 33511522901957100), 17, -26761239076572000⟩,
  ⟨(3545456586972300, 33511522901957100), (2830102606531200, 18489089312694000), 21, -40943065424461200⟩,
  ⟨(2830102606531200, 18489089312694000), (2257819422178320, 11621691100459440), 12, -15472141965680400⟩,
  ⟨(2257819422178320, 11621691100459440), (1810323680845680, 4014263497804560), 17, -26761239076572000⟩,
  ⟨(1810323680845680, 4014263497804560), (1642353192079600, 3678322520272400), 2, 393616136113200⟩,
  ⟨(1642353192079600, 3678322520272400), (1432390081122000, -2410607697498000), 29, -43949920050036000⟩,
  ⟨(1432390081122000, -2410607697498000), (1339047337874400, -3997434332707200), 17, -26761239076572000⟩,
  ⟨(1339047337874400, -3997434332707200), (891940037788800, -5785863533049600), 4, -9353623684204800⟩,
  ⟨(891940037788800, -5785863533049600), (653180228500800, -12232378383825600), 27, -29868244553347200⟩,
  ⟨(653180228500800, -12232378383825600), (269980298487900, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(269980298487900, -12232378383825600), (-483119720740800, -21269578614570000), 12, -15472141965680400⟩,
  ⟨(-483119720740800, -21269578614570000), (-2296482308920800, -55723467789990000), 19, -12090303920494800⟩,
  ⟨(-2296482308920800, -55723467789990000), (-2642831627436000, -57801563701081200), 6, -41944573936465200⟩,
  ⟨(-2642831627436000, -57801563701081200), (-3351559880869200, -74102313530044800), 23, 2983563729946800⟩,
  ⟨(-3351559880869200, -74102313530044800), (-2803906230489000, -58768011319399200), 28, 19741363134292800⟩,
  ⟨(-2803906230489000, -58768011319399200), (-3426867110066400, -62505776596863600), 6, -41944573936465200⟩,
  ⟨(-3426867110066400, -62505776596863600), (-3507185410747200, -63710551107075600), 15, -11102769945867600⟩,
  ⟨(-3507185410747200, -63710551107075600), (-3471042175440840, -62770826989110240), 26, 27476269572351600⟩,
  ⟨(-3471042175440840, -62770826989110240), (-3528071597021400, -63113003518593600), 6, -41944573936465200⟩,
  ⟨(-3528071597021400, -63113003518593600), (-3710239673540400, -66756365048973600), 20, 7448428421834400⟩,
  ⟨(-3710239673540400, -66756365048973600), (-4496307400985400, -78547380960648600), 15, -11102769945867600⟩,
  ⟨(-4496307400985400, -78547380960648600), (-5282375128430400, -98199074146773600), 25, 33860304063986400⟩,
  ⟨(-5282375128430400, -98199074146773600), (-6650548883035200, -125562549238869600), 20, 7448428421834400⟩,
  ⟨(-6650548883035200, -125562549238869600), (-7389777711934800, -135172524014564400), 13, -39105413759412000⟩,
  ⟨(-7389777711934800, -135172524014564400), (-5920545668637600, -99910954975431600), 24, 42182141071870800⟩,
  ⟨(-5920545668637600, -99910954975431600), (-6108536469063600, -102730816981821600), 15, -11102769945867600⟩,
  ⟨(-6108536469063600, -102730816981821600), (-5878233874913400, -97664159910517200), 22, 31656985337577600⟩,
  ⟨(-5878233874913400, -97664159910517200), (-7490352033964800, -123458050455339600), 16, -3612417911902800⟩,
  ⟨(-7490352033964800, -123458050455339600), (-11634578729373600, -185621450886471600), 15, -11102769945867600⟩,
  ⟨(-11634578729373600, -185621450886471600), (-12581276000333040, -202662001763741520), 18, 23800966242253200⟩,
  ⟨(-12581276000333040, -202662001763741520), (-14001321906772200, -221122598547450600), 13, -39105413759412000⟩,
  ⟨(-14001321906772200, -221122598547450600), (-25519834339599600, -393900285039861600), 15, -11102769945867600⟩,
  ⟨(-25519834339599600, -393900285039861600), (-16505093186782200, -267693908900418000), 14, -36622604285467200⟩,
  ⟨(-16505093186782200, -267693908900418000), (-11830998615836400, -192908395765285200), 16, -3612417911902800⟩,
  ⟨(-11830998615836400, -192908395765285200), (-7862488788554400, -141317768010619200), 13, -39105413759412000⟩,
  ⟨(-7862488788554400, -141317768010619200), (-8534948702880600, -156111886125795600), 22, 31656985337577600⟩,
  ⟨(-8534948702880600, -156111886125795600), (-15105892631930100, -248105101132488600), 14, -36622604285467200⟩,
  ⟨(-15105892631930100, -248105101132488600), (-50562205318825200, -886318729496600400), 18, 23800966242253200⟩,
  ⟨(-50562205318825200, -886318729496600400), (-11683644882829920, -225383202084680640), 17, -26761239076572000⟩,
  ⟨(-11683644882829920, -225383202084680640), (-12104278457871600, -234637140735597600), 22, 31656985337577600⟩,
  ⟨(-12104278457871600, -234637140735597600), (-19538732342329200, -383326218424749600), 20, 7448428421834400⟩,
  ⟨(-19538732342329200, -383326218424749600), (-14582429752690800, -289156469221620000), 19, -12090303920494800⟩,
  ⟨(-14582429752690800, -289156469221620000), (-72600050762038800, -1565544131427276000), 22, 31656985337577600⟩,
  ⟨(-72600050762038800, -1565544131427276000), (-27708402165444000, -622819510898785200), 21, -40943065424461200⟩,
  ⟨(-27708402165444000, -622819510898785200), (-39198577341924000, -898583715134305200), 24, 42182141071870800⟩,
  ⟨(-39198577341924000, -898583715134305200), (-21963314577204000, -502172671545745200), 23, 2983563729946800⟩,
  ⟨(-21963314577204000, -502172671545745200), (-18700842372111900, -433660755238811100), 21, -40943065424461200⟩,
  ⟨(-18700842372111900, -433660755238811100), (-15438370167019800, -352098950111508600), 25, 33860304063986400⟩,
  ⟨(-15438370167019800, -352098950111508600), (-8164235280801600, -184793847728490000), 23, 2983563729946800⟩,
  ⟨(-8164235280801600, -184793847728490000), (-13683866999362560, -328304272411074960), 26, 27476269572351600⟩,
  ⟨(-13683866999362560, -328304272411074960), (-8669204079822000, -222996351100723200), 21, -40943065424461200⟩,
  ⟨(-8669204079822000, -222996351100723200), (-49609607687640000, -1369327652119627200), 28, 19741363134292800⟩,
  ⟨(-49609607687640000, -1369327652119627200), (-1845803478519000, -79704938473360200), 27, -29868244553347200⟩,
  ⟨(-1845803478519000, -79704938473360200), (-66767234133600, -42345177341266800), 21, -40943065424461200⟩,
  ⟨(-66767234133600, -42345177341266800), (87188961459600, -41421440167707600), 6, -41944573936465200⟩,
  ⟨(87188961459600, -41421440167707600), (302781643164000, -35169252398280000), 29, -43949920050036000⟩,
  ⟨(302781643164000, -35169252398280000), (2067156567352800, -12232378383825600), 13, -39105413759412000⟩,
  ⟨(2067156567352800, -12232378383825600), (4952032592106600, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(4952032592106600, -12232378383825600), (10584547518144600, 21562711172402400), 6, -41944573936465200⟩,
  ⟨(10584547518144600, 21562711172402400), (33934834929996000, 68263285996105200), 2, 393616136113200⟩,
  ⟨(33934834929996000, 68263285996105200), (15254605000514880, 49583056066624080), 1, 34328451066109200⟩,
  ⟨(15254605000514880, 49583056066624080), (16295475126130200, 55828276820316000), 6, -41944573936465200⟩,
  ⟨(16295475126130200, 55828276820316000), (54638112053725200, 209198824530696000), 4, -9353623684204800⟩,
  ⟨(54638112053725200, 209198824530696000), (29076354101995200, 132513550675506000), 3, 45284488369520400⟩,
  ⟨(29076354101995200, 132513550675506000), (79594306719127200, 435621266378298000), 6, -41944573936465200⟩,
  ⟨(79594306719127200, 435621266378298000), (9594393317759250, 85621699371458250), 5, 37649732782662000⟩,
  ⟨(9594393317759250, 85621699371458250), (10865202810462000, 102142222776594000), 13, -39105413759412000⟩,
  ⟨(10865202810462000, 102142222776594000), (8958343912689600, 88794210492187200), 7, 26085803103360000⟩,
  ⟨(8958343912689600, 88794210492187200), (9127313815019400, 91159789124804400), 14, -36622604285467200⟩,
  ⟨(9127313815019400, 91159789124804400), (11449338472812240, 109735986387147120), 8, 18141278604649200⟩,
  ⟨(11449338472812240, 109735986387147120), (13671755733636000, 138627410777856000), 13, -39105413759412000⟩,
  ⟨(13671755733636000, 138627410777856000), (10440842692119840, 109549193404210560), 9, 15581609175132000⟩,
  ⟨(10440842692119840, 109549193404210560), (10575231159893400, 111430631953040400), 14, -36622604285467200⟩,
  ⟨(10575231159893400, 111430631953040400), (23633271793731600, 268127119559098800), 12, -15472141965680400⟩,
  ⟨(23633271793731600, 268127119559098800), (24071140631538000, 273819414450582000), 13, -39105413759412000⟩,
  ⟨(24071140631538000, 273819414450582000), (24290075050441200, 276008758639614000), 10, 33108008135202000⟩,
  ⟨(24290075050441200, 276008758639614000), (53573718123525600, 627412475516626800), 12, -15472141965680400⟩,
  ⟨(53573718123525600, 627412475516626800), (24908060147770800, 312090237783324000), 11, 38101576157845200⟩,
  ⟨(24908060147770800, 312090237783324000), (17432653105167300, 207434539186875000), 14, -36622604285467200⟩,
  ⟨(17432653105167300, 207434539186875000), (8842155616213920, 121529564297341200), 10, 33108008135202000⟩,
  ⟨(8842155616213920, 121529564297341200), (12301086525928200, 173413527943055400), 15, -11102769945867600⟩,
  ⟨(12301086525928200, 173413527943055400), (10810469205736200, 157016737420943400), 11, 38101576157845200⟩,
  ⟨(10810469205736200, 157016737420943400), (23148821164669200, 366768720722804400), 17, -26761239076572000⟩,
  ⟨(23148821164669200, 366768720722804400), (8342798813949600, 129872363111290800), 16, -3612417911902800⟩,
  ⟨(8342798813949600, 129872363111290800), (7904464158230640, 125050681898382240), 11, 38101576157845200⟩,
  ⟨(7904464158230640, 125050681898382240), (14426380751983200, 262010930367186000), 21, -40943065424461200⟩,
  ⟨(14426380751983200, 262010930367186000), (35891270162748000, 669843829171717200), 19, -12090303920494800⟩,
  ⟨(35891270162748000, 669843829171717200), (21581343888904800, 412265156242539600), 18, 23800966242253200⟩,
  ⟨(21581343888904800, 412265156242539600), (48391493846295600, 975278305347746400), 21, -40943065424461200⟩,
  ⟨(48391493846295600, 975278305347746400), (8176268910209400, 170973806626022400), 20, 7448428421834400⟩,
  ⟨(8176268910209400, 170973806626022400), (6159171481117200, 134666052902362800), 18, 23800966242253200⟩,
  ⟨(6159171481117200, 134666052902362800), (5710927607985600, 121666980581546400), 29, -43949920050036000⟩,
  ⟨(5710927607985600, 121666980581546400), (5330953282168800, 114067494065210400), 20, 7448428421834400⟩,
  ⟨(5330953282168800, 114067494065210400), (4248113794449525, 84830827896789975), 27, -29868244553347200⟩,
  ⟨(4248113794449525, 84830827896789975), (3405905304001200, 75566534501858400), 11, 38101576157845200⟩,
  ⟨(3405905304001200, 75566534501858400), (2565957971336760, 58767587848569600), 20, 7448428421834400⟩,
  ⟨(2565957971336760, 58767587848569600), (2317264954250400, 56280657677706000), 10, 33108008135202000⟩,
  ⟨(2317264954250400, 56280657677706000), (2115046231978680, 51629627065456440), 23, 2983563729946800⟩,
  ⟨(2115046231978680, 51629627065456440), (1739497176331200, 50502979898514000), 3, 45284488369520400⟩,
  ⟨(1739497176331200, 50502979898514000), (1163380236618600, 44741810501388000), 10, 33108008135202000⟩,
  ⟨(1163380236618600, 44741810501388000), (1065289733877600, 42976181452050000), 18, 23800966242253200⟩,
  ⟨(1065289733877600, 42976181452050000), (908344929492000, 42191457430122000), 5, 37649732782662000⟩,
  ⟨(908344929492000, 42191457430122000), (742591388939400, 40533922024596000), 10, 33108008135202000⟩,
  ⟨(742591388939400, 40533922024596000), (778624767320400, 41542856619264000), 28, 19741363134292800⟩,
  ⟨(778624767320400, 41542856619264000), (484450629062400, 40071985927974000), 5, 37649732782662000⟩,
  ⟨(484450629062400, 40071985927974000), (708353772366240, 45893467653873840), 26, 27476269572351600⟩,
  ⟨(708353772366240, 45893467653873840), (585871892751600, 44546166978112800), 11, 38101576157845200⟩,
  ⟨(585871892751600, 44546166978112800), (352514555593200, 39412305560628000), 22, 31656985337577600⟩,
  ⟨(352514555593200, 39412305560628000), (189471435933780, 38597089962330900), 5, 37649732782662000⟩,
  ⟨(189471435933780, 38597089962330900), (19506125088450, 34347957191197650), 25, 33860304063986400⟩,
  ⟨(19506125088450, 34347957191197650), (-341464782859200, 33986986283250000), 1, 34328451066109200⟩,
  ⟨(-341464782859200, 33986986283250000), (-648152352619200, 26626484609010000), 24, 42182141071870800⟩,
  ⟨(-648152352619200, 26626484609010000), (-2340735010614000, 9700658029062000), 10, 33108008135202000⟩,
  ⟨(-2340735010614000, 9700658029062000), (-3003943263621300, 5058200258010900), 7, 26085803103360000⟩,
  ⟨(-3003943263621300, 5058200258010900), (-4189773335748000, -7985930535382800), 11, 38101576157845200⟩,
  ⟨(-4189773335748000, -7985930535382800), (-5138437393449360, -9883258650785520), 2, 393616136113200⟩,
  ⟨(-5138437393449360, -9883258650785520), (-5474025926740800, -12232378383825600), 7, 26085803103360000⟩,
  ⟨(-5474025926740800, -12232378383825600), (-9976422233297520, -12232378383825600), 0, -12232378383825600⟩,
  ⟨(-9976422233297520, -12232378383825600), (-830320429138200, 33498130636971000), 5, 37649732782662000⟩,
  ⟨(-830320429138200, 33498130636971000), (-377312509173600, 33951138556935600), 1, 34328451066109200⟩,
  ⟨(-377312509173600, 33951138556935600), (-313889608771200, 34648790461362000), 11, 38101576157845200⟩,
  ⟨(-313889608771200, 34648790461362000), (-238547804695200, 36456993759186000), 24, 42182141071870800⟩,
  ⟨(-238547804695200, 36456993759186000), (-75307229197200, 37273196636676000), 5, 37649732782662000⟩,
  ⟨(-75307229197200, 37273196636676000), (302948006704200, 41434004231591400), 11, 38101576157845200⟩,
  ⟨(302948006704200, 41434004231591400), (519281104797000, 46842331683911400), 25, 33860304063986400⟩,
  ⟨(519281104797000, 46842331683911400), (717237001681200, 47436199374564000), 3, 45284488369520400⟩,
  ⟨(717237001681200, 47436199374564000), (1045178941306500, 54650922046320600), 22, 31656985337577600⟩,
  ⟨(1045178941306500, 54650922046320600), (774270382485600, 47607299516977200), 26, 27476269572351600⟩,
  ⟨(774270382485600, 47607299516977200), (897864026459400, 47978080448898600), 3, 45284488369520400⟩,
  ⟨(897864026459400, 47978080448898600), (1080012530797200, 49981713996614400), 11, 38101576157845200⟩,
  ⟨(1080012530797200, 49981713996614400), (1021725009409104, 48349663397747712), 28, 19741363134292800⟩,
  ⟨(1021725009409104, 48349663397747712), (1432234808484480, 49581192794973840), 3, 45284488369520400⟩,
  ⟨(1432234808484480, 49581192794973840), (2042944273656000, 60573963168061200), 18, 23800966242253200⟩,
  ⟨(2042944273656000, 60573963168061200), (2926501035658200, 70293087550085400), 11, 38101576157845200⟩,
  ⟨(2926501035658200, 70293087550085400), (4163480502461280, 98743615286556240), 23, 2983563729946800⟩,
  ⟨(4163480502461280, 98743615286556240), (5963245643955600, 131139387833454000), 18, 23800966242253200⟩,
  ⟨(5963245643955600, 131139387833454000), (7040837748344400, 160234374651951600), 27, -29868244553347200⟩,
  ⟨(7040837748344400, 160234374651951600), (7822247296663800, 182895251553214200), 29, -43949920050036000⟩,
  ⟨(7822247296663800, 182895251553214200), (28673421607630800, 662472260705455200), 23, 2983563729946800⟩,
  ⟨(28673421607630800, 662472260705455200), (12305045978184960, 302367996857646720), 22, 31656985337577600⟩,
  ⟨(12305045978184960, 302367996857646720), (24016795208406000, 618585226073614800), 27, -29868244553347200⟩,
  ⟨(24016795208406000, 618585226073614800), (17226412224381360, 455616034457023440), 24, 42182141071870800⟩,
  ⟨(17226412224381360, 455616034457023440), (10800986483944800, 269278687984363200), 29, -43949920050036000⟩,
  ⟨(10800986483944800, 269278687984363200), (1985937033880800, 75347600082955200), 22, 31656985337577600⟩,
  ⟨(1985937033880800, 75347600082955200), (4706313643231200, 151518145144766400), 28, 19741363134292800⟩,
  ⟨(4706313643231200, 151518145144766400), (6384034491634800, 193461166354856400), 25, 33860304063986400⟩,
  ⟨(6384034491634800, 193461166354856400), (7352935749759600, 218652599066101200), 26, 27476269572351600⟩,
  ⟨(7352935749759600, 218652599066101200), (8321837007884400, 241906229261096400), 24, 42182141071870800⟩,
  ⟨(8321837007884400, 241906229261096400), (31864274308666800, 830467161780656400), 25, 33860304063986400⟩,
  ⟨(31864274308666800, 830467161780656400), (57344514125698800, 1518433636840520400), 27, -29868244553347200⟩,
  ⟨(57344514125698800, 1518433636840520400), (23808729874129200, 646503246299710800), 26, 27476269572351600⟩,
  ⟨(23808729874129200, 646503246299710800), (63691283184328800, 1803097292295499200), 29, -43949920050036000⟩,
  ⟨(63691283184328800, 1803097292295499200), (5610194484394500, 176826808697338800), 28, 19741363134292800⟩,
  ⟨(5610194484394500, 176826808697338800), (147730823697600, 45727680840613200), 24, 42182141071870800⟩,
  ⟨(147730823697600, 45727680840613200), (-5478018651705600, 28850432414403600), 3, 45284488369520400⟩,
  ⟨(-5478018651705600, 28850432414403600), (-46560829449934800, -12232378383825600), 1, 34328451066109200⟩]

private theorem rows0 : block edges 0 8 = true := by decide +kernel
private theorem rows8 : block edges 8 8 = true := by decide +kernel
private theorem rows16 : block edges 16 8 = true := by decide +kernel
private theorem rows24 : block edges 24 8 = true := by decide +kernel
private theorem rows32 : block edges 32 8 = true := by decide +kernel
private theorem rows40 : block edges 40 8 = true := by decide +kernel
private theorem rows48 : block edges 48 8 = true := by decide +kernel
private theorem rows56 : block edges 56 8 = true := by decide +kernel
private theorem rows64 : block edges 64 8 = true := by decide +kernel
private theorem rows72 : block edges 72 8 = true := by decide +kernel
private theorem rows80 : block edges 80 8 = true := by decide +kernel
private theorem rows88 : block edges 88 8 = true := by decide +kernel
private theorem rows96 : block edges 96 8 = true := by decide +kernel
private theorem rows104 : block edges 104 8 = true := by decide +kernel
private theorem rows112 : block edges 112 8 = true := by decide +kernel
private theorem rows120 : block edges 120 8 = true := by decide +kernel
private theorem rows128 : block edges 128 8 = true := by decide +kernel
private theorem rows136 : block edges 136 8 = true := by decide +kernel
private theorem rows144 : block edges 144 8 = true := by decide +kernel
private theorem rows152 : block edges 152 8 = true := by decide +kernel
private theorem rows160 : block edges 160 8 = true := by decide +kernel
private theorem rows168 : block edges 168 8 = true := by decide +kernel
private theorem rows176 : block edges 176 8 = true := by decide +kernel
private theorem rows184 : block edges 184 8 = true := by decide +kernel
private theorem rows192 : block edges 192 8 = true := by decide +kernel
private theorem rows200 : block edges 200 8 = true := by decide +kernel
private theorem rows208 : block edges 208 8 = true := by decide +kernel
private theorem rows216 : block edges 216 8 = true := by decide +kernel
private theorem rows224 : block edges 224 8 = true := by decide +kernel
private theorem rows232 : block edges 232 8 = true := by decide +kernel
private theorem rows240 : block edges 240 8 = true := by decide +kernel
private theorem rows248 : block edges 248 8 = true := by decide +kernel
private theorem rows256 : block edges 256 8 = true := by decide +kernel
private theorem rows264 : block edges 264 8 = true := by decide +kernel
private theorem rows272 : block edges 272 8 = true := by decide +kernel
private theorem rows280 : block edges 280 8 = true := by decide +kernel
private theorem rows288 : block edges 288 8 = true := by decide +kernel
private theorem rows296 : block edges 296 8 = true := by decide +kernel
private theorem rows304 : block edges 304 8 = true := by decide +kernel
private theorem rows312 : block edges 312 8 = true := by decide +kernel
private theorem rows320 : block edges 320 8 = true := by decide +kernel
private theorem rows328 : block edges 328 8 = true := by decide +kernel
private theorem rows336 : block edges 336 8 = true := by decide +kernel
private theorem rows344 : block edges 344 8 = true := by decide +kernel
private theorem rows352 : block edges 352 8 = true := by decide +kernel
private theorem rows360 : block edges 360 8 = true := by decide +kernel
private theorem rows368 : block edges 368 8 = true := by decide +kernel
private theorem rows376 : block edges 376 8 = true := by decide +kernel
private theorem rows384 : block edges 384 8 = true := by decide +kernel
private theorem rows392 : block edges 392 8 = true := by decide +kernel
private theorem rows400 : block edges 400 8 = true := by decide +kernel
private theorem rows408 : block edges 408 8 = true := by decide +kernel
private theorem rows416 : block edges 416 4 = true := by decide +kernel

private theorem range8to24 : block edges 8 16 = true :=
  joinBlocks edges 8 8 8 rows8 rows16
private theorem range0to24 : block edges 0 24 = true :=
  joinBlocks edges 0 8 16 rows0 range8to24
private theorem range32to48 : block edges 32 16 = true :=
  joinBlocks edges 32 8 8 rows32 rows40
private theorem range24to48 : block edges 24 24 = true :=
  joinBlocks edges 24 8 16 rows24 range32to48
private theorem range0to48 : block edges 0 48 = true :=
  joinBlocks edges 0 24 24 range0to24 range24to48
private theorem range56to72 : block edges 56 16 = true :=
  joinBlocks edges 56 8 8 rows56 rows64
private theorem range48to72 : block edges 48 24 = true :=
  joinBlocks edges 48 8 16 rows48 range56to72
private theorem range72to88 : block edges 72 16 = true :=
  joinBlocks edges 72 8 8 rows72 rows80
private theorem range88to104 : block edges 88 16 = true :=
  joinBlocks edges 88 8 8 rows88 rows96
private theorem range72to104 : block edges 72 32 = true :=
  joinBlocks edges 72 16 16 range72to88 range88to104
private theorem range48to104 : block edges 48 56 = true :=
  joinBlocks edges 48 24 32 range48to72 range72to104
private theorem range0to104 : block edges 0 104 = true :=
  joinBlocks edges 0 48 56 range0to48 range48to104
private theorem range112to128 : block edges 112 16 = true :=
  joinBlocks edges 112 8 8 rows112 rows120
private theorem range104to128 : block edges 104 24 = true :=
  joinBlocks edges 104 8 16 rows104 range112to128
private theorem range136to152 : block edges 136 16 = true :=
  joinBlocks edges 136 8 8 rows136 rows144
private theorem range128to152 : block edges 128 24 = true :=
  joinBlocks edges 128 8 16 rows128 range136to152
private theorem range104to152 : block edges 104 48 = true :=
  joinBlocks edges 104 24 24 range104to128 range128to152
private theorem range160to176 : block edges 160 16 = true :=
  joinBlocks edges 160 8 8 rows160 rows168
private theorem range152to176 : block edges 152 24 = true :=
  joinBlocks edges 152 8 16 rows152 range160to176
private theorem range176to192 : block edges 176 16 = true :=
  joinBlocks edges 176 8 8 rows176 rows184
private theorem range192to208 : block edges 192 16 = true :=
  joinBlocks edges 192 8 8 rows192 rows200
private theorem range176to208 : block edges 176 32 = true :=
  joinBlocks edges 176 16 16 range176to192 range192to208
private theorem range152to208 : block edges 152 56 = true :=
  joinBlocks edges 152 24 32 range152to176 range176to208
private theorem range104to208 : block edges 104 104 = true :=
  joinBlocks edges 104 48 56 range104to152 range152to208
private theorem range0to208 : block edges 0 208 = true :=
  joinBlocks edges 0 104 104 range0to104 range104to208
private theorem range216to232 : block edges 216 16 = true :=
  joinBlocks edges 216 8 8 rows216 rows224
private theorem range208to232 : block edges 208 24 = true :=
  joinBlocks edges 208 8 16 rows208 range216to232
private theorem range240to256 : block edges 240 16 = true :=
  joinBlocks edges 240 8 8 rows240 rows248
private theorem range232to256 : block edges 232 24 = true :=
  joinBlocks edges 232 8 16 rows232 range240to256
private theorem range208to256 : block edges 208 48 = true :=
  joinBlocks edges 208 24 24 range208to232 range232to256
private theorem range264to280 : block edges 264 16 = true :=
  joinBlocks edges 264 8 8 rows264 rows272
private theorem range256to280 : block edges 256 24 = true :=
  joinBlocks edges 256 8 16 rows256 range264to280
private theorem range280to296 : block edges 280 16 = true :=
  joinBlocks edges 280 8 8 rows280 rows288
private theorem range296to312 : block edges 296 16 = true :=
  joinBlocks edges 296 8 8 rows296 rows304
private theorem range280to312 : block edges 280 32 = true :=
  joinBlocks edges 280 16 16 range280to296 range296to312
private theorem range256to312 : block edges 256 56 = true :=
  joinBlocks edges 256 24 32 range256to280 range280to312
private theorem range208to312 : block edges 208 104 = true :=
  joinBlocks edges 208 48 56 range208to256 range256to312
private theorem range320to336 : block edges 320 16 = true :=
  joinBlocks edges 320 8 8 rows320 rows328
private theorem range312to336 : block edges 312 24 = true :=
  joinBlocks edges 312 8 16 rows312 range320to336
private theorem range336to352 : block edges 336 16 = true :=
  joinBlocks edges 336 8 8 rows336 rows344
private theorem range352to368 : block edges 352 16 = true :=
  joinBlocks edges 352 8 8 rows352 rows360
private theorem range336to368 : block edges 336 32 = true :=
  joinBlocks edges 336 16 16 range336to352 range352to368
private theorem range312to368 : block edges 312 56 = true :=
  joinBlocks edges 312 24 32 range312to336 range336to368
private theorem range376to392 : block edges 376 16 = true :=
  joinBlocks edges 376 8 8 rows376 rows384
private theorem range368to392 : block edges 368 24 = true :=
  joinBlocks edges 368 8 16 rows368 range376to392
private theorem range392to408 : block edges 392 16 = true :=
  joinBlocks edges 392 8 8 rows392 rows400
private theorem range408to420 : block edges 408 12 = true :=
  joinBlocks edges 408 8 4 rows408 rows416
private theorem range392to420 : block edges 392 28 = true :=
  joinBlocks edges 392 16 12 range392to408 range408to420
private theorem range368to420 : block edges 368 52 = true :=
  joinBlocks edges 368 24 28 range368to392 range392to420
private theorem range312to420 : block edges 312 108 = true :=
  joinBlocks edges 312 56 52 range312to368 range368to420
private theorem range208to420 : block edges 208 212 = true :=
  joinBlocks edges 208 104 108 range208to312 range312to420
private theorem range0to420 : block edges 0 420 = true :=
  joinBlocks edges 0 208 212 range0to208 range208to420

private theorem drawing : RealDrawing 30 420 lines edges := by
  have size_eq : edges.size = 420 := by decide
  apply realize (by decide) (by decide) size_eq (by decide) (by decide +kernel)
  rw [size_eq]
  simpa only [block, Nat.zero_add] using range0to420

theorem maximum : IsGreatest (possible 30) 420 :=
  greatest_of_witness (attainable drawing) (by decide)

end N30

namespace N32

private def lines : List (ℤ × ℤ) :=
  [(0, 1008370009856008800), (1, -138194200119175200), (2, 1153784387619864000), (3, -739129585485891600), (4, -1087069946183020800), (5, 194006173312551600), (6, 1027503480614410800), (7, -954363081073802400), (8, -642379205047179600), (9, -1111762953727826400), (10, -1116672674526208800), (11, 915590727121870800), (12, 1345335700533224400), (13, -1016240003488710000), (14, 1070824546482490800), (15, 858840130834686000), (16, 818118328918690800), (17, -1055662173428662800), (18, 508805918620599600), (19, -782450651353971600), (20, 311334060038601600), (21, 182309485528170000), (22, -1178188588058882400), (23, 1213567458517814400), (24, -792992110715204400), (25, 155883635348641200), (26, -316460386166324400), (27, -540791305586532000), (28, -104692575847860000), (29, -124403660817836400), (30, -669960283649857200), (31, 1224686532090621600)]

private def edges : Array Edge := #[
  ⟨(-72707188881927600, 1008370009856008800), (-28080474223101300, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(-28080474223101300, 1008370009856008800), (-19155131291336040, 1115474125037191920), 12, 1345335700533224400⟩,
  ⟨(-19155131291336040, 1115474125037191920), (-2846812899902400, 1148090761820059200), 2, 1153784387619864000⟩,
  ⟨(-2846812899902400, 1148090761820059200), (-1389884196600900, 1181600121995993700), 23, 1213567458517814400⟩,
  ⟨(-1389884196600900, 1181600121995993700), (6349956233821200, 1421535175339078800), 31, 1224686532090621600⟩,
  ⟨(6349956233821200, 1421535175339078800), (11978931092310000, 1489082873640944400), 12, 1345335700533224400⟩,
  ⟨(11978931092310000, 1489082873640944400), (222995186555941800, 6342456749304475800), 23, 1213567458517814400⟩,
  ⟨(222995186555941800, 6342456749304475800), (545556622832020800, 15696738401310766800), 29, -124403660817836400⟩,
  ⟨(545556622832020800, 15696738401310766800), (282633853900998600, 7809055333380100800), 30, -669960283649857200⟩,
  ⟨(282633853900998600, 7809055333380100800), (263652006873134880, 7277563616599916640), 28, -104692575847860000⟩,
  ⟨(263652006873134880, 7277563616599916640), (269075391738238800, 7402301468497306800), 23, 1213567458517814400⟩,
  ⟨(269075391738238800, 7402301468497306800), (165168783799699680, 4285103230341133200), 30, -669960283649857200⟩,
  ⟨(165168783799699680, 4285103230341133200), (348337470467586600, 8864320397038306200), 25, 155883635348641200⟩,
  ⟨(348337470467586600, 8864320397038306200), (438589691026086600, 11301130352117806200), 27, -540791305586532000⟩,
  ⟨(438589691026086600, 11301130352117806200), (510009281561379600, 12943780934429545200), 23, 1213567458517814400⟩,
  ⟨(510009281561379600, 12943780934429545200), (472344021514965600, 11964484173222781200), 26, -316460386166324400⟩,
  ⟨(472344021514965600, 11964484173222781200), (528841911584586600, 13376931424963306200), 25, 155883635348641200⟩,
  ⟨(528841911584586600, 13376931424963306200), (2006559569233018800, 47364437550877246800), 23, 1213567458517814400⟩,
  ⟨(2006559569233018800, 47364437550877246800), (325100532081124800, 7009420659231790800), 24, -792992110715204400⟩,
  ⟨(325100532081124800, 7009420659231790800), (1360498073587052400, 28752769030856270400), 21, 182309485528170000⟩,
  ⟨(1360498073587052400, 28752769030856270400), (421748626669870500, 8100281198678268600), 22, -1178188588058882400⟩,
  ⟨(421748626669870500, 8100281198678268600), (1291256569974571200, 23751424178162881200), 18, 508805918620599600⟩,
  ⟨(1291256569974571200, 23751424178162881200), (533522993424220800, 9354486223706223600), 19, -782450651353971600⟩,
  ⟨(533522993424220800, 9354486223706223600), (1873780502347353600, 30798606366476348400), 16, 818118328918690800⟩,
  ⟨(1873780502347353600, 30798606366476348400), (957251152131674400, 15217607412809802000), 17, -1055662173428662800⟩,
  ⟨(957251152131674400, 15217607412809802000), (410322695547164400, 7013680564042152000), 15, 858840130834686000⟩,
  ⟨(410322695547164400, 7013680564042152000), (370655039567292480, 6259995100424585520), 19, -782450651353971600⟩,
  ⟨(370655039567292480, 6259995100424585520), (708828906637051200, 10994429239401207600), 14, 1070824546482490800⟩,
  ⟨(708828906637051200, 10994429239401207600), (480199574792377440, 7107730598041753680), 17, -1055662173428662800⟩,
  ⟨(480199574792377440, 7107730598041753680), (2361575704021934400, 29684244148796437200), 12, 1345335700533224400⟩,
  ⟨(2361575704021934400, 29684244148796437200), (965915365305290400, 11540659745480065200), 13, -1016240003488710000⟩,
  ⟨(965915365305290400, 11540659745480065200), (328542150091755600, 4529554378131182400), 11, 915590727121870800⟩,
  ⟨(328542150091755600, 4529554378131182400), (189378695822097600, 2163775655546996400), 17, -1055662173428662800⟩,
  ⟨(189378695822097600, 2163775655546996400), (291963354871874400, 2779283609845657200), 6, 1027503480614410800⟩,
  ⟨(291963354871874400, 2779283609845657200), (197274944646234000, 1548334276912332000), 13, -1016240003488710000⟩,
  ⟨(197274944646234000, 1548334276912332000), (147296437403235120, 1448377262426334240), 2, 1153784387619864000⟩,
  ⟨(147296437403235120, 1448377262426334240), (121413657840274800, 1008370009856008800), 17, -1055662173428662800⟩,
  ⟨(121413657840274800, 1008370009856008800), (155739231795747600, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(155739231795747600, 1008370009856008800), (151280772100157700, 950410033813340100), 13, -1016240003488710000⟩,
  ⟨(151280772100157700, 950410033813340100), (104139028895101200, 714701317788057600), 5, 194006173312551600⟩,
  ⟨(104139028895101200, 714701317788057600), (57341748331842975, -80852451787332225), 17, -1055662173428662800⟩,
  ⟨(57341748331842975, -80852451787332225), (72026429275429200, -66167770843746000), 1, -138194200119175200⟩,
  ⟨(72026429275429200, -66167770843746000), (45920329820164800, -275016566485861200), 8, -642379205047179600⟩,
  ⟨(45920329820164800, -275016566485861200), (24505282926043920, -639072363685916160), 17, -1055662173428662800⟩,
  ⟨(24505282926043920, -639072363685916160), (23108368556473200, -669804479816472000), 22, -1178188588058882400⟩,
  ⟨(23108368556473200, -669804479816472000), (27711041800281840, -655996460085046080), 3, -739129585485891600⟩,
  ⟨(27711041800281840, -655996460085046080), (17994287174463600, -782314270220683200), 13, -1016240003488710000⟩,
  ⟨(17994287174463600, -782314270220683200), (14921700465672000, -849911177814098400), 22, -1178188588058882400⟩,
  ⟨(14921700465672000, -849911177814098400), (53808373896977700, -577704463794958500), 7, -954363081073802400⟩,
  ⟨(53808373896977700, -577704463794958500), (53934727005759600, -577325404468612800), 3, -739129585485891600⟩,
  ⟨(53934727005759600, -577325404468612800), (54103197817468800, -575640696351520800), 10, -1116672674526208800⟩,
  ⟨(54103197817468800, -575640696351520800), (136028146825771200, -2166053293404000), 7, -954363081073802400⟩,
  ⟨(136028146825771200, -2166053293404000), (121696094201081400, -16498105918093800), 1, -138194200119175200⟩,
  ⟨(121696094201081400, -16498105918093800), (235570329287092800, 1008370009856008800), 9, -1111762953727826400⟩,
  ⟨(235570329287092800, 1008370009856008800), (212504268438221760, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(212504268438221760, 1008370009856008800), (108719830489670400, -29474369629504800), 10, -1116672674526208800⟩,
  ⟨(108719830489670400, -29474369629504800), (73170483614127900, -65023716505047300), 1, -138194200119175200⟩,
  ⟨(73170483614127900, -65023716505047300), (74772159688306080, -44201927540730960), 13, -1016240003488710000⟩,
  ⟨(74772159688306080, -44201927540730960), (206343651862898550, 1008370009856008800), 8, -642379205047179600⟩,
  ⟨(206343651862898550, 1008370009856008800), (162872767308691440, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(162872767308691440, 1008370009856008800), (262135769567752080, 1504685021151312000), 5, 194006173312551600⟩,
  ⟨(262135769567752080, 1504685021151312000), (237146734739514600, 1254794672868937200), 10, -1116672674526208800⟩,
  ⟨(237146734739514600, 1254794672868937200), (278795126119910400, 1587981803912103600), 8, -642379205047179600⟩,
  ⟨(278795126119910400, 1587981803912103600), (319926071435770800, 1793636530491405600), 5, 194006173312551600⟩,
  ⟨(319926071435770800, 1793636530491405600), (283807132768259100, 1721398653156382200), 2, 1153784387619864000⟩,
  ⟨(283807132768259100, 1721398653156382200), (536044038785154900, 4243767713325340200), 10, -1116672674526208800⟩,
  ⟨(536044038785154900, 4243767713325340200), (713088811447412400, 5306036349298885200), 6, 1027503480614410800⟩,
  ⟨(713088811447412400, 5306036349298885200), (469383748680646800, 3112690784397994800), 9, -1111762953727826400⟩,
  ⟨(469383748680646800, 3112690784397994800), (834941342830795200, 6037151537599182000), 8, -642379205047179600⟩,
  ⟨(834941342830795200, 6037151537599182000), (1981866561688213200, 12918702850743690000), 6, 1027503480614410800⟩,
  ⟨(1981866561688213200, 12918702850743690000), (574184627193177000, 3064929309278436600), 7, -954363081073802400⟩,
  ⟨(574184627193177000, 3064929309278436600), (326442281760094500, 1826217582113024100), 5, 194006173312551600⟩,
  ⟨(326442281760094500, 1826217582113024100), (323649620192527200, 1801083628004918400), 9, -1111762953727826400⟩,
  ⟨(323649620192527200, 1801083628004918400), (421629493738733280, 1997043375097330560), 2, 1153784387619864000⟩,
  ⟨(421629493738733280, 1997043375097330560), (280390441561401600, 1008370009856008800), 7, -954363081073802400⟩,
  ⟨(280390441561401600, 1008370009856008800), (523859989009757400, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(523859989009757400, 1008370009856008800), (1120427166901442400, 3394638721422748800), 4, -1087069946183020800⟩,
  ⟨(1120427166901442400, 3394638721422748800), (1892913973105755600, 4939612333831375200), 2, 1153784387619864000⟩,
  ⟨(1892913973105755600, 4939612333831375200), (582499865113966800, 1008370009856008800), 3, -739129585485891600⟩,
  ⟨(582499865113966800, 1008370009856008800), (1146564209975184000, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(1146564209975184000, 1008370009856008800), (316291915354615200, 178097715235440000), 1, -138194200119175200⟩,
  ⟨(316291915354615200, 178097715235440000), (347940360697129200, 304691496605496000), 4, -1087069946183020800⟩,
  ⟨(347940360697129200, 304691496605496000), (62105561373655800, -552812901364924200), 3, -739129585485891600⟩,
  ⟨(62105561373655800, -552812901364924200), (5109664179312000, -1065775976114018400), 9, -1111762953727826400⟩,
  ⟨(5109664179312000, -1065775976114018400), (5126326127722800, -1065409413248980800), 22, -1178188588058882400⟩,
  ⟨(5126326127722800, -1065409413248980800), (4933788057198000, -1067334793954228800), 10, -1116672674526208800⟩,
  ⟨(4933788057198000, -1067334793954228800), (-2415982519566000, -1096733876261284800), 4, -1087069946183020800⟩,
  ⟨(-2415982519566000, -1096733876261284800), (9855542484988200, -888117951183863400), 17, -1055662173428662800⟩,
  ⟨(9855542484988200, -888117951183863400), (10312820402484600, -882173338256410200), 13, -1016240003488710000⟩,
  ⟨(10312820402484600, -882173338256410200), (10129909235486040, -883453716425400120), 7, -954363081073802400⟩,
  ⟨(10129909235486040, -883453716425400120), (22609470567340800, -671301173783869200), 17, -1055662173428662800⟩,
  ⟨(22609470567340800, -671301173783869200), (2707566616755000, -731006885635626600), 3, -739129585485891600⟩,
  ⟨(2707566616755000, -731006885635626600), (12733767846072000, -540509062278603600), 19, -782450651353971600⟩,
  ⟨(12733767846072000, -540509062278603600), (38272098786550200, -336202414754778000), 8, -642379205047179600⟩,
  ⟨(38272098786550200, -336202414754778000), (49523542282843200, -88670657836332000), 22, -1178188588058882400⟩,
  ⟨(49523542282843200, -88670657836332000), (35792025068599800, -102402175050575400), 1, -138194200119175200⟩,
  ⟨(35792025068599800, -102402175050575400), (69746916047608800, 542740753550595600), 19, -782450651353971600⟩,
  ⟨(69746916047608800, 542740753550595600), (80717338904202000, 597592867833561600), 5, 194006173312551600⟩,
  ⟨(80717338904202000, 597592867833561600), (99389027177949600, 1008370009856008800), 22, -1178188588058882400⟩,
  ⟨(99389027177949600, 1008370009856008800), (94253719011051600, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(94253719011051600, 1008370009856008800), (113896178763166800, 1381576745146197600), 19, -782450651353971600⟩,
  ⟨(113896178763166800, 1381576745146197600), (116598648783937320, 1386981685187738640), 2, 1153784387619864000⟩,
  ⟨(116598648783937320, 1386981685187738640), (131912645568303600, 1723889614443796800), 22, -1178188588058882400⟩,
  ⟨(131912645568303600, 1723889614443796800), (139227240920644800, 1862866926138279600), 19, -782450651353971600⟩,
  ⟨(139227240920644800, 1862866926138279600), (137855754292080825, 1854638006366895750), 6, 1027503480614410800⟩,
  ⟨(137855754292080825, 1854638006366895750), (190343574107341200, 3009370042302624000), 22, -1178188588058882400⟩,
  ⟨(190343574107341200, 3009370042302624000), (212255172309480300, 3250397622526154100), 11, 915590727121870800⟩,
  ⟨(212255172309480300, 3250397622526154100), (303969478841028000, 4992969446625560400), 19, -782450651353971600⟩,
  ⟨(303969478841028000, 4992969446625560400), (252352428859210680, 4373564846843752560), 12, 1345335700533224400⟩,
  ⟨(252352428859210680, 4373564846843752560), (281126641817671650, 5006597531929893900), 22, -1178188588058882400⟩,
  ⟨(281126641817671650, 5006597531929893900), (211984415647804800, 4038606365551758000), 14, 1070824546482490800⟩,
  ⟨(211984415647804800, 4038606365551758000), (291004102699081200, 5223901671320904000), 15, 858840130834686000⟩,
  ⟨(291004102699081200, 5223901671320904000), (332717819496262200, 6141603440858886000), 22, -1178188588058882400⟩,
  ⟨(332717819496262200, 6141603440858886000), (201388804954236900, 4040339208186481200), 16, 818118328918690800⟩,
  ⟨(201388804954236900, 4040339208186481200), (276081542688451500, 5832964913807631600), 24, -792992110715204400⟩,
  ⟨(276081542688451500, 5832964913807631600), (129250205061827850, 2896338161275158600), 20, 311334060038601600⟩,
  ⟨(129250205061827850, 2896338161275158600), (131804342903633400, 2926987815376825200), 12, 1345335700533224400⟩,
  ⟨(131804342903633400, 2926987815376825200), (154656205149045600, 3292617611303420400), 16, 818118328918690800⟩,
  ⟨(154656205149045600, 3292617611303420400), (140504656965472800, 3037889743999110000), 18, 508805918620599600⟩,
  ⟨(140504656965472800, 3037889743999110000), (186381665719769520, 3680167866559264080), 14, 1070824546482490800⟩,
  ⟨(186381665719769520, 3680167866559264080), (183536915727765600, 3611893866751170000), 24, -792992110715204400⟩,
  ⟨(183536915727765600, 3611893866751170000), (162165189899512800, 3291317979327378000), 15, 858840130834686000⟩,
  ⟨(162165189899512800, 3291317979327378000), (178193984270702400, 3483663511781653200), 12, 1345335700533224400⟩,
  ⟨(178193984270702400, 3483663511781653200), (131429449064390400, 2361314666830165200), 24, -792992110715204400⟩,
  ⟨(131429449064390400, 2361314666830165200), (91023877044275175, 1916853374608897725), 11, 915590727121870800⟩,
  ⟨(91023877044275175, 1916853374608897725), (74680704104806800, 1475587705243251600), 27, -540791305586532000⟩,
  ⟨(74680704104806800, 1475587705243251600), (101138643962756400, 1634335344390949200), 6, 1027503480614410800⟩,
  ⟨(101138643962756400, 1634335344390949200), (88489840833412200, 1330764069286688400), 24, -792992110715204400⟩,
  ⟨(88489840833412200, 1330764069286688400), (67783027728255840, 1289350443076375680), 2, 1153784387619864000⟩,
  ⟨(67783027728255840, 1289350443076375680), (57376345016390400, 1008370009856008800), 27, -540791305586532000⟩,
  ⟨(57376345016390400, 1008370009856008800), (75056755023800550, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(75056755023800550, 1008370009856008800), (51947278106724000, 453742563846171600), 24, -792992110715204400⟩,
  ⟨(51947278106724000, 453742563846171600), (34558658278496352, 366799464705033360), 5, 194006173312551600⟩,
  ⟨(34558658278496352, 366799464705033360), (18336761501058000, -119857438618117200), 30, -669960283649857200⟩,
  ⟨(18336761501058000, -119857438618117200), (28469474373740400, -109724725745434800), 1, -138194200119175200⟩,
  ⟨(28469474373740400, -109724725745434800), (9413306604251550, -567072752213167200), 24, -792992110715204400⟩,
  ⟨(9413306604251550, -567072752213167200), (1253685391030800, -632349721918933200), 8, -642379205047179600⟩,
  ⟨(1253685391030800, -632349721918933200), (-2561825993927200, -746815063467673200), 30, -669960283649857200⟩,
  ⟨(-2561825993927200, -746815063467673200), (2564882153776800, -731434939024561200), 3, -739129585485891600⟩,
  ⟨(2564882153776800, -731434939024561200), (2108291872246560, -742393105781286960), 24, -792992110715204400⟩,
  ⟨(2108291872246560, -742393105781286960), (-10226397064010400, -976752195570169200), 19, -782450651353971600⟩,
  ⟨(-10226397064010400, -976752195570169200), (-12365339018432400, -1040920454202829200), 30, -669960283649857200⟩,
  ⟨(-12365339018432400, -1040920454202829200), (-9492410021094000, -1020809951221460400), 7, -954363081073802400⟩,
  ⟨(-9492410021094000, -1020809951221460400), (-14703891773390820, -1145885513276584080), 24, -792992110715204400⟩,
  ⟨(-14703891773390820, -1145885513276584080), (-7869993632701200, -1118549920713825600), 4, -1087069946183020800⟩,
  ⟨(-7869993632701200, -1118549920713825600), (-20295262979409600, -1280078422221034800), 13, -1016240003488710000⟩,
  ⟨(-20295262979409600, -1280078422221034800), (-20505304510891200, -1285119418976593200), 24, -792992110715204400⟩,
  ⟨(-20505304510891200, -1285119418976593200), (-21038222384665200, -1301106955189813200), 30, -669960283649857200⟩,
  ⟨(-21038222384665200, -1301106955189813200), (-7012597537395450, -1174876331564385450), 9, -1111762953727826400⟩,
  ⟨(-7012597537395450, -1174876331564385450), (-8715785871078000, -1203830533236988800), 17, -1055662173428662800⟩,
  ⟨(-8715785871078000, -1203830533236988800), (4909720798382400, -1067575466542384800), 10, -1116672674526208800⟩,
  ⟨(4909720798382400, -1067575466542384800), (4938601508961120, -1067315540147176320), 9, -1111762953727826400⟩,
  ⟨(4938601508961120, -1067315540147176320), (5062146770881200, -1066821359099496000), 4, -1087069946183020800⟩,
  ⟨(5062146770881200, -1066821359099496000), (-63528538051128150, -2575816425183701700), 22, -1178188588058882400⟩,
  ⟨(-63528538051128150, -2575816425183701700), (-1894646815740478800, -57509364755864221200), 30, -669960283649857200⟩,
  ⟨(-1894646815740478800, -57509364755864221200), (-674545096454229000, -19686211457990477400), 31, 1224686532090621600⟩,
  ⟨(-674545096454229000, -19686211457990477400), (-208193822384347800, -6162024509963922600), 29, -124403660817836400⟩,
  ⟨(-208193822384347800, -6162024509963922600), (-436098729738672000, -12315457008530676000), 27, -540791305586532000⟩,
  ⟨(-436098729738672000, -12315457008530676000), (-443126369312827200, -12512230916607021600), 28, -104692575847860000⟩,
  ⟨(-443126369312827200, -12512230916607021600), (-308229383651389200, -8330424361102443600), 31, 1224686532090621600⟩,
  ⟨(-308229383651389200, -8330424361102443600), (-238265862274440000, -6511372805301764400), 26, -316460386166324400⟩,
  ⟨(-238265862274440000, -6511372805301764400), (-192598238671839000, -5415349838839340400), 24, -792992110715204400⟩,
  ⟨(-192598238671839000, -5415349838839340400), (-178916002035170400, -5114340632832631200), 22, -1178188588058882400⟩,
  ⟨(-178916002035170400, -5114340632832631200), (-172074883716836100, -4922789319919270800), 28, -104692575847860000⟩,
  ⟨(-172074883716836100, -4922789319919270800), (-133717689979473600, -4002216670222570800), 24, -792992110715204400⟩,
  ⟨(-133717689979473600, -4002216670222570800), (-150540703891578000, -4490084073673598400), 29, -124403660817836400⟩,
  ⟨(-150540703891578000, -4490084073673598400), (-127479456494470080, -3982736630937224160), 22, -1178188588058882400⟩,
  ⟨(-127479456494470080, -3982736630937224160), (-84066935042890800, -2810598551744583600), 27, -540791305586532000⟩,
  ⟨(-84066935042890800, -2810598551744583600), (-37524294673351200, -1693575182875633200), 24, -792992110715204400⟩,
  ⟨(-37524294673351200, -1693575182875633200), (-29669376136831200, -1560041567754793200), 17, -1055662173428662800⟩,
  ⟨(-29669376136831200, -1560041567754793200), (-22335619543817580, -1340028869964384600), 30, -669960283649857200⟩,
  ⟨(-22335619543817580, -1340028869964384600), (-23120040272214600, -1347873077248354800), 10, -1116672674526208800⟩,
  ⟨(-23120040272214600, -1347873077248354800), (-21251389534174800, -1303025459535399600), 24, -792992110715204400⟩,
  ⟨(-21251389534174800, -1303025459535399600), (-23880737559779100, -1326689591765838300), 9, -1111762953727826400⟩,
  ⟨(-23880737559779100, -1326689591765838300), (-20369395284638400, -1281042142189009200), 13, -1016240003488710000⟩,
  ⟨(-20369395284638400, -1281042142189009200), (-16042679328198600, -1151240663495815200), 30, -669960283649857200⟩,
  ⟨(-16042679328198600, -1151240663495815200), (-20307952988603280, -1168301758137433920), 4, -1087069946183020800⟩,
  ⟨(-20307952988603280, -1168301758137433920), (-14326035809985900, -1054645331743703700), 19, -782450651353971600⟩,
  ⟨(-14326035809985900, -1054645331743703700), (-20678588774363520, -1099113202494347040), 7, -954363081073802400⟩,
  ⟨(-20678588774363520, -1099113202494347040), (-8264094995806650, -763921870473311550), 27, -540791305586532000⟩,
  ⟨(-8264094995806650, -763921870473311550), (-18376921709546400, -794260350614530800), 3, -739129585485891600⟩,
  ⟨(-18376921709546400, -794260350614530800), (-18106601048936400, -787232013438670800), 26, -316460386166324400⟩,
  ⟨(-18106601048936400, -787232013438670800), (-5346731550560400, -685153057451662800), 8, -642379205047179600⟩,
  ⟨(-5346731550560400, -685153057451662800), (15484504056436800, -122709696062738400), 27, -540791305586532000⟩,
  ⟨(15484504056436800, -122709696062738400), (7130647441885968, -131063552677289232), 1, -138194200119175200⟩,
  ⟨(7130647441885968, -131063552677289232), (24307931403756000, 315545830331331600), 26, -316460386166324400⟩,
  ⟨(24307931403756000, 315545830331331600), (33399885404503800, 361005600335070600), 5, 194006173312551600⟩,
  ⟨(33399885404503800, 361005600335070600), (43056326021108400, 621729496983394800), 27, -540791305586532000⟩,
  ⟨(43056326021108400, 621729496983394800), (55944343116862200, 1008370009856008800), 30, -669960283649857200⟩,
  ⟨(55944343116862200, 1008370009856008800), (50955015231628200, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(50955015231628200, 1008370009856008800), (61260198907757850, 1276304785435379700), 26, -316460386166324400⟩,
  ⟨(61260198907757850, 1276304785435379700), (65133738259632900, 1284051864139129800), 2, 1153784387619864000⟩,
  ⟨(65133738259632900, 1284051864139129800), (83450053198512000, 1833541312305502800), 30, -669960283649857200⟩,
  ⟨(83450053198512000, 1833541312305502800), (82136740885879680, 1819094876866547280), 11, 915590727121870800⟩,
  ⟨(82136740885879680, 1819094876866547280), (67198193339036760, 1430692640648631360), 26, -316460386166324400⟩,
  ⟨(67198193339036760, 1430692640648631360), (56346266339082720, 1365581078648907120), 6, 1027503480614410800⟩,
  ⟨(56346266339082720, 1365581078648907120), (51130258004826000, 1256044903629516000), 21, 182309485528170000⟩,
  ⟨(51130258004826000, 1256044903629516000), (48402960133374000, 1250590307886612000), 2, 1153784387619864000⟩,
  ⟨(48402960133374000, 1250590307886612000), (41000294482290000, 1043315669656260000), 28, -104692575847860000⟩,
  ⟨(41000294482290000, 1043315669656260000), (39336215444182800, 1008370009856008800), 21, 182309485528170000⟩,
  ⟨(39336215444182800, 1008370009856008800), (39752235203709600, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(39752235203709600, 1008370009856008800), (19711084969976400, 447217803311479200), 28, -104692575847860000⟩,
  ⟨(19711084969976400, 447217803311479200), (13267076422099500, 260341555423049100), 29, -124403660817836400⟩,
  ⟨(13267076422099500, 260341555423049100), (12986902137409200, 258940683999597600), 5, 194006173312551600⟩,
  ⟨(12986902137409200, 258940683999597600), (-1240800898937600, -139435001018112800), 28, -104692575847860000⟩,
  ⟨(-1240800898937600, -139435001018112800), (-492519260762100, -138686719379937300), 1, -138194200119175200⟩,
  ⟨(-492519260762100, -138686719379937300), (-23643304794925200, -810059499870667200), 29, -124403660817836400⟩,
  ⟨(-23643304794925200, -810059499870667200), (-19350076087742400, -797179813749118800), 3, -739129585485891600⟩,
  ⟨(-19350076087742400, -797179813749118800), (-24665502106159200, -839703221896453200), 8, -642379205047179600⟩,
  ⟨(-24665502106159200, -839703221896453200), (-37725428193453000, -1218441078427973400), 29, -124403660817836400⟩,
  ⟨(-37725428193453000, -1218441078427973400), (-33573826047762000, -1189379863408136400), 7, -954363081073802400⟩,
  ⟨(-33573826047762000, -1189379863408136400), (-35027707273486200, -1227180775276965600), 26, -316460386166324400⟩,
  ⟨(-35027707273486200, -1227180775276965600), (-23751245243325600, -1182074927156323200), 4, -1087069946183020800⟩,
  ⟨(-23751245243325600, -1182074927156323200), (-30207418220929950, -1356391597551640650), 27, -540791305586532000⟩,
  ⟨(-30207418220929950, -1356391597551640650), (-32931230237385480, -1408144025864295720), 19, -782450651353971600⟩,
  ⟨(-32931230237385480, -1408144025864295720), (-31720647118960800, -1397248777798473600), 9, -1111762953727826400⟩,
  ⟨(-31720647118960800, -1397248777798473600), (-33875374643510400, -1455426420961312800), 27, -540791305586532000⟩,
  ⟨(-33875374643510400, -1455426420961312800), (-33477557012499600, -1451448244651204800), 10, -1116672674526208800⟩,
  ⟨(-33477557012499600, -1451448244651204800), (-33960621278727000, -1457728080112161000), 13, -1016240003488710000⟩,
  ⟨(-33960621278727000, -1457728080112161000), (-51487086784213080, -1930942648760285160), 27, -540791305586532000⟩,
  ⟨(-51487086784213080, -1930942648760285160), (-82133531918037600, -2451932216035302000), 17, -1055662173428662800⟩,
  ⟨(-82133531918037600, -2451932216035302000), (-66570037883949600, -2047281371149014000), 26, -316460386166324400⟩,
  ⟨(-66570037883949600, -2047281371149014000), (-65804699053613520, -2032739933372628480), 19, -782450651353971600⟩,
  ⟨(-65804699053613520, -2032739933372628480), (-64018908449496000, -1980952005853220400), 29, -124403660817836400⟩,
  ⟨(-64018908449496000, -1980952005853220400), (-53829201332491200, -1716019620811095600), 26, -316460386166324400⟩,
  ⟨(-53829201332491200, -1716019620811095600), (-38964892022456400, -1522783599780643200), 13, -1016240003488710000⟩,
  ⟨(-38964892022456400, -1522783599780643200), (-37135780352470800, -1488030478050916800), 19, -782450651353971600⟩,
  ⟨(-37135780352470800, -1488030478050916800), (-50013268022492775, -1616805354751136550), 10, -1116672674526208800⟩,
  ⟨(-50013268022492775, -1616805354751136550), (-46782503974206000, -1532805489495680400), 26, -316460386166324400⟩,
  ⟨(-46782503974206000, -1532805489495680400), (-49367964645499500, -1556074635537321900), 9, -1111762953727826400⟩,
  ⟨(-49367964645499500, -1556074635537321900), (-38506651414607376, -1241096551841450304), 29, -124403660817836400⟩,
  ⟨(-38506651414607376, -1241096551841450304), (-40932390430631700, -1250799507905547600), 4, -1087069946183020800⟩,
  ⟨(-40932390430631700, -1250799507905547600), (-40460500248854400, -1237586582815783200), 28, -104692575847860000⟩,
  ⟨(-40460500248854400, -1237586582815783200), (-44235621703072800, -1264012432995312000), 7, -954363081073802400⟩,
  ⟨(-44235621703072800, -1264012432995312000), (-59188265787222000, -1323823009331908800), 4, -1087069946183020800⟩,
  ⟨(-59188265787222000, -1323823009331908800), (-46956637670342400, -1018032306409918800), 25, 155883635348641200⟩,
  ⟨(-46956637670342400, -1018032306409918800), (-26884331459965980, -857453856726907440), 8, -642379205047179600⟩,
  ⟨(-26884331459965980, -857453856726907440), (-25377480385521264, -815262026642455392), 28, -104692575847860000⟩,
  ⟨(-25377480385521264, -815262026642455392), (-40682419128842400, -861176842872418800), 3, -739129585485891600⟩,
  ⟨(-40682419128842400, -861176842872418800), (-12253243144492350, -150447443263667550), 25, 155883635348641200⟩,
  ⟨(-12253243144492350, -150447443263667550), (-16025184282367260, -154219384401542460), 1, -138194200119175200⟩,
  ⟨(-16025184282367260, -154219384401542460), (731042986523850, 197661388245170850), 21, 182309485528170000⟩,
  ⟨(731042986523850, 197661388245170850), (1906126898195520, 203536807803529200), 5, 194006173312551600⟩,
  ⟨(1906126898195520, 203536807803529200), (6606462544882200, 321045198970696200), 25, 155883635348641200⟩,
  ⟨(6606462544882200, 321045198970696200), (38339143293250800, 987431494686436800), 21, 182309485528170000⟩,
  ⟨(38339143293250800, 987431494686436800), (39061161057718800, 1008370009856008800), 29, -124403660817836400⟩,
  ⟨(39061161057718800, 1008370009856008800), (34851797490870360, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(34851797490870360, 1008370009856008800), (46802795976736800, 1247389979573337600), 20, 311334060038601600⟩,
  ⟨(46802795976736800, 1247389979573337600), (47340298090285200, 1248464983800434400), 2, 1153784387619864000⟩,
  ⟨(47340298090285200, 1248464983800434400), (48415302317382000, 1279640106386241600), 29, -124403660817836400⟩,
  ⟨(48415302317382000, 1279640106386241600), (51154958612557800, 1334433232289757600), 20, 311334060038601600⟩,
  ⟨(51154958612557800, 1334433232289757600), (51463457111921400, 1336284223285939200), 6, 1027503480614410800⟩,
  ⟨(51463457111921400, 1336284223285939200), (52003329485807700, 1351400649754755600), 28, -104692575847860000⟩,
  ⟨(52003329485807700, 1351400649754755600), (67139629675918800, 1654126653556977600), 20, 311334060038601600⟩,
  ⟨(67139629675918800, 1654126653556977600), (73328124159370080, 1722200092874941680), 11, 915590727121870800⟩,
  ⟨(73328124159370080, 1722200092874941680), (94696641019780800, 2170938946943566800), 21, 182309485528170000⟩,
  ⟨(94696641019780800, 2170938946943566800), (88374974370883200, 1981288947476638800), 30, -669960283649857200⟩,
  ⟨(88374974370883200, 1981288947476638800), (99753974338898880, 2277142946645046480), 26, -316460386166324400⟩,
  ⟨(99753974338898880, 2277142946645046480), (108832144364143200, 2467784517175177200), 21, 182309485528170000⟩,
  ⟨(108832144364143200, 2467784517175177200), (116621913800792400, 2608000367034862800), 18, 508805918620599600⟩,
  ⟨(116621913800792400, 2608000367034862800), (116635953035101500, 2608379426361208500), 27, -540791305586532000⟩,
  ⟨(116635953035101500, 2608379426361208500), (116678070738028800, 2609011191905118000), 15, 858840130834686000⟩,
  ⟨(116678070738028800, 2609011191905118000), (139421630318770800, 3018395264358474000), 18, 508805918620599600⟩,
  ⟨(139421630318770800, 3018395264358474000), (137255577025366800, 2992402624837626000), 12, 1345335700533224400⟩,
  ⟨(137255577025366800, 2992402624837626000), (126930722993474400, 2847854668391132400), 14, 1070824546482490800⟩,
  ⟨(126930722993474400, 2847854668391132400), (127161768678104160, 2852706627768357360), 21, 182309485528170000⟩,
  ⟨(127161768678104160, 2852706627768357360), (126696067220022300, 2845255404439047600), 16, 818118328918690800⟩,
  ⟨(126696067220022300, 2845255404439047600), (129024574510431600, 2891825550247233600), 20, 311334060038601600⟩,
  ⟨(129024574510431600, 2891825550247233600), (129225135000561600, 2896037320539963600), 21, 182309485528170000⟩,
  ⟨(129225135000561600, 2896037320539963600), (125741800407983760, 2854237305429029520), 12, 1345335700533224400⟩,
  ⟨(125741800407983760, 2854237305429029520), (224330919420207600, 5516143518759073200), 27, -540791305586532000⟩,
  ⟨(224330919420207600, 5516143518759073200), (118699720478539200, 2769732346275694800), 26, -316460386166324400⟩,
  ⟨(118699720478539200, 2769732346275694800), (111960888010171200, 2688866356655278800), 12, 1345335700533224400⟩,
  ⟨(111960888010171200, 2688866356655278800), (108799051883271750, 2594011272848295300), 30, -669960283649857200⟩,
  ⟨(108799051883271750, 2594011272848295300), (83965508737882200, 2246341668812841600), 14, 1070824546482490800⟩,
  ⟨(83965508737882200, 2246341668812841600), (86858737065500400, 2327352061986151200), 28, -104692575847860000⟩,
  ⟨(86858737065500400, 2327352061986151200), (91496312706506400, 2443291453011301200), 25, 155883635348641200⟩,
  ⟨(91496312706506400, 2443291453011301200), (86455256550062400, 2382798779133973200), 12, 1345335700533224400⟩,
  ⟨(86455256550062400, 2382798779133973200), (79681880486688480, 2186370873296129520), 29, -124403660817836400⟩,
  ⟨(79681880486688480, 2186370873296129520), (83176446466713600, 2235294797016481200), 14, 1070824546482490800⟩,
  ⟨(83176446466713600, 2235294797016481200), (73581632618894400, 1995424450821001200), 25, 155883635348641200⟩,
  ⟨(73581632618894400, 1995424450821001200), (72501691518194400, 1978145393209801200), 16, 818118328918690800⟩,
  ⟨(72501691518194400, 1978145393209801200), (70231699403751600, 1912315621890960000), 29, -124403660817836400⟩,
  ⟨(70231699403751600, 1912315621890960000), (40721801915995200, 1469667159574614000), 15, 858840130834686000⟩,
  ⟨(40721801915995200, 1469667159574614000), (23976147050083800, 1201736681720031600), 16, 818118328918690800⟩,
  ⟨(23976147050083800, 1201736681720031600), (22688019752706000, 1199160427125276000), 2, 1153784387619864000⟩,
  ⟨(22688019752706000, 1199160427125276000), (18740372197747200, 1139945713800894000), 15, 858840130834686000⟩,
  ⟨(18740372197747200, 1139945713800894000), (-3188911793067000, 1008370009856008800), 6, 1027503480614410800⟩,
  ⟨(-3188911793067000, 1008370009856008800), (8434480248558000, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(8434480248558000, 1008370009856008800), (-15454790248437540, 745588034389057860), 11, 915590727121870800⟩,
  ⟨(-15454790248437540, 745588034389057860), (-22865400078495975, 515859129657246375), 31, 1224686532090621600⟩,
  ⟨(-22865400078495975, 515859129657246375), (-44340915960391050, 193726391428820250), 15, 858840130834686000⟩,
  ⟨(-44340915960391050, 193726391428820250), (-56492732799874800, -85765395879306000), 23, 1213567458517814400⟩,
  ⟨(-56492732799874800, -85765395879306000), (-56737468691467200, -89681170144784400), 16, 818118328918690800⟩,
  ⟨(-56737468691467200, -89681170144784400), (-66483395752213440, -138410805448515600), 5, 194006173312551600⟩,
  ⟨(-66483395752213440, -138410805448515600), (-71216737925275800, -209410938044451000), 15, 858840130834686000⟩,
  ⟨(-71216737925275800, -209410938044451000), (-63754168602524400, -201948368721699600), 1, -138194200119175200⟩,
  ⟨(-63754168602524400, -201948368721699600), (-119788301108044800, -1098494488810026000), 16, 818118328918690800⟩,
  ⟨(-119788301108044800, -1098494488810026000), (-97634852200185300, -1032034142086447500), 3, -739129585485891600⟩,
  ⟨(-97634852200185300, -1032034142086447500), (-121086179194780800, -1571414662962144000), 23, 1213567458517814400⟩,
  ⟨(-121086179194780800, -1571414662962144000), (-113991133200258600, -1543034478984055200), 4, -1087069946183020800⟩,
  ⟨(-113991133200258600, -1543034478984055200), (-115118512366777920, -1563327303981402960), 18, 508805918620599600⟩,
  ⟨(-115118512366777920, -1563327303981402960), (-123729777570999600, -1632217425615176400), 8, -642379205047179600⟩,
  ⟨(-123729777570999600, -1632217425615176400), (-135495658724476050, -1902832692145134750), 23, 1213567458517814400⟩,
  ⟨(-135495658724476050, -1902832692145134750), (-133015363608582000, -1885470626333876400), 7, -954363081073802400⟩,
  ⟨(-133015363608582000, -1885470626333876400), (-140952307979442960, -2028335625009373680), 18, 508805918620599600⟩,
  ⟨(-140952307979442960, -2028335625009373680), (-166095029446117200, -2606618218742881200), 23, 1213567458517814400⟩,
  ⟨(-166095029446117200, -2606618218742881200), (-129372455796948000, -2276115055900358400), 9, -1111762953727826400⟩,
  ⟨(-129372455796948000, -2276115055900358400), (-142800673456481040, -2544679409091019200), 20, 311334060038601600⟩,
  ⟨(-142800673456481040, -2544679409091019200), (-118089287277670800, -2297565547302916800), 10, -1116672674526208800⟩,
  ⟨(-118089287277670800, -2297565547302916800), (-149818686127110000, -2963882923141140000), 21, 182309485528170000⟩,
  ⟨(-149818686127110000, -2963882923141140000), (-189653437646758800, -3481734692896574400), 13, -1016240003488710000⟩,
  ⟨(-189653437646758800, -3481734692896574400), (-300744466159737600, -5703555263156150400), 20, 311334060038601600⟩,
  ⟨(-300744466159737600, -5703555263156150400), (-378204938657746200, -7485146130610348200), 23, 1213567458517814400⟩,
  ⟨(-378204938657746200, -7485146130610348200), (-309492914739208200, -6317041723995202200), 17, -1055662173428662800⟩,
  ⟨(-309492914739208200, -6317041723995202200), (-482380068441070800, -9947671951734316800), 21, 182309485528170000⟩,
  ⟨(-482380068441070800, -9947671951734316800), (-167261431953716100, -3960417858474577500), 19, -782450651353971600⟩,
  ⟨(-167261431953716100, -3960417858474577500), (-178133816123663400, -4297461767742943800), 31, 1224686532090621600⟩,
  ⟨(-178133816123663400, -4297461767742943800), (-151443226097163000, -3630197017080433800), 25, 155883635348641200⟩,
  ⟨(-151443226097163000, -3630197017080433800), (-162882050394234600, -3824657030130651000), 17, -1055662173428662800⟩,
  ⟨(-162882050394234600, -3824657030130651000), (-124495918643296200, -2634686945851560600), 31, 1224686532090621600⟩,
  ⟨(-124495918643296200, -2634686945851560600), (-97676969903112600, -2286040612229173800), 13, -1016240003488710000⟩,
  ⟨(-97676969903112600, -2286040612229173800), (-84837087324990000, -1965043547776108800), 25, 155883635348641200⟩,
  ⟨(-84837087324990000, -1965043547776108800), (-111493295553182400, -2231605630058032800), 10, -1116672674526208800⟩,
  ⟨(-111493295553182400, -2231605630058032800), (-106202249355384000, -2067583197926282400), 31, 1224686532090621600⟩,
  ⟨(-106202249355384000, -2067583197926282400), (-107839369937999700, -2082317283169823700), 9, -1111762953727826400⟩,
  ⟨(-107839369937999700, -2082317283169823700), (-104237704656245160, -2006682312252978360), 21, 182309485528170000⟩,
  ⟨(-104237704656245160, -2006682312252978360), (-90793733881851000, -1589919218246759400), 31, 1224686532090621600⟩,
  ⟨(-90793733881851000, -1589919218246759400), (-97361318547108000, -1635892310903558400), 7, -954363081073802400⟩,
  ⟨(-97361318547108000, -1635892310903558400), (-87400250388851400, -1436670947738426400), 20, 311334060038601600⟩,
  ⟨(-87400250388851400, -1436670947738426400), (-111172685283960300, -1531760687318862000), 4, -1087069946183020800⟩,
  ⟨(-111172685283960300, -1531760687318862000), (-81176771179904400, -1291793374486414800), 8, -642379205047179600⟩,
  ⟨(-81176771179904400, -1291793374486414800), (-70136289913446900, -949538455226232300), 31, 1224686532090621600⟩,
  ⟨(-70136289913446900, -949538455226232300), (-83195700273766080, -988716686307189840), 3, -739129585485891600⟩,
  ⟨(-83195700273766080, -988716686307189840), (-55067739497694000, -482413392337892400), 18, 508805918620599600⟩,
  ⟨(-55067739497694000, -482413392337892400), (-45429357740326560, -183623557859501760), 31, 1224686532090621600⟩,
  ⟨(-45429357740326560, -183623557859501760), (-61443711756226800, -199637911875402000), 1, -138194200119175200⟩,
  ⟨(-61443711756226800, -199637911875402000), (-56642293622514600, -89205294800021400), 23, 1213567458517814400⟩,
  ⟨(-56642293622514600, -89205294800021400), (-39641552260695000, -4201587990923400), 5, 194006173312551600⟩,
  ⟨(-39641552260695000, -4201587990923400), (-27104546878128720, 384445578868631280), 31, 1224686532090621600⟩,
  ⟨(-27104546878128720, 384445578868631280), (11890730058582375, 1008370009856008800), 16, 818118328918690800⟩,
  ⟨(11890730058582375, 1008370009856008800), (9968658601421520, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(9968658601421520, 1008370009856008800), (14187649071796200, 1071654866911629000), 15, 858840130834686000⟩,
  ⟨(14187649071796200, 1071654866911629000), (19494479640636000, 1130030003168866800), 11, 915590727121870800⟩,
  ⟨(19494479640636000, 1130030003168866800), (20938515169572000, 1153134571631842800), 16, 818118328918690800⟩,
  ⟨(20938515169572000, 1153134571631842800), (22382550698508000, 1161798784805458800), 6, 1027503480614410800⟩,
  ⟨(22382550698508000, 1161798784805458800), (26465962277554800, 1206716312174973600), 11, 915590727121870800⟩,
  ⟨(26465962277554800, 1206716312174973600), (31570226751363300, 1216924841122590600), 2, 1153784387619864000⟩,
  ⟨(31570226751363300, 1216924841122590600), (43224796832817600, 1286852261611316400), 6, 1027503480614410800⟩,
  ⟨(43224796832817600, 1286852261611316400), (50417469038851200, 1416320361319921200), 18, 508805918620599600⟩,
  ⟨(50417469038851200, 1416320361319921200), (54264792269516400, 1512503442086551200), 25, 155883635348641200⟩,
  ⟨(54264792269516400, 1512503442086551200), (57777465996650400, 1551142853085025200), 11, 915590727121870800⟩,
  ⟨(57777465996650400, 1551142853085025200), (70071824041619400, 1907679236389126200), 29, -124403660817836400⟩,
  ⟨(70071824041619400, 1907679236389126200), (70295649548604480, 1913274874063753200), 25, 155883635348641200⟩,
  ⟨(70295649548604480, 1913274874063753200), (74117900514042000, 1970608638545316000), 15, 858840130834686000⟩,
  ⟨(74117900514042000, 1970608638545316000), (76900908730545900, 2048532868607425200), 28, -104692575847860000⟩,
  ⟨(76900908730545900, 2048532868607425200), (106291329469182000, 2518779600425602800), 16, 818118328918690800⟩,
  ⟨(106291329469182000, 2518779600425602800), (101920027632302880, 2387640545319229200), 30, -669960283649857200⟩,
  ⟨(101920027632302880, 2387640545319229200), (106845501545546400, 2461522654017882000), 15, 858840130834686000⟩,
  ⟨(106845501545546400, 2461522654017882000), (115607077720734600, 2689323634572775200), 26, -316460386166324400⟩,
  ⟨(115607077720734600, 2689323634572775200), (123970450159155600, 2806410848710669200), 14, 1070824546482490800⟩,
  ⟨(123970450159155600, 2806410848710669200), (123537239500474800, 2794714160926287600), 27, -540791305586532000⟩,
  ⟨(123537239500474800, 2794714160926287600), (126353108781900000, 2839768069429090800), 16, 818118328918690800⟩,
  ⟨(126353108781900000, 2839768069429090800), (126581747740648200, 2842969014851565600), 14, 1070824546482490800⟩,
  ⟨(126581747740648200, 2842969014851565600), (121732195089304800, 2745977961824697600), 20, 311334060038601600⟩,
  ⟨(121732195089304800, 2745977961824697600), (120516798519117000, 2713162254429627000), 27, -540791305586532000⟩,
  ⟨(120516798519117000, 2713162254429627000), (112755107551086000, 2550166744100976000), 21, 182309485528170000⟩,
  ⟨(112755107551086000, 2550166744100976000), (109501214159216880, 2501358343222939200), 15, 858840130834686000⟩,
  ⟨(109501214159216880, 2501358343222939200), (104632407700821000, 2403982214055021600), 20, 311334060038601600⟩,
  ⟨(104632407700821000, 2403982214055021600), (103158288098365500, 2365655104391178600), 26, -316460386166324400⟩,
  ⟨(103158288098365500, 2365655104391178600), (98735929290999000, 2286052645858581600), 18, 508805918620599600⟩,
  ⟨(98735929290999000, 2286052645858581600), (98129434368845880, 2273922747415519200), 20, 311334060038601600⟩,
  ⟨(98129434368845880, 2273922747415519200), (98230516855871400, 2276955222026284800), 30, -669960283649857200⟩,
  ⟨(98230516855871400, 2276955222026284800), (61349849446845960, 1613103208663826880), 18, 508805918620599600⟩,
  ⟨(61349849446845960, 1613103208663826880), (60016664880572400, 1575774040808167200), 28, -104692575847860000⟩,
  ⟨(60016664880572400, 1575774040808167200), (58112115500181600, 1554823997623868400), 11, 915590727121870800⟩,
  ⟨(58112115500181600, 1554823997623868400), (57564507221676000, 1544967048610767600), 18, 508805918620599600⟩,
  ⟨(57564507221676000, 1544967048610767600), (50082919192706400, 1328000995770649200), 29, -124403660817836400⟩,
  ⟨(50082919192706400, 1328000995770649200), (45874728698198400, 1302751852803601200), 6, 1027503480614410800⟩,
  ⟨(45874728698198400, 1302751852803601200), (43386989229183600, 1240558366078231200), 25, 155883635348641200⟩,
  ⟨(43386989229183600, 1240558366078231200), (40311154312454025, 1234406696244772050), 2, 1153784387619864000⟩,
  ⟨(40311154312454025, 1234406696244772050), (27753560624189400, 1008370009856008800), 18, 508805918620599600⟩,
  ⟨(27753560624189400, 1008370009856008800), (34099454980294704, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(34099454980294704, 1008370009856008800), (31090084937992080, 933135758798443200), 25, 155883635348641200⟩,
  ⟨(31090084937992080, 933135758798443200), (-7821859115070000, 154896877737201600), 20, 311334060038601600⟩,
  ⟨(-7821859115070000, 154896877737201600), (-24215365023696000, 72929348194071600), 5, 194006173312551600⟩,
  ⟨(-24215365023696000, 72929348194071600), (-38058830514104400, -176253030633279600), 18, 508805918620599600⟩,
  ⟨(-38058830514104400, -176253030633279600), (-23659382113567200, -161853582232742400), 1, -138194200119175200⟩,
  ⟨(-23659382113567200, -161853582232742400), (-61791979148499600, -924505522931390400), 20, 311334060038601600⟩,
  ⟨(-61791979148499600, -924505522931390400), (-51191059500781200, -892702763988235200), 3, -739129585485891600⟩,
  ⟨(-51191059500781200, -892702763988235200), (-63437591582719200, -1149879937708933200), 21, 182309485528170000⟩,
  ⟨(-63437591582719200, -1149879937708933200), (-79476105423815100, -1278188048437700400), 8, -642379205047179600⟩,
  ⟨(-79476105423815100, -1278188048437700400), (-83032042913820000, -1349306798237798400), 20, 311334060038601600⟩,
  ⟨(-83032042913820000, -1349306798237798400), (-85620610306431200, -1429552387408745600), 31, 1224686532090621600⟩,
  ⟨(-85620610306431200, -1429552387408745600), (-74669378335952400, -1385747459526830400), 4, -1087069946183020800⟩,
  ⟨(-74669378335952400, -1385747459526830400), (-81190897614426600, -1522699364374788600), 21, 182309485528170000⟩,
  ⟨(-81190897614426600, -1522699364374788600), (-61680373134580200, -1386125693015863800), 7, -954363081073802400⟩,
  ⟨(-61680373134580200, -1386125693015863800), (-79227911817279225, -1824814160083339425), 25, 155883635348641200⟩,
  ⟨(-79227911817279225, -1824814160083339425), (-53003704098945600, -1588796290618336800), 9, -1111762953727826400⟩,
  ⟨(-53003704098945600, -1588796290618336800), (-56221116593241600, -1678883840458624800), 28, -104692575847860000⟩,
  ⟨(-56221116593241600, -1678883840458624800), (-52224684932019600, -1638919523846404800), 10, -1116672674526208800⟩,
  ⟨(-52224684932019600, -1638919523846404800), (-55739771416929600, -1740857031908794800), 29, -124403660817836400⟩,
  ⟨(-55739771416929600, -1740857031908794800), (-60769828509390000, -1806247774110780000), 13, -1016240003488710000⟩,
  ⟨(-60769828509390000, -1806247774110780000), (-75306452834012400, -2213273255200207200), 28, -104692575847860000⟩,
  ⟨(-75306452834012400, -2213273255200207200), (-136605761037345600, -3377960111063538000), 19, -782450651353971600⟩,
  ⟨(-136605761037345600, -3377960111063538000), (-86451781598254800, -2525342460598994400), 17, -1055662173428662800⟩,
  ⟨(-86451781598254800, -2525342460598994400), (-105883905159232200, -3069441920306361600), 28, -104692575847860000⟩,
  ⟨(-105883905159232200, -3069441920306361600), (-215432050473139500, -5917693698467951400), 26, -316460386166324400⟩,
  ⟨(-215432050473139500, -5917693698467951400), (-266986124461056000, -7051883326202114400), 22, -1178188588058882400⟩,
  ⟨(-266986124461056000, -7051883326202114400), (-288239806115118000, -7710747457478036400), 31, 1224686532090621600⟩,
  ⟨(-288239806115118000, -7710747457478036400), (-948875746063845600, -23566010016247498800), 24, -792992110715204400⟩,
  ⟨(-948875746063845600, -23566010016247498800), (-444690741135841200, -10961384893047388800), 25, 155883635348641200⟩,
  ⟨(-444690741135841200, -10961384893047388800), (-2391756046576696800, -53796821612746212000), 22, -1178188588058882400⟩,
  ⟨(-2391756046576696800, -53796821612746212000), (-499004527467946500, -10263536673244955100), 23, 1213567458517814400⟩,
  ⟨(-499004527467946500, -10263536673244955100), (-1093784711392573200, -21564360167812862400), 19, -782450651353971600⟩,
  ⟨(-1093784711392573200, -21564360167812862400), (-455665411155754800, -8801974163076494400), 20, 311334060038601600⟩,
  ⟨(-455665411155754800, -8801974163076494400), (-1564468092049262400, -27651619738266123600), 17, -1055662173428662800⟩,
  ⟨(-1564468092049262400, -27651619738266123600), (-305009184421861920, -4981359400972914960), 18, 508805918620599600⟩,
  ⟨(-305009184421861920, -4981359400972914960), (-222980746200652440, -3914989704097191720), 13, -1016240003488710000⟩,
  ⟨(-222980746200652440, -3914989704097191720), (-179249241003386400, -2909165084560072800), 23, 1213567458517814400⟩,
  ⟨(-179249241003386400, -2909165084560072800), (-203184824143351050, -3148520915959719300), 10, -1116672674526208800⟩,
  ⟨(-203184824143351050, -3148520915959719300), (-180063208038714000, -2732331826076252400), 18, 508805918620599600⟩,
  ⟨(-180063208038714000, -2732331826076252400), (-275697326092359600, -3593038888559062800), 9, -1111762953727826400⟩,
  ⟨(-275697326092359600, -3593038888559062800), (-196942378888054800, -2332959733290186000), 16, 818118328918690800⟩,
  ⟨(-196942378888054800, -2332959733290186000), (-226650401488561050, -2540915891493729750), 7, -954363081073802400⟩,
  ⟨(-226650401488561050, -2540915891493729750), (-214459905125980800, -2358058446055026000), 15, 858840130834686000⟩,
  ⟨(-214459905125980800, -2358058446055026000), (-182562191745733800, -2102876739013050000), 8, -642379205047179600⟩,
  ⟨(-182562191745733800, -2102876739013050000), (-158765689591809300, -1722132704550258000), 16, 818118328918690800⟩,
  ⟨(-158765689591809300, -1722132704550258000), (-176900916092518800, -1794673610553096000), 4, -1087069946183020800⟩,
  ⟨(-176900916092518800, -1794673610553096000), (-133164143026714800, -1138622014566036000), 15, 858840130834686000⟩,
  ⟨(-133164143026714800, -1138622014566036000), (-164541284724398400, -1232753439659086800), 3, -739129585485891600⟩,
  ⟨(-164541284724398400, -1232753439659086800), (-97424263685548800, -293115145115192400), 14, 1070824546482490800⟩,
  ⟨(-97424263685548800, -293115145115192400), (-83050093357931700, -221244293477106900), 5, 194006173312551600⟩,
  ⟨(-83050093357931700, -221244293477106900), (-93001442046282000, -231195642165457200), 1, -138194200119175200⟩,
  ⟨(-93001442046282000, -231195642165457200), (-51744606453540000, 346400056132930800), 14, 1070824546482490800⟩,
  ⟨(-51744606453540000, 346400056132930800), (-24831394282995300, 642445390008922500), 11, 915590727121870800⟩,
  ⟨(-24831394282995300, 642445390008922500), (-15860323559480400, 848780016649765200), 23, 1213567458517814400⟩,
  ⟨(-15860323559480400, 848780016649765200), (-9050705035772400, 944114675981677200), 14, 1070824546482490800⟩,
  ⟨(-9050705035772400, 944114675981677200), (-7887322059048432, 980179548260120208), 31, 1224686532090621600⟩,
  ⟨(-7887322059048432, 980179548260120208), (-5415133233510000, 995012681213350800), 6, 1027503480614410800⟩,
  ⟨(-5415133233510000, 995012681213350800), (6913320094781100, 1167611027809426200), 14, 1070824546482490800⟩,
  ⟨(6913320094781100, 1167611027809426200), (-2444901533474400, 1148894584552915200), 2, 1153784387619864000⟩,
  ⟨(-2444901533474400, 1148894584552915200), (-6977952330148800, 1008370009856008800), 31, 1224686532090621600⟩,
  ⟨(-6977952330148800, 1008370009856008800), (-8921628202687200, 1008370009856008800), 0, 1008370009856008800⟩,
  ⟨(-8921628202687200, 1008370009856008800), (-10944939876670800, 961833841354386000), 23, 1213567458517814400⟩,
  ⟨(-10944939876670800, 961833841354386000), (-52972036653135600, 709671260695597200), 6, 1027503480614410800⟩,
  ⟨(-52972036653135600, 709671260695597200), (-134866354604763600, -273060554723938800), 12, 1345335700533224400⟩,
  ⟨(-134866354604763600, -273060554723938800), (-105378492724104600, -243572692843279800), 1, -138194200119175200⟩,
  ⟨(-105378492724104600, -243572692843279800), (-120264092301553200, -407314288195214400), 11, 915590727121870800⟩,
  ⟨(-120264092301553200, -407314288195214400), (-164475646745810400, -628372060416500400), 5, 194006173312551600⟩,
  ⟨(-164475646745810400, -628372060416500400), (-231607254002124000, -1433951347492263600), 12, 1345335700533224400⟩,
  ⟨(-231607254002124000, -1433951347492263600), (-206840039075970300, -1359649702713802500), 3, -739129585485891600⟩,
  ⟨(-206840039075970300, -1359649702713802500), (-286094381900698800, -2231447473785816000), 11, 915590727121870800⟩,
  ⟨(-286094381900698800, -2231447473785816000), (-215789449266551160, -1950227743249225440), 4, -1087069946183020800⟩,
  ⟨(-215789449266551160, -1950227743249225440), (-285533958588278400, -2926650873753406800), 14, 1070824546482490800⟩,
  ⟨(-285533958588278400, -2926650873753406800), (-311983876026622800, -3138250213260162000), 8, -642379205047179600⟩,
  ⟨(-311983876026622800, -3138250213260162000), (-289312518222327600, -2979550708630095600), 7, -954363081073802400⟩,
  ⟨(-289312518222327600, -2979550708630095600), (-436517500042063440, -5040420454106397360), 14, 1070824546482490800⟩,
  ⟨(-436517500042063440, -5040420454106397360), (-328433847427085400, -4067667580571595000), 9, -1111762953727826400⟩,
  ⟨(-328433847427085400, -4067667580571595000), (-395102561072178960, -5067698285247998400), 15, 858840130834686000⟩,
  ⟨(-395102561072178960, -5067698285247998400), (-322465167240816600, -4341324346934374800), 10, -1116672674526208800⟩,
  ⟨(-322465167240816600, -4341324346934374800), (-611452777469133600, -8965126110587446800), 16, 818118328918690800⟩,
  ⟨(-611452777469133600, -8965126110587446800), (-2087064549971200800, -28148079153114320400), 13, -1016240003488710000⟩,
  ⟨(-2087064549971200800, -28148079153114320400), (-546874305252174900, -6585415727047957800), 14, 1070824546482490800⟩,
  ⟨(-546874305252174900, -6585415727047957800), (-1231004187529716600, -13426714549823374800), 10, -1116672674526208800⟩,
  ⟨(-1231004187529716600, -13426714549823374800), (-819032884753683600, -8483058916510978800), 12, 1345335700533224400⟩,
  ⟨(-819032884753683600, -8483058916510978800), (-1013676840424848600, -10234854517551463800), 9, -1111762953727826400⟩,
  ⟨(-1013676840424848600, -10234854517551463800), (-519323310723016800, -4796965690831314000), 11, 915590727121870800⟩,
  ⟨(-519323310723016800, -4796965690831314000), (-496928726395101000, -4617809016207987600), 8, -642379205047179600⟩,
  ⟨(-496928726395101000, -4617809016207987600), (-459939756321405360, -4173941375323639920), 12, 1345335700533224400⟩,
  ⟨(-459939756321405360, -4173941375323639920), (-467488452048918300, -4226782245416230500), 7, -954363081073802400⟩,
  ⟨(-467488452048918300, -4226782245416230500), (-429744973411353600, -3811603980403018800), 11, 915590727121870800⟩,
  ⟨(-429744973411353600, -3811603980403018800), (-304050705839530650, -2303272769541143400), 12, 1345335700533224400⟩,
  ⟨(-304050705839530650, -2303272769541143400), (-1057286713398715800, -5316216799777884000), 4, -1087069946183020800⟩,
  ⟨(-1057286713398715800, -5316216799777884000), (-833497307301859200, -3973480363196744400), 6, 1027503480614410800⟩,
  ⟨(-833497307301859200, -3973480363196744400), (-466567879399221600, -2138833223683556400), 5, 194006173312551600⟩,
  ⟨(-466567879399221600, -2138833223683556400), (-588877688700100800, -2505762651586194000), 3, -739129585485891600⟩,
  ⟨(-588877688700100800, -2505762651586194000), (-233139536146717200, -371333736265892400), 6, 1027503480614410800⟩,
  ⟨(-233139536146717200, -371333736265892400), (-1291978587739039200, -1430172787858214400), 1, -138194200119175200⟩,
  ⟨(-1291978587739039200, -1430172787858214400), (-72707188881927600, 1008370009856008800), 2, 1153784387619864000⟩]

private theorem rows0 : block edges 0 8 = true := by decide +kernel
private theorem rows8 : block edges 8 8 = true := by decide +kernel
private theorem rows16 : block edges 16 8 = true := by decide +kernel
private theorem rows24 : block edges 24 8 = true := by decide +kernel
private theorem rows32 : block edges 32 8 = true := by decide +kernel
private theorem rows40 : block edges 40 8 = true := by decide +kernel
private theorem rows48 : block edges 48 8 = true := by decide +kernel
private theorem rows56 : block edges 56 8 = true := by decide +kernel
private theorem rows64 : block edges 64 8 = true := by decide +kernel
private theorem rows72 : block edges 72 8 = true := by decide +kernel
private theorem rows80 : block edges 80 8 = true := by decide +kernel
private theorem rows88 : block edges 88 8 = true := by decide +kernel
private theorem rows96 : block edges 96 8 = true := by decide +kernel
private theorem rows104 : block edges 104 8 = true := by decide +kernel
private theorem rows112 : block edges 112 8 = true := by decide +kernel
private theorem rows120 : block edges 120 8 = true := by decide +kernel
private theorem rows128 : block edges 128 8 = true := by decide +kernel
private theorem rows136 : block edges 136 8 = true := by decide +kernel
private theorem rows144 : block edges 144 8 = true := by decide +kernel
private theorem rows152 : block edges 152 8 = true := by decide +kernel
private theorem rows160 : block edges 160 8 = true := by decide +kernel
private theorem rows168 : block edges 168 8 = true := by decide +kernel
private theorem rows176 : block edges 176 8 = true := by decide +kernel
private theorem rows184 : block edges 184 8 = true := by decide +kernel
private theorem rows192 : block edges 192 8 = true := by decide +kernel
private theorem rows200 : block edges 200 8 = true := by decide +kernel
private theorem rows208 : block edges 208 8 = true := by decide +kernel
private theorem rows216 : block edges 216 8 = true := by decide +kernel
private theorem rows224 : block edges 224 8 = true := by decide +kernel
private theorem rows232 : block edges 232 8 = true := by decide +kernel
private theorem rows240 : block edges 240 8 = true := by decide +kernel
private theorem rows248 : block edges 248 8 = true := by decide +kernel
private theorem rows256 : block edges 256 8 = true := by decide +kernel
private theorem rows264 : block edges 264 8 = true := by decide +kernel
private theorem rows272 : block edges 272 8 = true := by decide +kernel
private theorem rows280 : block edges 280 8 = true := by decide +kernel
private theorem rows288 : block edges 288 8 = true := by decide +kernel
private theorem rows296 : block edges 296 8 = true := by decide +kernel
private theorem rows304 : block edges 304 8 = true := by decide +kernel
private theorem rows312 : block edges 312 8 = true := by decide +kernel
private theorem rows320 : block edges 320 8 = true := by decide +kernel
private theorem rows328 : block edges 328 8 = true := by decide +kernel
private theorem rows336 : block edges 336 8 = true := by decide +kernel
private theorem rows344 : block edges 344 8 = true := by decide +kernel
private theorem rows352 : block edges 352 8 = true := by decide +kernel
private theorem rows360 : block edges 360 8 = true := by decide +kernel
private theorem rows368 : block edges 368 8 = true := by decide +kernel
private theorem rows376 : block edges 376 8 = true := by decide +kernel
private theorem rows384 : block edges 384 8 = true := by decide +kernel
private theorem rows392 : block edges 392 8 = true := by decide +kernel
private theorem rows400 : block edges 400 8 = true := by decide +kernel
private theorem rows408 : block edges 408 8 = true := by decide +kernel
private theorem rows416 : block edges 416 8 = true := by decide +kernel
private theorem rows424 : block edges 424 8 = true := by decide +kernel
private theorem rows432 : block edges 432 8 = true := by decide +kernel
private theorem rows440 : block edges 440 8 = true := by decide +kernel
private theorem rows448 : block edges 448 8 = true := by decide +kernel
private theorem rows456 : block edges 456 8 = true := by decide +kernel
private theorem rows464 : block edges 464 8 = true := by decide +kernel
private theorem rows472 : block edges 472 8 = true := by decide +kernel

private theorem range8to24 : block edges 8 16 = true :=
  joinBlocks edges 8 8 8 rows8 rows16
private theorem range0to24 : block edges 0 24 = true :=
  joinBlocks edges 0 8 16 rows0 range8to24
private theorem range24to40 : block edges 24 16 = true :=
  joinBlocks edges 24 8 8 rows24 rows32
private theorem range40to56 : block edges 40 16 = true :=
  joinBlocks edges 40 8 8 rows40 rows48
private theorem range24to56 : block edges 24 32 = true :=
  joinBlocks edges 24 16 16 range24to40 range40to56
private theorem range0to56 : block edges 0 56 = true :=
  joinBlocks edges 0 24 32 range0to24 range24to56
private theorem range56to72 : block edges 56 16 = true :=
  joinBlocks edges 56 8 8 rows56 rows64
private theorem range72to88 : block edges 72 16 = true :=
  joinBlocks edges 72 8 8 rows72 rows80
private theorem range56to88 : block edges 56 32 = true :=
  joinBlocks edges 56 16 16 range56to72 range72to88
private theorem range88to104 : block edges 88 16 = true :=
  joinBlocks edges 88 8 8 rows88 rows96
private theorem range104to120 : block edges 104 16 = true :=
  joinBlocks edges 104 8 8 rows104 rows112
private theorem range88to120 : block edges 88 32 = true :=
  joinBlocks edges 88 16 16 range88to104 range104to120
private theorem range56to120 : block edges 56 64 = true :=
  joinBlocks edges 56 32 32 range56to88 range88to120
private theorem range0to120 : block edges 0 120 = true :=
  joinBlocks edges 0 56 64 range0to56 range56to120
private theorem range128to144 : block edges 128 16 = true :=
  joinBlocks edges 128 8 8 rows128 rows136
private theorem range120to144 : block edges 120 24 = true :=
  joinBlocks edges 120 8 16 rows120 range128to144
private theorem range144to160 : block edges 144 16 = true :=
  joinBlocks edges 144 8 8 rows144 rows152
private theorem range160to176 : block edges 160 16 = true :=
  joinBlocks edges 160 8 8 rows160 rows168
private theorem range144to176 : block edges 144 32 = true :=
  joinBlocks edges 144 16 16 range144to160 range160to176
private theorem range120to176 : block edges 120 56 = true :=
  joinBlocks edges 120 24 32 range120to144 range144to176
private theorem range176to192 : block edges 176 16 = true :=
  joinBlocks edges 176 8 8 rows176 rows184
private theorem range192to208 : block edges 192 16 = true :=
  joinBlocks edges 192 8 8 rows192 rows200
private theorem range176to208 : block edges 176 32 = true :=
  joinBlocks edges 176 16 16 range176to192 range192to208
private theorem range208to224 : block edges 208 16 = true :=
  joinBlocks edges 208 8 8 rows208 rows216
private theorem range224to240 : block edges 224 16 = true :=
  joinBlocks edges 224 8 8 rows224 rows232
private theorem range208to240 : block edges 208 32 = true :=
  joinBlocks edges 208 16 16 range208to224 range224to240
private theorem range176to240 : block edges 176 64 = true :=
  joinBlocks edges 176 32 32 range176to208 range208to240
private theorem range120to240 : block edges 120 120 = true :=
  joinBlocks edges 120 56 64 range120to176 range176to240
private theorem range0to240 : block edges 0 240 = true :=
  joinBlocks edges 0 120 120 range0to120 range120to240
private theorem range248to264 : block edges 248 16 = true :=
  joinBlocks edges 248 8 8 rows248 rows256
private theorem range240to264 : block edges 240 24 = true :=
  joinBlocks edges 240 8 16 rows240 range248to264
private theorem range264to280 : block edges 264 16 = true :=
  joinBlocks edges 264 8 8 rows264 rows272
private theorem range280to296 : block edges 280 16 = true :=
  joinBlocks edges 280 8 8 rows280 rows288
private theorem range264to296 : block edges 264 32 = true :=
  joinBlocks edges 264 16 16 range264to280 range280to296
private theorem range240to296 : block edges 240 56 = true :=
  joinBlocks edges 240 24 32 range240to264 range264to296
private theorem range296to312 : block edges 296 16 = true :=
  joinBlocks edges 296 8 8 rows296 rows304
private theorem range312to328 : block edges 312 16 = true :=
  joinBlocks edges 312 8 8 rows312 rows320
private theorem range296to328 : block edges 296 32 = true :=
  joinBlocks edges 296 16 16 range296to312 range312to328
private theorem range328to344 : block edges 328 16 = true :=
  joinBlocks edges 328 8 8 rows328 rows336
private theorem range344to360 : block edges 344 16 = true :=
  joinBlocks edges 344 8 8 rows344 rows352
private theorem range328to360 : block edges 328 32 = true :=
  joinBlocks edges 328 16 16 range328to344 range344to360
private theorem range296to360 : block edges 296 64 = true :=
  joinBlocks edges 296 32 32 range296to328 range328to360
private theorem range240to360 : block edges 240 120 = true :=
  joinBlocks edges 240 56 64 range240to296 range296to360
private theorem range368to384 : block edges 368 16 = true :=
  joinBlocks edges 368 8 8 rows368 rows376
private theorem range360to384 : block edges 360 24 = true :=
  joinBlocks edges 360 8 16 rows360 range368to384
private theorem range384to400 : block edges 384 16 = true :=
  joinBlocks edges 384 8 8 rows384 rows392
private theorem range400to416 : block edges 400 16 = true :=
  joinBlocks edges 400 8 8 rows400 rows408
private theorem range384to416 : block edges 384 32 = true :=
  joinBlocks edges 384 16 16 range384to400 range400to416
private theorem range360to416 : block edges 360 56 = true :=
  joinBlocks edges 360 24 32 range360to384 range384to416
private theorem range416to432 : block edges 416 16 = true :=
  joinBlocks edges 416 8 8 rows416 rows424
private theorem range432to448 : block edges 432 16 = true :=
  joinBlocks edges 432 8 8 rows432 rows440
private theorem range416to448 : block edges 416 32 = true :=
  joinBlocks edges 416 16 16 range416to432 range432to448
private theorem range448to464 : block edges 448 16 = true :=
  joinBlocks edges 448 8 8 rows448 rows456
private theorem range464to480 : block edges 464 16 = true :=
  joinBlocks edges 464 8 8 rows464 rows472
private theorem range448to480 : block edges 448 32 = true :=
  joinBlocks edges 448 16 16 range448to464 range464to480
private theorem range416to480 : block edges 416 64 = true :=
  joinBlocks edges 416 32 32 range416to448 range448to480
private theorem range360to480 : block edges 360 120 = true :=
  joinBlocks edges 360 56 64 range360to416 range416to480
private theorem range240to480 : block edges 240 240 = true :=
  joinBlocks edges 240 120 120 range240to360 range360to480
private theorem range0to480 : block edges 0 480 = true :=
  joinBlocks edges 0 240 240 range0to240 range240to480

private theorem drawing : RealDrawing 32 480 lines edges := by
  have size_eq : edges.size = 480 := by decide
  apply realize (by decide) (by decide) size_eq (by decide) (by decide +kernel)
  rw [size_eq]
  simpa only [block, Nat.zero_add] using range0to480

theorem maximum : IsGreatest (possible 32) 480 :=
  greatest_of_witness (attainable drawing) (by decide)

end N32

end LinePolygon
