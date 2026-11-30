import PairedArrangement
import RetainedCrossings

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
