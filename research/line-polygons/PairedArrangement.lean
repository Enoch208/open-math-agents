import ArrangementGeometry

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
