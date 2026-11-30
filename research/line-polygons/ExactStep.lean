import FrameConnectivity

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
