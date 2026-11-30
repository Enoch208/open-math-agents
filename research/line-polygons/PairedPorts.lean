import TransverseRows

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
