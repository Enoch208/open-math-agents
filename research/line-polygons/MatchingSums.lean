import OrientedCrossings
import RankReplacement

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
