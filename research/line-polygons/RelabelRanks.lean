import AssemblePaths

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
