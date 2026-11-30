import CrossingRanks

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
