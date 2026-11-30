import CentralPassage
import LiftedReachability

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
