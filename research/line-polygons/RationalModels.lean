import OmissionSafety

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
