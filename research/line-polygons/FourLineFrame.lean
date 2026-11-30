import ExactStep

/-! A four-line marked frame in the same coordinates as the general step.
The eight entries of the walk record both orientations of its four corners.
The two base continuation signs are computed from the full transverse rows. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology OMA.S_even_order_simple_polygon_line_maximum

def twoMatch : LineMatching (Fin 2) where
  mate := ![1,0]
  inv := by unfold Function.Involutive; decide
  free := by decide

def startLines : Fin 2 → ℚ × ℚ := ![(1/3,-2),(-1,2)]
noncomputable def startSlope (i : Fin 2) : ℝ := (startLines i).1
noncomputable def startOffset (i : Fin 2) : ℝ := (startLines i).2

def startGraph : Option (Fin 2) → ℚ × ℚ
  | none => (0,0)
  | some i => startLines i

def startCoord (i j : Sum (Fin 2) Bool) : ℚ := rationalCoord startGraph (oldLabel i) (oldLabel j)

theorem start_real (i j : Sum (Fin 2) Bool) : (startCoord i j : ℝ) = oldCoord startSlope startOffset i j := by
  rw [oldCoord_eq]
  have eqm : (fun i => ((startGraph i).1 : ℝ)) = oldSlopes startSlope := by
    funext i; cases i <;> simp [startGraph,oldSlopes,startSlope]
  have eqb : (fun i => ((startGraph i).2 : ℝ)) = oldSlopes startOffset := by
    funext i; cases i <;> simp [startGraph,oldSlopes,startOffset]
  simpa only [startCoord,eqm,eqb] using rationalCoord_cast startGraph (oldLabel i) (oldLabel j)

theorem start_rank (i j : Sum (Fin 2) Bool) : (twoMatch.sum axes).rowRank (oldCoord startSlope startOffset) i j =
    rationalRank (twoMatch.sum axes).mate startCoord i j := by
  have h : oldCoord startSlope startOffset = fun i j => (startCoord i j : ℝ) :=
    funext fun i => funext fun j => (start_real i j).symm
  rw [h,rationalRank_real]

def startWalk : Fin 8 → Sum (Fin 2) Bool × Sum (Fin 2) Bool :=
  ![(.inr false,.inl 0),(.inl 0,.inr false),(.inl 0,.inr true),(.inr true,.inl 0),
    (.inr true,.inl 1),(.inl 1,.inr true),(.inl 1,.inr false),(.inr false,.inl 1)]

theorem base_walk : ∀ x y, Relation.ReflTransGen ((twoMatch.sum axes).move (oldCoord startSlope startOffset)) x y := by
  have valid : ∀ h, (startWalk h).1≠(startWalk h).2 ∧ (startWalk h).2≠(twoMatch.sum axes).mate (startWalk h).1 := by decide +kernel
  let w : Fin 8 → (twoMatch.sum axes).Dart := fun h => ⟨startWalk h,valid h⟩
  apply walk_connected w
  · exact fun _ _ => flip_symmetric _ _
  · have covered : ∀ x y, x≠y → y≠(twoMatch.sum axes).mate x → ∃ h, startWalk h=(x,y) := by decide +kernel
    intro x
    obtain ⟨h,eq⟩ := covered x.val.1 x.val.2 x.property.1 x.property.2
    exact ⟨h,Subtype.ext eq⟩
  · have step : ∀ h j : Fin 8, h.val+1 = j.val →
        directedStep (rationalRank (twoMatch.sum axes).mate startCoord) (startWalk h) (startWalk j) := by decide +kernel
    intro i j eq
    rcases step i j eq with flip|⟨row,diff,pair⟩
    · exact Or.inl (Subtype.ext flip)
    · refine Or.inr ⟨row,diff,?_⟩
      rw [start_rank,start_rank]
      exact pair

theorem start_transverse_rank : ∀ i : Fin 2, rationalRank (twoMatch.sum axes).mate startCoord (.inl i) (.inr true)=1 := by decide +kernel

noncomputable def fourFrame : Frame (Fin 2) where
  matching := twoMatch
  m := startSlope
  b := startOffset
  valid := by
    convert base_general_position using 1
    funext i
    rcases i with _|i
    · rfl
    · fin_cases i <;> norm_num [oldSlopes,startSlope,startOffset,baseLines,startLines]
  even := by decide
  conn := base_walk
  safe := by
    have h : ∀ i, ¬(rationalRank (twoMatch.sum axes).mate startCoord i ((twoMatch.sum axes).mate i)%2=1 ∧
      rationalRank (twoMatch.sum axes).mate startCoord ((twoMatch.sum axes).mate i) i%2=1) := by decide +kernel
    intro i
    rw [start_rank,start_rank]
    exact h i
  vertical := by
    rw [←(old_pivot_ranks twoMatch startSlope startOffset).1,start_rank]
    decide +kernel
  gap := by
    rw [←(old_pivot_ranks twoMatch startSlope startOffset).2,start_rank]
    decide +kernel
  opposite := by
    classical
    let _ : DecidableEq (Fin 2) := Classical.decEq _
    have rank (i : Fin 2) : beforeCount (remoteCoord twoMatch startSlope startOffset i) (-startOffset i/startSlope i) = 1 := by
      have h := start_transverse_rank i
      rw [←start_rank,old_transverse] at h
      simpa only [oldCoord,lt_irrefl,if_false,add_zero] using h
    intro i j neq _
    rw [rank,rank]
    fin_cases i <;> fin_cases j <;> norm_num [startSlope,startLines,direction] at *

theorem maximum_at_six : IsGreatest (possible 6) 12 :=
  fourFrame.enlarged_exact threeCenter (by decide) (by decide) (by decide)

theorem maximum_at_eight : IsGreatest (possible 8) 24 :=
  fourFrame.enlarged_exact fiveCenter (by decide) (by decide) (by decide)

end EvenOrderGeometry.Normalized
