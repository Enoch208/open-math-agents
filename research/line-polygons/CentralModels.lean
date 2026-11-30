import RationalModels
import RepeatablePlacement

/-! The center of each thin replacement is one connected path. Both finite
certificates use the actual normalized rational line equations and include
all orientations of every retained corner. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

def threeRational : Fin 3 → ℚ × ℚ :=
  ![(1/3, -22/3), (1/2, 19), (1, -22)]

def threeMatching : LineMatching (Option (Fin 3)) where
  mate
    | none => some 2
    | some i => (![some 1, some 0, none] : Fin 3 → Option (Fin 3)) i
  inv := by unfold Function.Involutive; decide
  free := by decide

def threeWalk : Fin 8 → Option (Fin 3) × Option (Fin 3) :=
  ![(none, some 0), (some 0, none), (some 0, some 2), (some 2, some 0), (some 2, some 1), (some 1, some 2), (some 1, none), (none, some 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem three_model : modelCheck threeMatching.mate threeRational threeWalk := by decide +kernel

theorem three_coefficients (i : Fin 3) :
    (threeLines i).1 = ((threeRational i).1 : ℝ) ∧
    (threeLines i).2 = ((threeRational i).2 : ℝ) := by
  fin_cases i <;> norm_num [threeLines,threeRational]

def fiveRational : Fin 5 → ℚ × ℚ :=
  ![(1/5, 2), (1/4, 10), (1/3, -1), (1/2, 23), (1, 47)]

def fiveMatching : LineMatching (Option (Fin 5)) where
  mate
    | none => some 4
    | some i => (![some 2, some 3, some 0, some 1, none] : Fin 5 → Option (Fin 5)) i
  inv := by unfold Function.Involutive; decide
  free := by decide

def fiveWalk : Fin 24 → Option (Fin 5) × Option (Fin 5) :=
  ![(none, some 2), (some 2, none), (some 2, some 1), (some 1, some 2), (some 1, none), (none, some 1), (none, some 0), (some 0, none), (some 0, some 4), (some 4, some 0), (some 4, some 2), (some 2, some 4), (some 2, some 3), (some 3, some 2), (some 3, some 0), (some 0, some 3), (some 0, some 1), (some 1, some 0), (some 1, some 4), (some 4, some 1), (some 4, some 3), (some 3, some 4), (some 3, none), (none, some 3)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem five_model : modelCheck fiveMatching.mate fiveRational fiveWalk := by decide +kernel

theorem five_coefficients (i : Fin 5) :
    (fiveLines i).1 = ((fiveRational i).1 : ℝ) ∧
    (fiveLines i).2 = ((fiveRational i).2 : ℝ) := by
  fin_cases i <;> norm_num [fiveLines,fiveRational]

end EvenOrderGeometry.Normalized
