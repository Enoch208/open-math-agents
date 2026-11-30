import VerticalAttachments

/-! The two normalized patches have the required extreme crossings on their
fixed vertical line. A fixed-point-free matching removes exactly two labels
from each row, including its own label. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem retained_count {L : Type} [Fintype L] (t : LineMatching L) (i : L) :
    Nat.card (t.Others i) = Fintype.card L-2 := by
  classical
  let s := (Finset.univ.erase i).erase (t.mate i)
  have eqv : t.Others i ≃ ↥s := Equiv.subtypeEquivRight fun j => by simp [s,and_comm]
  rw [Nat.card_congr eqv,Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold s
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨t.free i,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  omega

structure Center (r : ℕ) where
  lines : Fin r → ℚ × ℚ
  matching : LineMatching (Option (Fin r))
  length : ℕ
  walk : Fin length → Option (Fin r) × Option (Fin r)
  checked : modelCheck matching.mate lines walk
  inc : StrictMono fun i => ((lines i).1 : ℝ)
  valid : Valid fun i => (((lines i).1 : ℝ),((lines i).2 : ℝ))
  odd : Odd r
  first : Fin r
  last : Fin r
  keepFirst : some first ≠ matching.mate none
  keepLast : some last ≠ matching.mate none
  startRank : rationalRank matching.mate (rationalCoord lines) none (some first)=0
  endRank : rationalRank matching.mate (rationalCoord lines) none (some last)+1 = Nat.card (matching.Others none)

theorem Center.evenLocal {r : ℕ} (s : Center r) (i : Option (Fin r)) :
    Even (Nat.card (s.matching.Others i)) := by
  rw [retained_count,Fintype.card_option,Fintype.card_fin]
  obtain ⟨k,hk⟩ := s.odd
  exact ⟨k,by omega⟩

def threeCenter : Center 3 where
  lines := threeRational
  matching := threeMatching
  length := 8
  walk := threeWalk
  checked := three_model
  inc := by simpa only [←(three_coefficients _).1] using three_increasing
  valid := by
    convert three_general_position using 1
    funext i
    exact Prod.ext (three_coefficients i).1.symm (three_coefficients i).2.symm
  odd := by decide
  first := 0
  last := 1
  keepFirst := by decide
  keepLast := by decide
  startRank := by decide +kernel
  endRank := by rw [retained_count]; decide +kernel

def fiveCenter : Center 5 where
  lines := fiveRational
  matching := fiveMatching
  length := 24
  walk := fiveWalk
  checked := five_model
  inc := by simpa only [←(five_coefficients _).1] using five_increasing
  valid := by
    convert five_general_position using 1
    funext i
    exact Prod.ext (five_coefficients i).1.symm (five_coefficients i).2.symm
  odd := by decide
  first := 2
  last := 3
  keepFirst := by decide
  keepLast := by decide
  startRank := by decide +kernel
  endRank := by rw [retained_count]; decide +kernel

end EvenOrderGeometry.Normalized
