import CrossingIntervals
import RetainedCrossings

/-! A geometric realization of the paired, retained intersections in an even
arrangement attains the exact optimum. This theorem accepts a finite arrangement
certificate. Existence of such certificates for all even orders is a separate
geometric construction. -/

namespace EvenOrderGeometry
open OMA.S_even_order_simple_polygon_line_maximum

structure MatchedConfiguration (n : ℕ) where
  mate : Fin n → Fin n
  involutive : Function.Involutive mate
  fixedPointFree : ∀ i, mate i ≠ i
  intervals : PairedArrangement n ↥(LineReplacement.retained mate)

theorem MatchedConfiguration.maximum {n : ℕ} (c : MatchedConfiguration n)
    (hn : 4 ≤ n) (he : Even n) : IsGreatest (possible n) (n*(n-2)/2) := by
  have count : Fintype.card ↥(LineReplacement.retained c.mate) = n*(n-2)/2 := by
    simpa using LineReplacement.retained_card c.mate c.involutive c.fixedPointFree
  have enough : 0 < Fintype.card ↥(LineReplacement.retained c.mate) := by
    rw [count]
    have prod : 4*2 ≤ n*(n-2) := Nat.mul_le_mul hn (by omega)
    omega
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp enough
  have existsDrawing := c.intervals.realize root
  rw [count] at existsDrawing
  exact greatest_of_witness he existsDrawing


/-- The proof requires only the connectedness of the consecutive pairing and
the single-line occupancy test at omitted crossings, once the rows enumerate
the geometric crossings in order. -/
theorem maximum_from_sorted_rows {n : ℕ} (hn : 4 ≤ n) (he : Even n)
    (mate : Fin n → Fin n) (inv : Function.Involutive mate)
    (free : ∀ i, mate i ≠ i) (rows : SortedRows n ↥(LineReplacement.retained mate))
    (connected : rows.connected) (safe : rows.safeOmissions) :
    IsGreatest (possible n) (n*(n-2)/2) := by
  have count : Fintype.card ↥(LineReplacement.retained mate) = n*(n-2)/2 := by
    simpa using LineReplacement.retained_card mate inv free
  have enough : 0 < Fintype.card ↥(LineReplacement.retained mate) := by
    rw [count]
    have prod : 4*2 ≤ n*(n-2) := Nat.mul_le_mul hn (by omega)
    omega
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp enough
  have existsDrawing := rows.polygon root connected safe
  rw [count] at existsDrawing
  exact greatest_of_witness he existsDrawing

end EvenOrderGeometry
