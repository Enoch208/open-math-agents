import AssemblePaths
import PairedPorts

/-! Every paired interval on an old transverse lifts to the full enlarged
graph, including the case when the interval ended at the removed line. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O I : Type}

def farLabel (p : LineMatching O) (o : O) : Option (p.Others o) → Sum O Bool
  | none => .inr false
  | some u => .inl u.val

def farDart (p : LineMatching O) (o : O) (u : Option (p.Others o)) : (p.sum axes).Dart :=
  ⟨(.inl o,farLabel p o u),by
    cases u with
    | none => simp [farLabel,LineMatching.sum]
    | some u => exact ⟨fun h => u.property.1 (Sum.inl.inj h).symm,fun h => u.property.2 (Sum.inl.inj h)⟩⟩

theorem old_far_coord (p : LineMatching O) (m b : O → ℝ) (o : O) (u : Option (p.Others o)) :
    oldCoord m b (.inl o) (farLabel p o u) = remoteCoord p m b o u := by cases u <;> rfl

theorem new_far_coord (p : LineMatching O) (m b : O → ℝ) (a d : I → ℝ) (base : I)
    (e : ℝ) (o : O) (u : Option (p.Others o)) :
    newCoord m b a d e (.inl o) (liftLabel base (farLabel p o u)) = remoteCoord p m b o u := by
  cases u <;> rfl

theorem paired_remote_same {A : Type} [Fintype A] (f : A → ℝ) (z : ℝ) (away : ∀ u, f u ≠ z)
    (i j : A) (paired : (beforeCount f (f i)+if z<f i then 1 else 0)/2 =
      (beforeCount f (f j)+if z<f j then 1 else 0)/2) : z < f i ↔ z < f j := by
  rcases lt_or_gt_of_ne (away i) with l|l <;> rcases lt_or_gt_of_ne (away j) with r|r
  · simp [not_lt.mpr l.le,not_lt.mpr r.le]
  · have a := beforeCount_lt_at f i z l
    have b := beforeCount_monotone f r.le
    simp only [r,not_lt.mpr l.le,if_true,if_false,add_zero] at paired
    omega
  · have a := beforeCount_lt_at f j z r
    have b := beforeCount_monotone f l.le
    simp only [l,not_lt.mpr r.le,if_true,if_false,add_zero] at paired
    omega
  · simp [l,r]

theorem far_edges [Fintype O] {r : ℕ} (p : LineMatching O) (t : LineMatching (Option (Fin r)))
    (base : Fin r) (m b : O → ℝ) (a d : Fin r → ℝ) (v : Valid fun j => (oldSlopes m j,oldSlopes b j))
    (odd : Odd r) (o : O) (i j : Option (p.Others o)) (different : farLabel p o i ≠ farLabel p o j)
    (paired : (p.sum axes).rowRank (oldCoord m b) (.inl o) (farLabel p o i)/2 =
      (p.sum axes).rowRank (oldCoord m b) (.inl o) (farLabel p o j)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (p.sum t).move (newCoord m b a d e)
      (liftDart p t base (farDart p o i)) (liftDart p t base (farDart p o j)) := by
  rw [old_transverse,old_transverse,old_far_coord,old_far_coord] at paired
  let f := remoteCoord p m b o
  have away := away_remote p m b v o
  have same := paired_remote_same f _ away i j paired
  filter_upwards [unchanged_edge f (m o) (b o) a d i j (v.slope (some o) none (by simp)) odd away same paired] with e h
  refine Or.inr ⟨rfl,(liftLabel_injective base).ne different,?_⟩
  change (p.sum t).rowRank (newCoord m b a d e) (.inl o) (liftLabel base (farLabel p o i))/2 =
    (p.sum t).rowRank (newCoord m b a d e) (.inl o) (liftLabel base (farLabel p o j))/2
  rw [full_transverse,full_transverse,new_far_coord,new_far_coord]
  exact h

theorem port_edges [Fintype O] {r : ℕ} (p : LineMatching O) (t : LineMatching (Option (Fin r)))
    (base : Fin r) (m b : O → ℝ) (a d : Fin r → ℝ) (v : Valid fun j => (oldSlopes m j,oldSlopes b j))
    (inc : StrictMono a) (odd : Odd r) (o : O) (j : Option (p.Others o))
    (paired : (p.sum axes).rowRank (oldCoord m b) (.inl o) (.inr true)/2 =
      (p.sum axes).rowRank (oldCoord m b) (.inl o) (farLabel p o j)/2) :
    ∃ i, ∀ᶠ e in 𝓝[>] (0:ℝ), (p.sum t).move (newCoord m b a d e)
      (mixedDart p t o i) (liftDart p t base (farDart p o j)) := by
  rw [old_transverse,old_transverse,old_far_coord] at paired
  change (beforeCount (remoteCoord p m b o) (-b o/m o) + if -b o/m o < -b o/m o then 1 else 0)/2 = _ at paired
  simp only [lt_irrefl,if_false,add_zero] at paired
  obtain ⟨i,hit⟩ := old_port_attaches (remoteCoord p m b o) j (m o) (b o) a d inc odd
    (v.slope (some o) none (by simp)) (v.offset (some o) none (by simp)) (away_remote p m b v o) paired
  refine ⟨i,?_⟩
  filter_upwards [hit] with e h
  refine Or.inr ⟨rfl,?_,?_⟩
  · cases j <;> simp [mixedDart,liftDart,farDart,farLabel,liftLabel]
  · change (p.sum t).rowRank (newCoord m b a d e) (.inl o) (.inr (some i))/2 =
      (p.sum t).rowRank (newCoord m b a d e) (.inl o) (liftLabel base (farLabel p o j))/2
    rw [full_bank,full_transverse,new_far_coord]
    exact h

end EvenOrderGeometry.Normalized
