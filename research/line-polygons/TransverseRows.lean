import OmissionSafety
import VerticalPassage

/-! The rank on the full transverse row is the rank in the odd bundle,
with every other old retained crossing and the fixed vertical line included.
On each inserted graph the ranks of the remote ends are separated from the
central block. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O I : Type}

noncomputable def remoteCoord (p : LineMatching O) (m b : O → ℝ) (o : O) :
    Option (p.Others o) → ℝ
  | none => 0
  | some q => abscissa m b o q.val

theorem away_remote (p : LineMatching O) (m b : O → ℝ)
    (v : Valid fun j => (oldSlopes m j,oldSlopes b j)) (o : O) (u : Option (p.Others o)) :
    remoteCoord p m b o u ≠ -b o/m o := by
  cases u with
  | none =>
    exact (div_ne_zero (neg_ne_zero.mpr (v.offset (some o) none (by simp)))
      (v.slope (some o) none (by simp))).symm
  | some q => exact (old_separation m b v o q.val q.property.1.symm).symm

theorem old_transverse [Fintype O] (p : LineMatching O) (m b : O → ℝ) (o : O) (j : Sum O Bool) :
    (p.sum axes).rowRank (oldCoord m b) (.inl o) j =
      beforeCount (remoteCoord p m b o) (oldCoord m b (.inl o) j) +
      if -b o/m o < oldCoord m b (.inl o) j then 1 else 0 := by
  classical
  rw [p.left_rank,beforeCount_bool,beforeCount_option]
  generalize oldCoord m b (.inl o) j = s
  simp only [remoteCoord,oldCoord]
  by_cases h : 0<s <;> by_cases g : -b o/m o<s <;> simp only [h,g,if_true,if_false] <;> omega

theorem full_transverse [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) (o : O) (j : Sum O (Option I)) :
    (p.sum t).rowRank (newCoord m b a d e) (.inl o) j =
      beforeCount (Sum.elim (remoteCoord p m b o) (fun i => transverseAt m b a d o i e))
        (newCoord m b a d e (.inl o) j) := by
  classical
  rw [p.left_rank,rank_sum,beforeCount_option,beforeCount_option]
  generalize newCoord m b a d e (.inl o) j = s
  simp only [newCoord,remoteCoord]
  by_cases h : 0<s <;> simp only [h,if_true,if_false] <;> omega

theorem full_bank [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) (o : O) (i : I) :
    (p.sum t).rowRank (newCoord m b a d e) (.inl o) (.inr (some i)) =
      thinRank (remoteCoord p m b o) (m o) (b o) a d i e :=
  full_transverse .. 

theorem separated_on_pivot (m b : O → ℝ) (v : Valid fun j => (oldSlopes m j,oldSlopes b j)) :
    Function.Injective (fun o => -b o/m o) := by
  intro o q eq
  by_contra ne
  have h := v.noTriple (some none) (some (some o)) (some (some q)) (by simp) (by simp)
    (by simpa using ne)
  apply h
  simpa [line,crossing,meet,abscissa,coord,oldSlopes,div_neg,neg_div] using eq

theorem full_copy [Fintype O] [Fintype I] (p : LineMatching O) (t : LineMatching (Option I))
    (m b : O → ℝ) (a d : I → ℝ) (v : Valid fun j => (oldSlopes m j,oldSlopes b j))
    (o q : O) (i : I) (same : 0<(-b o/m o)*(-b q/m q))
    (paired : beforeCount (fun h => -b h/m h) (-b o/m o)/2 =
      beforeCount (fun h => -b h/m h) (-b q/m q)/2)
    (even : Even (Nat.card (t.Others (some i)))) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      (p.sum t).rowRank (newCoord m b a d e) (.inr (some i)) (.inl o)/2 =
      (p.sum t).rowRank (newCoord m b a d e) (.inr (some i)) (.inl q)/2 := by
  classical
  let _ : DecidableEq (Option I) := Classical.decEq _
  let remote := fun h e => transverseAt m b a d h i e
  let model := fun k : t.Others (some i) => crossing a d (some i) k.val
  let near := fun k (e : ℝ) => e * model k
  have lim (h : O) : Tendsto (remote h) (𝓝[>] (0:ℝ)) (𝓝 (-b h/m h)) :=
    (LineReplacement.crossing_limit _ _ _ _ (v.slope (some h) none (by simp))).mono_left nhdsWithin_le_nhds
  have limN (k) : Tendsto (near k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun e : ℝ => e * model k) 0 := by fun_prop
    simpa [near] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have h := copied_side (fun h => -b h/m h) (separated_on_pivot m b v) remote lim near limN o q same paired (by rw [←Nat.card_eq_fintype_card]; exact even)
  filter_upwards [h] with e h
  rw [p.right_rank,p.right_rank]
  simp only [rank_sum] at h
  exact h

end EvenOrderGeometry.Normalized
