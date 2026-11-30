import FrameConnectivity
import RelabelRanks

/-! Relabel and shear the five-line replacement at its new marked support.
All ranks in the recentered geometry refer to the same physical crossings as
before the shear. The four local transversals retain their original matching. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O : Type}

def fourMatch : LineMatching (Fin 4) where
  mate := ![2,3,0,1]
  inv := by unfold Function.Involutive; decide
  free := by decide

def nextGraphs : Option (Sum O (Fin 4)) ≃ Sum O (Fin 5) where
  toFun
    | none => .inr (Fin.last 4)
    | some (.inl o) => .inl o
    | some (.inr i) => .inr i.castSucc
  invFun
    | .inl o => some (.inl o)
    | .inr j => Fin.lastCases none (fun k => some (.inr k)) j
  left_inv := by
    rintro (_|(o|i))
    · rfl
    · rfl
    · simp
  right_inv := by
    rintro (o|i)
    · rfl
    · induction i using Fin.lastCases with
      | last => rfl
      | cast i => simp

def nextLabels : Sum (Sum O (Fin 4)) Bool ≃ Sum O (Option (Fin 5)) :=
  oldLabel.trans (nextGraphs.optionCongr.trans newLabel.symm)

theorem next_mates (p : LineMatching O) (x : Sum (Sum O (Fin 4)) Bool) :
    nextLabels (((p.sum fourMatch).sum axes).mate x) =
      (p.sum fiveMatching).mate (nextLabels x) := by
  rcases x with (o|i)|(_|_)
  · rfl
  · fin_cases i <;> rfl
  · rfl
  · rfl

noncomputable def fiveA (i : Fin 5) : ℝ := (fiveRational i).1
noncomputable def fiveD (i : Fin 5) : ℝ := (fiveRational i).2
noncomputable def enlargedCoeff (m b : O → ℝ) (e : ℝ) : Sum O (Fin 5) → Coeff :=
  replace (fun o => (m o,b o)) (fun i => (fiveA i,fiveD i)) e

noncomputable def nextCoeff (m b : O → ℝ) (e : ℝ) (j : Sum O (Fin 4)) : Coeff :=
  let c := enlargedCoeff m b e
  ( (c (nextGraphs (some j))).1-(c (.inr 4)).1, (c (nextGraphs (some j))).2-(c (.inr 4)).2 )

noncomputable def nextM (m b : O → ℝ) (e : ℝ) (j : Sum O (Fin 4)) := (nextCoeff m b e j).1
noncomputable def nextB (m b : O → ℝ) (e : ℝ) (j : Sum O (Fin 4)) := (nextCoeff m b e j).2

theorem next_slope (m b : O → ℝ) (e : ℝ) :
    oldSlopes (nextM m b e) = fun j => (enlargedCoeff m b e (nextGraphs j)).1-(enlargedCoeff m b e (.inr 4)).1 := by
  funext j
  cases j with
  | none => simp [oldSlopes,nextGraphs]
  | some j => rfl

theorem next_offset (m b : O → ℝ) (e : ℝ) :
    oldSlopes (nextB m b e) = fun j => (enlargedCoeff m b e (nextGraphs j)).2-(enlargedCoeff m b e (.inr 4)).2 := by
  funext j
  cases j with
  | none => simp [oldSlopes,nextGraphs]
  | some j => rfl

theorem next_valid [Fintype O] (f : Frame O) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Valid fun j => (oldSlopes (nextM f.m f.b e) j,oldSlopes (nextB f.m f.b e) j) := by
  let old := fun j => (oldSlopes f.m j,oldSlopes f.b j)
  filter_upwards [eventually_valid old (fun j => (fiveA j,fiveD j)) f.valid rfl fiveCenter.valid] with e h
  let c := enlargedCoeff f.m f.b e
  rw [next_slope,next_offset]
  exact (h.shear (c (.inr 4)).1 (c (.inr 4)).2).relabel nextGraphs nextGraphs.injective

theorem crossing_map {G H : Type} (l : H ≃ G) (m b : G → ℝ) (i j : Option H) :
    crossing (fun h => m (l h)) (fun h => b (l h)) i j = crossing m b (l.optionCongr i) (l.optionCongr j) := by
  cases i <;> cases j <;> rfl

theorem next_order (m b : O → ℝ) (e : ℝ) (pos : e≠0) (i j k : Sum (Sum O (Fin 4)) Bool) (ij : i≠j) (ik : i≠k) :
    oldCoord (nextM m b e) (nextB m b e) i j < oldCoord (nextM m b e) (nextB m b e) i k ↔
    newCoord m b fiveA fiveD e (nextLabels i) (nextLabels j) < newCoord m b fiveA fiveD e (nextLabels i) (nextLabels k) := by
  rw [oldCoord_eq,oldCoord_eq,next_slope,next_offset,newCoord_eq _ _ _ _ e pos,newCoord_eq _ _ _ _ e pos]
  let c := enlargedCoeff m b e
  let l : Sum (Sum O (Fin 4)) Bool ≃ Option (Sum O (Fin 5)) := oldLabel.trans nextGraphs.optionCongr
  have pull (x : Sum (Sum O (Fin 4)) Bool) :
      crossing (fun h => (c (nextGraphs h)).1-(c (.inr 4)).1) (fun h => (c (nextGraphs h)).2-(c (.inr 4)).2) (oldLabel i) (oldLabel x) =
      crossing (fun h => (c h).1-(c (.inr 4)).1) (fun h => (c h).2-(c (.inr 4)).2) (l i) (l x) :=
    crossing_map nextGraphs (fun h => (c h).1-(c (.inr 4)).1) (fun h => (c h).2-(c (.inr 4)).2) (oldLabel i) (oldLabel x)
  rw [pull j,pull k]
  have w (x : Sum (Sum O (Fin 4)) Bool) : newLabel (nextLabels x) = l x := newLabel.apply_symm_apply _
  rw [w,w,w]
  exact shear_order (fun h => (c h).1) (fun h => (c h).2) _ _ (l i) (l j) (l k) (l.injective.ne ij) (l.injective.ne ik)

theorem next_rank [Fintype O] (p : LineMatching O) (m b : O → ℝ) (e : ℝ) (pos : e≠0)
    (i j : Sum (Sum O (Fin 4)) Bool) (ne : i≠j) :
    ((p.sum fourMatch).sum axes).rowRank (oldCoord (nextM m b e) (nextB m b e)) i j =
      (p.sum fiveMatching).rowRank (newCoord m b fiveA fiveD e) (nextLabels i) (nextLabels j) :=
  LineMatching.relabelRank _ _ nextLabels (next_mates p) _ _ (next_order m b e pos) i j ne

end EvenOrderGeometry.Normalized
