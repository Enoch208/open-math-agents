import RecenterFrame

/-! The row of the new marked support consists of the old left endpoints,
four local endpoints, and the old right endpoints. The left portion has
even cardinality. Thus a pair of consecutive retained points is either a
copy of an old side, or belongs entirely to the local model. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O : Type} [Fintype O]

noncomputable def oldX (f : Frame O) (o : O) := -f.b o / f.m o
noncomputable def oldIndex (f : Frame O) (o : O) := beforeCount (oldX f) (oldX f o)
noncomputable def oldCut (f : Frame O) := beforeCount (oldX f) 0

def expandedLabel : Sum O (Fin 4) → Sum O (Option (Fin 5))
  | .inl o => .inl o
  | .inr i => .inr (some i.castSucc)

noncomputable def markedRank (f : Frame O) (e : ℝ) (u : Sum O (Fin 4)) :=
  (f.matching.sum fiveMatching).rowRank (newCoord f.m f.b fiveA fiveD e) (.inr (some 4)) (expandedLabel u)
noncomputable def transverseRank (f : Frame O) (e : ℝ) (u : Sum O (Fin 4)) :=
  (f.matching.sum fiveMatching).rowRank (newCoord f.m f.b fiveA fiveD e) (expandedLabel u) (.inr (some 4))

def modelIndex (i : Fin 4) := rationalRank fiveMatching.mate (rationalCoord fiveRational) (some 4) (some i.castSucc)
def modelTrans (i : Fin 4) := rationalRank fiveMatching.mate (rationalCoord fiveRational) (some i.castSucc) (some 4)

theorem modelIndex_lt : ∀ i, modelIndex i<4 := by decide +kernel
theorem modelTrans_opposite : ∀ i j, i≠j → modelIndex i/2=modelIndex j/2 → modelTrans i%2 ≠ modelTrans j%2 := by decide +kernel
theorem lower_five_slope (i : Fin 4) : fiveA i.castSucc < fiveA 4 := by
  exact fiveCenter.inc (Fin.castSucc_lt_last i)

theorem next_marked_rank (f : Frame O) (e : ℝ) (pos : e≠0) (u : Sum O (Fin 4)) :
    beforeCount (fun v => -nextB f.m f.b e v / nextM f.m f.b e v) (-nextB f.m f.b e u/nextM f.m f.b e u) =
      markedRank f e u := by
  let p := f.matching.sum fourMatch
  have h := next_rank f.matching f.m f.b e pos (.inr true) (.inl u) (by simp)
  rw [old_axis_rank] at h
  cases u <;> exact h

theorem beforeCount_instances {A : Type} (u v : Fintype A) (f : A → ℝ) (x : ℝ) :
    @beforeCount A u f x = @beforeCount A v f x := by rw [Subsingleton.elim u v]

theorem next_transverse_rank (f : Frame O) (e : ℝ) (pos : e≠0) (u : Sum O (Fin 4))
    (points : Fintype (Option ((f.matching.sum fourMatch).Others u))) :
    @beforeCount _ points (remoteCoord (f.matching.sum fourMatch) (nextM f.m f.b e) (nextB f.m f.b e) u)
      (-nextB f.m f.b e u / nextM f.m f.b e u) = transverseRank f e u := by
  have h := next_rank f.matching f.m f.b e pos (.inl u) (.inr true) (by simp)
  rw [old_transverse] at h
  simp only [oldCoord,lt_irrefl,if_false,add_zero] at h
  cases u <;> apply Eq.trans (beforeCount_instances _ _ _ _) <;> exact h

theorem marked_remote (f : Frame O) (o : O) : ∀ᶠ e in 𝓝[>] (0:ℝ), markedRank f e (.inl o) =
    oldIndex f o + if 0<oldX f o then 4 else 0 := by
  classical
  let _ : DecidableEq (Option (Fin 5)) := Classical.decEq _
  let rs := fun h (e : ℝ) => transverseAt f.m f.b fiveA fiveD h 4 e
  let model := fun j : fiveMatching.Others (some 4) => crossing fiveA fiveD (some 4) j.val
  let ls := fun j (e : ℝ) => e * model j
  have lim (h : O) : Tendsto (rs h) (𝓝[>] (0:ℝ)) (𝓝 (oldX f h)) :=
    (LineReplacement.crossing_limit _ _ _ _ (f.valid.slope (some h) none (by simp))).mono_left nhdsWithin_le_nhds
  have limN (j) : Tendsto (ls j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : ContinuousAt (fun e : ℝ => e * model j) 0 := by fun_prop
    simpa [ls] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have nz : oldX f o≠0 := div_ne_zero (neg_ne_zero.mpr (f.valid.offset (some o) none (by simp))) (f.valid.slope (some o) none (by simp))
  have card : Fintype.card (fiveMatching.Others (some 4))=4 := by rw [←Nat.card_eq_fintype_card,retained_count]; decide
  filter_upwards [rank_on_copy (oldX f) (separated_on_pivot _ _ f.valid) rs lim ls limN o nz] with e h
  rw [rank_sum,card] at h
  unfold markedRank
  rw [LineMatching.right_rank]
  exact h

theorem marked_local (f : Frame O) (i : Fin 4) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), markedRank f e (.inr i) = oldCut f + modelIndex i ∧
      transverseRank f e (.inr i) = oldCut f + modelTrans i := by
  have hm (o : O) : f.m o≠0 := f.valid.slope (some o) none (by simp)
  have hb (o : O) : f.b o≠0 := f.valid.offset (some o) none (by simp)
  filter_upwards [central_rank f.matching fiveMatching f.m f.b fiveA fiveD hm hb (some 4) (some i.castSucc),
    central_rank f.matching fiveMatching f.m f.b fiveA fiveD hm hb (some i.castSucc) (some 4)] with e l r
  have eq (u v : Option (Fin 5)) : fiveMatching.rowRank (crossing fiveA fiveD) u v =
      rationalRank fiveMatching.mate (rationalCoord fiveRational) u v := model_rank fiveMatching fiveRational _ _
  rw [eq] at l r
  exact ⟨l,r⟩

theorem remote_position (f : Frame O) (o : O) :
    (0<oldX f o → oldCut f ≤ oldIndex f o) ∧ (¬0<oldX f o → oldIndex f o < oldCut f) := by
  have nz : oldX f o≠0 := div_ne_zero (neg_ne_zero.mpr (f.valid.offset (some o) none (by simp))) (f.valid.slope (some o) none (by simp))
  exact ⟨fun h => beforeCount_monotone _ h.le,fun h => beforeCount_lt_at _ o _ (lt_of_le_of_ne (le_of_not_gt h) nz)⟩

theorem old_local_unpaired (f : Frame O) (o : O) (i : Fin 4) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), markedRank f e (.inl o)/2 ≠ markedRank f e (.inr i)/2 := by
  filter_upwards [marked_remote f o,marked_local f i] with e l r
  rw [l,r.1]
  have gap : oldCut f%2=0 := f.gap
  have small := modelIndex_lt i
  by_cases h : 0<oldX f o
  · have p := (remote_position f o).1 h
    simp only [h,if_true]; omega
  · have p := (remote_position f o).2 h
    simp only [h,if_false,add_zero]; omega

theorem recover_old_side (f : Frame O) (o q : O) : ∀ᶠ e in 𝓝[>] (0:ℝ),
    markedRank f e (.inl o)/2=markedRank f e (.inl q)/2 → oldIndex f o/2=oldIndex f q/2 := by
  filter_upwards [marked_remote f o,marked_remote f q] with e l r
  rw [l,r]
  rcases remote_position f o with ⟨ol,or'⟩
  rcases remote_position f q with ⟨ql,qr⟩
  by_cases a : 0<oldX f o <;> by_cases b : 0<oldX f q
  · simp only [a,b,if_true]; omega
  · have ao := ol a; have bq := qr b
    simp only [a,b,if_true,if_false,add_zero]; omega
  · have ao := or' a; have bq := ql b
    simp only [a,b,if_true,if_false,add_zero]; omega
  · simp only [a,b,if_false,add_zero]; omega

end EvenOrderGeometry.Normalized
