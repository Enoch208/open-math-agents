import MarkedRanks

/-! The new marked support satisfies the opposite-continuation condition
on every side. Combined with the graph and omission tests, this closes
the four-line induction step. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O : Type} [Fintype O]

theorem local_continuations (f : Frame O) (i j : Fin 4) (diff : i≠j) : ∀ᶠ e in 𝓝[>] (0:ℝ),
    markedRank f e (.inr i)/2=markedRank f e (.inr j)/2 →
      (nextM f.m f.b e (.inr i)*direction (transverseRank f e (.inr i)))*
      (nextM f.m f.b e (.inr j)*direction (transverseRank f e (.inr j)))<0 := by
  filter_upwards [marked_local f i,marked_local f j,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e l r pos
  intro pair
  have gap : oldCut f %2=0 := f.gap
  rw [l.1,r.1] at pair
  have matched : modelIndex i/2=modelIndex j/2 := by omega
  have neq := modelTrans_opposite i j diff matched
  have di (n : ℕ) : direction (oldCut f+n)=direction n := by
    rw [direction_add]; simp [direction,gap]
  rw [l.2,r.2,di,di]
  change ((e*fiveA i.castSucc-e*fiveA 4)*direction (modelTrans i))*
    ((e*fiveA j.castSucc-e*fiveA 4)*direction (modelTrans j))<0
  have neg (k : Fin 4) : e*fiveA k.castSucc-e*fiveA 4<0 :=
    sub_neg.mpr (mul_lt_mul_of_pos_left (lower_five_slope k) pos)
  have product := mul_pos_of_neg_of_neg (neg i) (neg j)
  by_cases hi : modelTrans i%2=0 <;> by_cases hj : modelTrans j%2=0
  · omega
  · simp only [direction,hi,hj,if_true,if_false,mul_one]; nlinarith only [product]
  · simp only [direction,hi,hj,if_true,if_false,mul_one]; nlinarith only [product]
  · omega

theorem remote_continuations (f : Frame O) (o q : O) (diff : o≠q) : ∀ᶠ e in 𝓝[>] (0:ℝ),
    markedRank f e (.inl o)/2=markedRank f e (.inl q)/2 →
      (nextM f.m f.b e (.inl o)*direction (transverseRank f e (.inl o)))*
      (nextM f.m f.b e (.inl q)*direction (transverseRank f e (.inl q)))<0 := by
  by_cases old : oldIndex f o/2=oldIndex f q/2
  · have nz (h : O) : f.m h≠0 := f.valid.slope (some h) none (by simp)
    have away (h : O) : f.b h≠0 := f.valid.offset (some h) none (by simp)
    have h := preserves_opposite (remoteCoord f.matching f.m f.b o) (remoteCoord f.matching f.m f.b q)
      (f.m o) (f.b o) (f.m q) (f.b q) fiveA fiveD 4 (nz o) (away o) (nz q) (away q)
      (away_remote _ _ _ f.valid o) (away_remote _ _ _ f.valid q) fiveCenter.inc.injective (by decide)
      (f.opposite o q diff old)
    filter_upwards [h] with e ok
    intro _
    change ((f.m o-e*fiveA 4)*direction ((f.matching.sum fiveMatching).rowRank _ (.inl o) (.inr (some 4))))*
      ((f.m q-e*fiveA 4)*direction ((f.matching.sum fiveMatching).rowRank _ (.inl q) (.inr (some 4)))) < 0
    rw [full_bank,full_bank]; exact ok
  · exact (recover_old_side f o q).mono fun _ recover pair => (old (recover pair)).elim

theorem all_continuations (f : Frame O) : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ u v : Sum O (Fin 4), u≠v →
    markedRank f e u/2=markedRank f e v/2 →
    (nextM f.m f.b e u*direction (transverseRank f e u))*(nextM f.m f.b e v*direction (transverseRank f e v))<0 := by
  rw [Filter.eventually_all]; intro u; rw [Filter.eventually_all]; intro v
  by_cases h : u=v
  · exact Filter.Eventually.of_forall fun _ ne => (ne h).elim
  · rcases u with u|u <;> rcases v with v|v
    · exact (remote_continuations f u v (fun eq => h (congrArg Sum.inl eq))).mono fun _ w _ => w
    · exact (old_local_unpaired f u v).mono fun _ w _ pair => (w pair).elim
    · exact (old_local_unpaired f v u).mono fun _ w _ pair => (w pair.symm).elim
    · exact (local_continuations f u v (fun eq => h (congrArg Sum.inr eq))).mono fun _ w _ => w

theorem next_cut_parities (f : Frame O) : ∀ᶠ e in 𝓝[>] (0:ℝ),
    beforeCount (nextB f.m f.b e) 0%2=1 ∧
      beforeCount (fun u => -nextB f.m f.b e u/nextM f.m f.b e u) 0%2=0 := by
  have hm (o : O) : f.m o≠0 := f.valid.slope (some o) none (by simp)
  have hb (o : O) : f.b o≠0 := f.valid.offset (some o) none (by simp)
  filter_upwards [preserves_pivot_gap f.matching f.m f.b hm hb f.vertical f.gap,
    self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e gap pos
  let p := f.matching.sum fourMatch
  have cut := old_pivot_ranks p (nextM f.m f.b e) (nextB f.m f.b e)
  rw [←cut.1,←cut.2,next_rank _ _ _ e (ne_of_gt pos) _ _ (by simp),
    next_rank _ _ _ e (ne_of_gt pos) _ _ (by simp)]
  exact gap

set_option maxHeartbeats 1000000 in
theorem Frame.next_frame (f : Frame O) : Nonempty (Frame (Sum O (Fin 4))) := by
  have all := (next_valid f).and ((f.connected fiveCenter).and ((f.omission_test fiveCenter).and
    ((next_cut_parities f).and ((all_continuations f).and (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))))))
  obtain ⟨δ,hδ,good⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp all
  have positive : (0 : ℝ)<δ := hδ
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn positive
  let e : ℝ := q
  obtain ⟨valid,conn,safe,cuts,opp,pos⟩ := good ⟨hq,hq'⟩
  have ne : e≠0 := ne_of_gt hq
  let p := f.matching.sum fourMatch
  refine ⟨{
    matching := p
    m := nextM f.m f.b e
    b := nextB f.m f.b e
    valid := valid
    even := ?_
    conn := ?_
    safe := ?_
    vertical := cuts.1
    gap := cuts.2
    opposite := ?_ }⟩
  · rw [Fintype.card_sum,Fintype.card_fin]; exact f.even.add (by decide)
  · exact LineMatching.relabelConnected (p.sum axes) (f.matching.sum fiveMatching) nextLabels
      (next_mates f.matching) _ _ (next_order f.m f.b e ne) conn
  · exact LineMatching.relabelSafe (p.sum axes) (f.matching.sum fiveMatching) nextLabels
      (next_mates f.matching) _ _ (next_order f.m f.b e ne) safe
  · intro u v diff pair
    rw [next_marked_rank f e ne u,next_marked_rank f e ne v] at pair
    have h := opp u v diff pair
    rw [next_transverse_rank f e ne u,next_transverse_rank f e ne v]
    exact h

end EvenOrderGeometry.Normalized
