import TransverseRows

/-! A path in the graph of the replacement strands gives a path in the
actual retained-crossing graph of the whole arrangement. Rungs use an
inserted graph and bank joins use an old transverse. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology
variable {O I : Type}

def mixedDart (p : LineMatching O) (t : LineMatching (Option I)) (o : O) (i : I) : (p.sum t).Dart :=
  ⟨(.inl o,.inr (some i)),by simp [LineMatching.sum]⟩

theorem flip_twice {L : Type} (t : LineMatching L) (x : t.Dart) : t.flip (t.flip x) = x := by
  apply Subtype.ext; rfl

theorem join_on_other {L : Type} [Fintype L] (t : LineMatching L) (c : L → L → ℝ) (x y : t.Dart)
    (row : x.val.2=y.val.2) (different : x.val.1≠y.val.1)
    (rank : t.rowRank c x.val.2 x.val.1/2 = t.rowRank c y.val.2 y.val.1/2) :
    Relation.ReflTransGen (t.move c) x y := by
  have a : t.move c x (t.flip x) := Or.inl rfl
  have b : t.move c (t.flip x) (t.flip y) := Or.inr ⟨row,different,rank⟩
  have d : t.move c (t.flip y) y := Or.inl (flip_twice t y).symm
  exact ((Relation.ReflTransGen.single a).tail b).tail d

open Classical in
theorem full_bundle_connected [Fintype O] {r : ℕ}
    (p : LineMatching O) (t : LineMatching (Option (Fin r))) (m b : O → ℝ) (a d : Fin r → ℝ)
    (v : Valid fun j => (oldSlopes m j,oldSlopes b j)) (inc : StrictMono a) (odd : Odd r)
    (even : ∀ i : Fin r, Even (Nat.card (t.Others (some i)))) (gap : beforeCount (fun h => -b h/m h) 0%2=0)
    (o q : O) (diff : o ≠ q)
    (paired : beforeCount (fun h => -b h/m h) (-b o/m o)/2 =
      beforeCount (fun h => -b h/m h) (-b q/m q)/2)
    (opposite : (m o*direction (beforeCount (remoteCoord p m b o) (-b o/m o)))*
      (m q*direction (beforeCount (remoteCoord p m b q) (-b q/m q))) < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), let nc := newCoord m b a d e
      let port := fun x : Fin r × Bool => mixedDart p t (if x.2 then q else o) x.1
      ∀ x y, Relation.ReflTransGen ((p.sum t).move nc) (port x) (port y) := by
  classical
  have hm (u : O) : m u ≠ 0 := v.slope (some u) none (by simp)
  have hb (u : O) : b u ≠ 0 := v.offset (some u) none (by simp)
  have same := gap_separates_sides (fun u => -b u/m u) o q
    (fun u => div_ne_zero (neg_ne_zero.mpr (hb u)) (hm u)) gap paired
  have rung := Filter.eventually_all.mpr fun i : Fin r =>
    full_copy p t m b a d v o q i same paired (even i)
  have bundle := actual_bundle_connected (remoteCoord p m b o) (remoteCoord p m b q)
    (m o) (b o) (m q) (b q) a d inc odd (hm o) (hb o) (hm q) (hb q)
    (away_remote p m b v o) (away_remote p m b v q) same opposite
  filter_upwards [rung,bundle] with e run all
  let nc := newCoord m b a d e
  let port := fun x : Fin r × Bool => mixedDart p t (if x.2 then q else o) x.1
  let ranks : Bool → Fin r → ℕ := fun bank i => if bank then thinRank (remoteCoord p m b q)
    (m q) (b q) a d i e else thinRank (remoteCoord p m b o) (m o) (b o) a d i e
  change ∀ x y, Relation.ReflTransGen ((p.sum t).move nc) (port x) (port y)
  intro x y
  change ∀ x y, Relation.ReflTransGen (bundleEdges ranks) x y at all
  apply Relation.ReflTransGen.lift' port _ _ _ (all x y)
  rintro ⟨i,h⟩ ⟨j,g⟩ (⟨ij,hg⟩|⟨hg,ij,rank⟩)
  · change i=j at ij
    change h≠g at hg
    subst j
    cases h <;> cases g <;> try contradiction
    · exact join_on_other (p.sum t) nc _ _ rfl (fun eq => diff (Sum.inl.inj eq)) (run i)
    · exact join_on_other (p.sum t) nc _ _ rfl (fun eq => diff.symm (Sum.inl.inj eq)) (run i).symm
  · change h=g at hg
    change i≠j at ij
    subst g
    apply Relation.ReflTransGen.single
    refine Or.inr ⟨rfl,fun h => ij (Option.some.inj (Sum.inr.inj h)),?_⟩
    cases h <;> simp only [ranks,port,mixedDart,Bool.false_eq_true,if_false,if_true,nc,full_bank] at rank ⊢ <;> exact rank

end EvenOrderGeometry.Normalized
