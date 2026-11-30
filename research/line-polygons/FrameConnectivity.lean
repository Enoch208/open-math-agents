import ModelEnds
import TransverseAttachments

/-! From a marked arrangement to the connectivity and omission tests for
the entire enlarged arrangement. These conclusions quantify over all old
lines, all strands, and every new corner. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology Classical
variable {O : Type}

structure Frame (O : Type) [Fintype O] where
  matching : LineMatching O
  m : O → ℝ
  b : O → ℝ
  valid : Valid fun j => (oldSlopes m j,oldSlopes b j)
  even : Even (Fintype.card O)
  conn : ∀ x y, Relation.ReflTransGen ((matching.sum axes).move (oldCoord m b)) x y
  safe : (matching.sum axes).safe (oldCoord m b)
  vertical : beforeCount b 0%2=1
  gap : beforeCount (fun o => -b o/m o) 0%2=0
  opposite : ∀ o q : O, o≠q →
    beforeCount (fun h => -b h/m h) (-b o/m o)/2=beforeCount (fun h => -b h/m h) (-b q/m q)/2 →
    (m o*direction (beforeCount (remoteCoord matching m b o) (-b o/m o)))*
      (m q*direction (beforeCount (remoteCoord matching m b q) (-b q/m q))) < 0

noncomputable def Frame.enlarged [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) (e : ℝ) :=
  newCoord f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) e

theorem Frame.omission_test [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (f.matching.sum s.matching).safe (f.enlarged s e) :=
  replacement_safe f.matching s.matching f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid (by simpa using s.odd)
    f.safe f.vertical f.gap (model_safe _ _ _ s.checked)

theorem Frame.connected_copies [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ o (i j : Fin r), Relation.ReflTransGen
      ((f.matching.sum s.matching).move (f.enlarged s e))
      (mixedDart f.matching s.matching o i) (mixedDart f.matching s.matching o j) := by
  rw [Filter.eventually_all]; intro o
  obtain ⟨q,ne,pair⟩ := paired_port (fun h => -f.b h/f.m h) (separated_on_pivot _ _ f.valid) f.even o
  have h := full_bundle_connected f.matching s.matching f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.inc s.odd
    (fun i => s.evenLocal (some i)) f.gap o q ne pair (f.opposite o q ne pair)
  exact h.mono fun _ path i j => path (i,false) (j,false)

theorem Frame.center_covered [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x : s.matching.Dart, ∃ o, Relation.ReflTransGen
      ((f.matching.sum s.matching).move (f.enlarged s e)) (centralDart f.matching s.matching x)
      (verticalDart f.matching s.matching o) := by
  have zero (o : O) : f.b o≠0 := f.valid.offset (some o) none (by simp)
  have nz (o : O) : f.m o≠0 := f.valid.slope (some o) none (by simp)
  have inject : Function.Injective f.b := by
    intro o q eq
    by_contra ne
    exact f.valid.offset (some o) (some q) (by simpa using ne) eq
  obtain ⟨o,q,lo,hi,pair⟩ := vertical_ports f.b inject f.even zero f.vertical
  have h := splice_vertical f.matching s.matching f.m f.b s.lines s.walk s.checked nz zero
    f.gap s.first s.last s.keepFirst s.keepLast s.startRank s.endRank (s.evenLocal none) o q lo hi pair
  exact h.mono fun _ w x => ⟨o,w.2 x⟩

theorem transverse_darts (p : LineMatching O) (x : (p.sum axes).Dart) (o : O) (row : x.val.1=.inl o) :
    x = oldAxisDart p o true ∨ ∃ u, x = farDart p o u := by
  rcases x with ⟨⟨h,j⟩,ne,diff⟩
  change h=.inl o at row
  subst h
  rcases j with q|(_|_)
  · let u : p.Others o := ⟨q,fun a => ne (congrArg Sum.inl a.symm),fun a => diff (congrArg Sum.inl a)⟩
    exact Or.inr ⟨some u,Subtype.ext rfl⟩
  · exact Or.inr ⟨none,Subtype.ext rfl⟩
  · exact Or.inl (Subtype.ext rfl)

theorem axis_darts (p : LineMatching O) (x : (p.sum axes).Dart) (u : Bool) (row : x.val.1=.inr u) :
    ∃ o, x=(p.sum axes).flip (oldAxisDart p o u) := by
  rcases x with ⟨⟨h,j⟩,ne,diff⟩
  change h=.inr u at row
  subst h
  cases j with
  | inl o => exact ⟨o,Subtype.ext rfl⟩
  | inr v => cases u <;> cases v <;> first | exact (ne rfl).elim | exact (diff rfl).elim

theorem Frame.transverse_paths [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) (base : Fin r)
    (x y : (f.matching.sum axes).Dart) (o : O) (hx : x.val.1=.inl o) (hy : y.val.1=.inl o)
    (diff : x.val.2 ≠ y.val.2)
    (pair : (f.matching.sum axes).rowRank (oldCoord f.m f.b) x.val.1 x.val.2/2 =
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) y.val.1 y.val.2/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
      (liftDart f.matching s.matching base x) (liftDart f.matching s.matching base y) := by
  rcases transverse_darts f.matching x o hx with rfl|⟨i,rfl⟩ <;>
    rcases transverse_darts f.matching y o hy with rfl|⟨j,rfl⟩
  · exact (diff rfl).elim
  · obtain ⟨i,hit⟩ := port_edges f.matching s.matching base f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.inc s.odd o j pair
    filter_upwards [f.connected_copies s,hit] with e cp hit
    exact (cp o base i).tail hit
  · obtain ⟨j,hit⟩ := port_edges f.matching s.matching base f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.inc s.odd o i pair.symm
    filter_upwards [f.connected_copies s,hit] with e cp hit
    exact reverse_path _ _ ((cp o base j).tail hit)
  · exact (far_edges f.matching s.matching base f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.odd o i j diff pair).mono
      fun _ h => Relation.ReflTransGen.single h

theorem Frame.pivot_path [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) (base : Fin r)
    (o q : O) (different : o≠q)
    (pair : beforeCount (fun h => -f.b h/f.m h) (-f.b o/f.m o)/2 =
      beforeCount (fun h => -f.b h/f.m h) (-f.b q/f.m q)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
      (mixedDart f.matching s.matching o base) (mixedDart f.matching s.matching q base) :=
  (full_bundle_connected f.matching s.matching f.m f.b (fun i => (s.lines i).1) (fun i => (s.lines i).2) f.valid s.inc s.odd
    (fun i => s.evenLocal (some i)) f.gap o q different pair (f.opposite o q different pair)).mono
    fun _ h => h (base,false) (base,true)

theorem Frame.vertical_path [Fintype O] {r : ℕ} (f : Frame O) (s : Center r)
    (o q : O) (different : o≠q) (pair : beforeCount f.b (f.b o)/2=beforeCount f.b (f.b q)/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
      (verticalDart f.matching s.matching o) (verticalDart f.matching s.matching q) := by
  have zero (o : O) : f.b o≠0 := f.valid.offset (some o) none (by simp)
  have nz (o : O) : f.m o≠0 := f.valid.slope (some o) none (by simp)
  by_cases same : 0 < f.b o ↔ 0 < f.b q
  · filter_upwards [vertical_intact f.matching s.matching f.m f.b
      (fun i => (s.lines i).1) (fun i => (s.lines i).2) o q zero (s.evenLocal none) same pair] with e rank
    exact join_on_other _ _ _ _ rfl (fun h => different (Sum.inl.inj h)) rank
  · have cross (u w : O) (l : f.b u<0) (h : 0<f.b w) (p : beforeCount f.b (f.b u)/2=beforeCount f.b (f.b w)/2) :=
      splice_vertical f.matching s.matching f.m f.b s.lines s.walk s.checked nz zero f.gap
        s.first s.last s.keepFirst s.keepLast s.startRank s.endRank (s.evenLocal none) u w l h p
    rcases lt_or_gt_of_ne (zero o) with l|l <;> rcases lt_or_gt_of_ne (zero q) with h|h
    · exact (same (iff_of_false (not_lt.mpr l.le) (not_lt.mpr h.le))).elim
    · exact (cross o q l h pair).mono fun _ w => w.1
    · exact (cross q o h l pair.symm).mono fun _ w => reverse_path _ _ w.1
    · exact (same (iff_of_true l h)).elim

theorem old_axis_rank [Fintype O] (p : LineMatching O) (m b : O → ℝ) (o : O) (u : Bool) :
    (p.sum axes).rowRank (oldCoord m b) (.inr u) (.inl o) =
      if u then beforeCount (fun h => -b h/m h) (-b o/m o) else beforeCount b (b o) := by
  rw [p.right_rank,bool_no_partners,add_zero]
  cases u <;> rfl

theorem Frame.paired_path [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) (base : Fin r)
    (x y : (f.matching.sum axes).Dart) (row : x.val.1=y.val.1) (different : x.val.2≠y.val.2)
    (pair : (f.matching.sum axes).rowRank (oldCoord f.m f.b) x.val.1 x.val.2/2 =
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) y.val.1 y.val.2/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
      (liftDart f.matching s.matching base x) (liftDart f.matching s.matching base y) := by
  cases eq : x.val.1 with
  | inl o => exact f.transverse_paths s base x y o eq (row.symm.trans eq) different pair
  | inr u =>
    obtain ⟨o,rfl⟩ := axis_darts f.matching x u eq
    obtain ⟨q,rfl⟩ := axis_darts f.matching y u (row.symm.trans eq)
    have ne : o≠q := fun h => different (congrArg Sum.inl h)
    change (f.matching.sum axes).rowRank (oldCoord f.m f.b) (.inr u) (.inl o)/2 =
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) (.inr u) (.inl q)/2 at pair
    rw [old_axis_rank,old_axis_rank] at pair
    cases u with
    | false => exact (f.vertical_path s o q ne pair).mono fun _ h => flipped_path _ _ h
    | true => exact (f.pivot_path s base o q ne pair).mono fun _ h => flipped_path _ _ h

theorem Frame.connected [Fintype O] {r : ℕ} (f : Frame O) (s : Center r) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ x y, Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e)) x y := by
  classical
  let base := s.first
  have edge (x y : (f.matching.sum axes).Dart) : ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∀ (row : x.val.1=y.val.1) (different : x.val.2≠y.val.2),
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) x.val.1 x.val.2/2 =
        (f.matching.sum axes).rowRank (oldCoord f.m f.b) y.val.1 y.val.2/2 →
      Relation.ReflTransGen ((f.matching.sum s.matching).move (f.enlarged s e))
        (liftDart f.matching s.matching base x) (liftDart f.matching s.matching base y) := by
    by_cases h : x.val.1=y.val.1 ∧ x.val.2≠y.val.2 ∧
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) x.val.1 x.val.2/2 =
      (f.matching.sum axes).rowRank (oldCoord f.m f.b) y.val.1 y.val.2/2
    · exact (f.paired_path s base x y h.1 h.2.1 h.2.2).mono fun _ w _ _ _ => w
    · exact Filter.Eventually.of_forall fun _ a b c => (h ⟨a,b,c⟩).elim
  have all := Filter.eventually_all.mpr fun x => Filter.eventually_all.mpr (edge x)
  filter_upwards [f.connected_copies s,f.center_covered s,all] with e copies center edges
  exact assemble_cycle f.matching s.matching base _ _ f.conn (fun o i => copies o i base) center edges

end EvenOrderGeometry.Normalized
