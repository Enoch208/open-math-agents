import PivotContinuations

/-! Each side of the old distinguished line lifts to a connected bundle.
The copied sides and transverse joins are selected by the actual intersection
ranks. In particular this proves that there is a path between any two points
of the bundle, for arbitrarily many pre-existing lines. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem moving_rank {O T : Type} [Fintype O] {l : Filter T}
    (x : O → ℝ) (inj : Function.Injective x) (far : O → T → ℝ)
    (lim : ∀ i, Tendsto (far i) l (𝓝 (x i))) (j : O) :
    ∀ᶠ e in l, beforeCount (fun i => far i e) (far j e) = beforeCount x (x j) := by
  apply eventually_rank
  intro i; by_cases same : i=j
  · subst i; simp
  · exact eventually_comparison (lim i) (lim j) (inj.ne same)

theorem rank_on_copy {O C T : Type} [Fintype O] [Fintype C] {l : Filter T}
    (x : O → ℝ) (inj : Function.Injective x) (far : O → T → ℝ)
    (lim : ∀ i, Tendsto (far i) l (𝓝 (x i))) (cluster : C → T → ℝ)
    (inside : ∀ i, Tendsto (cluster i) l (𝓝 0)) (j : O) (nz : x j ≠ 0) :
    ∀ᶠ e in l, beforeCount (Sum.elim (fun i => far i e) (fun k => cluster k e)) (far j e) =
      beforeCount x (x j) + if 0 < x j then Fintype.card C else 0 := by
  have part := eventually_rank cluster (fun _ => 0) (far j) (x j)
    (fun i => eventually_comparison (inside i) (lim j) nz.symm)
  filter_upwards [moving_rank x inj far lim j,part] with e hx hc
  rw [rank_sum,hx,hc,rank_constant]

/-- A side with endpoints on the same side of the cluster center is selected
on each inserted line, because the intervening local block has even length. -/
theorem copied_side {O C T : Type} [Fintype O] [Fintype C] {l : Filter T}
    (x : O → ℝ) (inj : Function.Injective x) (far : O → T → ℝ)
    (lim : ∀ i, Tendsto (far i) l (𝓝 (x i))) (cluster : C → T → ℝ)
    (inside : ∀ i, Tendsto (cluster i) l (𝓝 0)) (i j : O) (sameSide : 0 < x i*x j)
    (paired : beforeCount x (x i)/2 = beforeCount x (x j)/2) (even : Even (Fintype.card C)) :
    ∀ᶠ e in l, let row := Sum.elim (fun o => far o e) (fun k => cluster k e)
               beforeCount row (far i e)/2 = beforeCount row (far j e)/2 := by
  obtain ⟨z,hz⟩ := even
  have a : x i ≠ 0 := left_ne_zero_of_mul (ne_of_gt sameSide)
  have b : x j ≠ 0 := right_ne_zero_of_mul (ne_of_gt sameSide)
  filter_upwards [rank_on_copy x inj far lim cluster inside i a,
    rank_on_copy x inj far lim cluster inside j b] with e hi hj
  dsimp only
  rw [hi,hj]
  rcases mul_pos_iff.mp sameSide with ⟨l,r⟩|⟨l,r⟩
  · simp only [l,r,if_true,hz]; omega
  · simp only [not_lt.mpr l.le,not_lt.mpr r.le,if_false,add_zero]; exact paired

noncomputable def strandIndex {r : ℕ} (s : ℝ) (i : Fin r) : ℕ :=
  if 0 < s then i.val else r-1-i.val

theorem slope_rank {r : ℕ} (a : Fin r → ℝ) (inc : StrictMono a)
    (s : ℝ) (nz : s ≠ 0) (i : Fin r) :
    beforeCount (fun j => a j*s) (a i*s) = strandIndex s i := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · have eq : beforeCount (fun j => a j*s) (a i*s) =
        (Finset.univ.filter (fun j => a i < a j)).card := by
      unfold beforeCount
      congr 1
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h; by_contra! g; exact (not_lt_of_ge (mul_le_mul_of_nonpos_right g neg.le)) h
      · intro h; exact mul_lt_mul_of_neg_right h neg
    have total := rank_reverse_sum a inc.injective i
    rw [beforeCount_entry a inc,Fintype.card_fin] at total
    rw [eq]; simp only [strandIndex,not_lt.mpr neg.le,if_false]; omega
  · rw [rank_of_comparisons (fun j => a j*s) a (a i*s) (a i)
      (fun j => mul_lt_mul_iff_left₀ pos),beforeCount_entry a inc]
    simp [strandIndex,pos]

theorem bank_ranks {X : Type} [Fintype X] {r : ℕ} (outside : X → ℝ)
    (m b : ℝ) (a d : Fin r → ℝ) (inc : StrictMono a)
    (hm : m ≠ 0) (hb : b ≠ 0) (away : ∀ i, outside i ≠ -b/m) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, thinRank outside m b a d i e =
      beforeCount outside (-b/m) + strandIndex ((-b/m)/m) i := by
  let s := (-b/m)/m
  have nz : s ≠ 0 := div_ne_zero (div_ne_zero (neg_ne_zero.mpr hb) hm) hm
  have fn : (fun j => a j*(-b/m)/m) = (fun j => a j*s) := funext fun _ => mul_div_assoc _ _ _
  have inj : Function.Injective (fun j => a j*(-b/m)/m) := by
    rw [fn]; exact (mul_left_injective₀ nz).comp inc.injective
  rw [Filter.eventually_all]
  intro i; filter_upwards [transverse_cluster outside m b a d i hm away inj] with e h
  change beforeCount _ _ = _
  rw [h,fn,mul_div_assoc,slope_rank a inc _ nz]

theorem connector {r : ℕ} (odd : Odd r) (s : ℝ) (nz : s ≠ 0)
    (u : ℕ) (i j : Fin r) (step : i.val+1=j.val) :
    (u+strandIndex s i)/2 = (u+strandIndex s j)/2 ↔ 0 < s*direction (u+i.val) := by
  have hj := j.isLt
  obtain ⟨k,hk⟩ := odd
  rcases lt_or_gt_of_ne nz with neg|pos <;> by_cases z : (u+i.val)%2=0
  · simp [strandIndex,direction,z,not_lt.mpr neg.le]; omega
  · simp [strandIndex,not_lt.mpr neg.le,direction,z,neg]; omega
  · simp [strandIndex,pos,direction,z]; omega
  · simp [strandIndex,pos,direction,z,not_lt.mpr pos.le]; omega

/-- Rungs connect the two ends of each copy. One connecting bank for each
two successive copies already suffices for connectivity. -/
theorem ladder_reachable {r : ℕ} (R : Fin r × Bool → Fin r × Bool → Prop)
    (sym : ∀ x y, R x y → R y x) (rung : ∀ i, R (i,false) (i,true))
    (bridge : ∀ i j : Fin r, i.val+1=j.val → ∃ b, R (i,b) (j,b)) :
    ∀ x y, Relation.ReflTransGen R x y := by
  have within (i : Fin r) (b d : Bool) : Relation.ReflTransGen R (i,b) (i,d) := by
    cases b <;> cases d
    · exact .refl
    · exact .single (rung _)
    · exact .single (sym _ _ (rung _))
    · exact .refl
  rintro ⟨i,b⟩ ⟨j,d⟩
  have positive := Nat.zero_lt_of_lt i.isLt
  let start : Fin r := ⟨0,positive⟩
  have path (k : ℕ) (hk : k<r) : Relation.ReflTransGen R (start,false) (⟨k,hk⟩,false) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      let prev : Fin r := ⟨k,by omega⟩
      let next : Fin r := ⟨k+1,hk⟩
      obtain ⟨side,edge⟩ := bridge prev next rfl
      exact (((ih prev.isLt).trans (within prev false side)).tail edge).trans (within next side false)
  have rev {x y} (p : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head (sym _ _ e)
  exact ((within i b false).trans (rev (path i.val i.isLt))).trans
    ((path j.val j.isLt).trans (within j false d))

def bundleEdges {r : ℕ} (rank : Bool → Fin r → ℕ) (p q : Fin r × Bool) : Prop :=
  (p.1=q.1 ∧ p.2≠q.2) ∨
    (p.2=q.2 ∧ p.1≠q.1 ∧ rank p.2 p.1/2=rank q.2 q.1/2)

theorem bundle_by_ranks {r : ℕ} (odd : Odd r) (s t : ℝ) (u v : ℕ)
    (opposite : (s*direction u)*(t*direction v)<0)
    (rank : Bool → Fin r → ℕ) (left : ∀ i, rank false i=u+strandIndex s i)
    (right : ∀ i, rank true i=v+strandIndex t i) :
    ∀ p q, Relation.ReflTransGen (bundleEdges rank) p q := by
  have hs : s ≠ 0 := by intro eq; simp [eq] at opposite
  have ht : t ≠ 0 := by intro eq; simp [eq] at opposite
  apply ladder_reachable
  · rintro ⟨i,b⟩ ⟨j,c⟩ (⟨eq,ne⟩|⟨eq,ne,same⟩)
    · exact Or.inl ⟨eq.symm,ne.symm⟩
    · exact Or.inr ⟨eq.symm,ne.symm,same.symm⟩
  · exact fun _ => Or.inl ⟨rfl,Bool.false_ne_true⟩
  · intro i j inc
    have ne : i ≠ j := by intro h; rw [h] at inc; omega
    have prod : (s*direction (u+i.val))*(t*direction (v+i.val))<0 := by
      rw [direction_add,direction_add]
      have eq : (s*(direction u*direction i.val))*(t*(direction v*direction i.val)) =
          (s*direction u)*(t*direction v)*(direction i.val*direction i.val) := by ring
      rwa [eq,direction_square,mul_one]
    rcases mul_neg_iff.mp prod with h|h
    · refine ⟨false,Or.inr ⟨rfl,ne,?_⟩⟩
      change rank false i/2=rank false j/2
      rw [left,left]; exact (connector odd s hs u i j inc).mpr h.1
    · refine ⟨true,Or.inr ⟨rfl,ne,?_⟩⟩
      change rank true i/2=rank true j/2
      rw [right,right]; exact (connector odd t ht v i j inc).mpr h.2

/-- The connectivity conclusion now uses the ranks of the intersections of
two actual transverse lines with every inserted straight line. -/
theorem actual_bundle_connected {X Z : Type} [Fintype X] [Fintype Z] {r : ℕ}
    (left : X → ℝ) (right : Z → ℝ) (m b h c : ℝ) (a d : Fin r → ℝ) (inc : StrictMono a)
    (odd : Odd r) (hm : m ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0)
    (awayL : ∀ i, left i ≠ -b/m) (awayR : ∀ i, right i ≠ -c/h)
    (sameSide : 0 < (-b/m)*(-c/h))
    (opposite : (m*direction (beforeCount left (-b/m)))*(h*direction (beforeCount right (-c/h)))<0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), let rank : Bool → Fin r → ℕ := fun bank i =>
      if bank then thinRank right h c a d i e else thinRank left m b a d i e
      ∀ p q, Relation.ReflTransGen (bundleEdges rank) p q := by
  filter_upwards [bank_ranks left m b a d inc hm hb awayL,bank_ranks right h c a d inc hh hc awayR]
    with e l rr
  apply bundle_by_ranks odd ((-b/m)/m) ((-c/h)/h) _ _ _ _ l rr
  let dl := direction (beforeCount left (-b/m))
  let dr := direction (beforeCount right (-c/h))
  have eq : ((-b/m/m)*dl)*((-c/h/h)*dr) =
      (((-b/m)*(-c/h))/(m*h)^2)*((m*dl)*(h*dr)) := by field_simp
  rw [eq]; exact mul_neg_of_pos_of_neg (div_pos sameSide (sq_pos_of_ne_zero (mul_ne_zero hm hh))) opposite

end EvenOrderGeometry.Normalized
