import RankReplacement

/-! The distinguished-line condition survives on each copy of every old side.
The new direction at an old transverse crossing differs from the old
direction by the parity of the chosen strand's slope rank. This factor is
the same at both ends and cancels in their sign product. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

theorem rank_reverse_sum {Y : Type} [Fintype Y] (a : Y → ℝ)
    (inj : Function.Injective a) (t : Y) :
    beforeCount a (a t) + (Finset.univ.filter (fun j => a t < a j)).card + 1 = Fintype.card Y := by
  classical
  let lo := Finset.univ.filter (fun i => a i<a t)
  let hi := Finset.univ.filter (fun i => a t<a i)
  have all : insert t (lo∪hi) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert,Finset.mem_union,lo,hi,Finset.mem_filter,Finset.mem_univ,
      true_and,iff_true]
    rcases lt_trichotomy (a x) (a t) with l|e|g
    · exact Or.inr (Or.inl l)
    · exact Or.inl (inj e)
    · exact Or.inr (Or.inr g)
  have notin : t ∉ lo∪hi := by simp [lo,hi]
  have d : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact lt_asymm (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  change lo.card + hi.card + 1 = _
  rw [← Finset.card_univ, ← all,Finset.card_insert_of_notMem notin,Finset.card_union_of_disjoint d]

theorem rank_scale_parity {Y : Type} [Fintype Y] (a : Y → ℝ) (inj : Function.Injective a)
    (odd : Odd (Fintype.card Y)) (s : ℝ) (nz : s ≠ 0) (t : Y) :
    beforeCount (fun i => a i*s) (a t*s)%2 = beforeCount a (a t)%2 := by
  rcases lt_or_gt_of_ne nz with neg | pos
  · have eq : beforeCount (fun i => a i*s) (a t*s) =
        (Finset.univ.filter (fun i => a t < a i)).card := by
      unfold beforeCount
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h; by_contra! g; exact (not_lt_of_ge (mul_le_mul_of_nonpos_right g neg.le)) h
      · intro h; exact mul_lt_mul_of_neg_right h neg
    have total := rank_reverse_sum a inj t
    obtain ⟨k,hk⟩ := odd
    rw [eq]; omega
  · have eq := rank_of_comparisons (fun i => a i*s) a (a t*s) (a t)
      (fun i => mul_lt_mul_iff_left₀ pos)
    rw [eq]

/-- Positive rank direction means increasing coordinate along the support. -/
def direction (k : ℕ) : ℝ := if k%2=0 then 1 else -1

theorem direction_add (i j : ℕ) : direction (i+j) = direction i*direction j := by
  rcases Nat.mod_two_eq_zero_or_one i with hi|hi <;> rcases Nat.mod_two_eq_zero_or_one j with hj|hj <;>
    simp [direction,Nat.add_mod,hi,hj]

theorem direction_square (i : ℕ) : direction i * direction i = 1 := by
  unfold direction; split <;> norm_num

/-- The sign of the neighbor's height is read at the crossing itself.
Here x and u are the common corner's and the next corner's abscissas on H,
z is their shared pivot ordinate at x, and m-h is the difference of slopes. -/
theorem continuation_sign (m h b d x u : ℝ) (rank : ℕ) (eq : m*x+b=h*x+d)
    (go : 0 < (u-x)*direction rank) :
    (0 < (m*u+b)-(h*u+d) ↔ 0 < (m-h)*direction rank) := by
  have ident : (m*u+b)-(h*u+d)=(m-h)*(u-x) := by linarith [eq]
  have identity : (m-h)*(u-x) = ((u-x)*direction rank)*((m-h)*direction rank) := by
    calc
      _ = ((u-x)*(m-h))*(direction rank*direction rank) := by rw [direction_square,mul_one]; ring
      _ = _ := by ring
  rw [ident,identity,mul_pos_iff_of_pos_left go]

noncomputable def thinRank {X Y : Type} [Fintype X] [Fintype Y]
    (outside : X → ℝ) (m b : ℝ) (a d : Y → ℝ) (t : Y) (e : ℝ) : ℕ :=
  let f j := (e^2*d j-b)/(m-e*a j)
  beforeCount (Sum.elim outside f) (f t)

theorem thin_direction {X Y : Type} [Fintype X] [Fintype Y]
    (outside : X → ℝ) (m b : ℝ) (a d : Y → ℝ) (t : Y)
    (hm : m ≠ 0) (hb : b ≠ 0) (away : ∀ i, outside i ≠ -b/m)
    (inj : Function.Injective a) (odd : Odd (Fintype.card Y)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), direction (thinRank outside m b a d t e) =
      direction (beforeCount outside (-b/m))*direction (beforeCount a (a t)) := by
  let s := (-b/m)/m
  have nz : s ≠ 0 := div_ne_zero (div_ne_zero (neg_ne_zero.mpr hb) hm) hm
  have factor (i : Y) : a i*(-b/m)/m = a i*s := mul_div_assoc _ _ _
  have ks : Function.Injective (fun i => a i*(-b/m)/m) := by
    intro i j eq
    change a i*(-b/m)/m = a j*(-b/m)/m at eq
    rw [factor i,factor j] at eq
    exact inj (mul_left_injective₀ nz eq)
  have par := rank_scale_parity a inj odd s nz t
  filter_upwards [transverse_cluster outside m b a d t hm away ks] with e calcRank
  change direction (beforeCount _ _) = _
  rw [calcRank,direction_add]
  have fn : (fun i => a i*(-b/m)/m) = (fun i => a i*s) := funext factor
  rw [fn,factor]
  unfold direction; rw [par]

/-- For the same inserted support, the two continuations of a copy of an
old side have opposite signs whenever its original continuations did. The
two ranks on the left are the ranks of actual line intersections at scale e. -/
theorem preserves_opposite {X Z Y : Type} [Fintype X] [Fintype Z] [Fintype Y]
    (left : X → ℝ) (right : Z → ℝ) (m b h c : ℝ) (a d : Y → ℝ) (t : Y)
    (hm : m ≠ 0) (hb : b ≠ 0) (hh : h ≠ 0) (hc : c ≠ 0)
    (awayL : ∀ i, left i ≠ -b/m) (awayR : ∀ i, right i ≠ -c/h)
    (inj : Function.Injective a) (odd : Odd (Fintype.card Y))
    (opp : (m*direction (beforeCount left (-b/m)))*(h*direction (beforeCount right (-c/h))) < 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      ((m-e*a t)*direction (thinRank left m b a d t e))*
        ((h-e*a t)*direction (thinRank right h c a d t e)) < 0 := by
  let l := direction (beforeCount left (-b/m))
  let r := direction (beforeCount right (-c/h))
  let s := direction (beforeCount a (a t))
  have sq : s*s=1 := direction_square _
  let f (e : ℝ) := ((m-e*a t)*(l*s))*((h-e*a t)*(r*s))
  have cont : ContinuousAt f 0 := by unfold f; fun_prop
  have neg : f 0 < 0 := by
    have val : f 0 = (m*l)*(h*r)*(s*s) := by simp [f]; ring
    rw [val,sq,mul_one]; exact opp
  have small := (cont.tendsto.eventually_lt tendsto_const_nhds neg).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [small,thin_direction left m b a d t hm hb awayL inj odd,
    thin_direction right h c a d t hh hc awayR inj odd] with e neg hl hr
  rw [hl,hr]; exact neg

end EvenOrderGeometry.Normalized
