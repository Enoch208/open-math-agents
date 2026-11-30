import NormalizedLines

/-! General position is preserved by a thin replacement at the intersection
of the horizontal and vertical axes. The small positive scale is common to
all lines and can be chosen rational. -/

namespace EvenOrderGeometry.Normalized

open Filter Topology
abbrev Coeff := ℝ × ℝ

def determinant (p q r : Coeff) : ℝ :=
  (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

/-- General position of the lines y=m*x+b together with the vertical axis.
A triple of graphs is concurrent exactly when its three coefficient pairs are
collinear. Distinct intercepts handle triples containing the vertical axis. -/
structure Valid {G : Type} (c : G → Coeff) : Prop where
  slope : ∀ i j, i ≠ j → (c i).1 ≠ (c j).1
  offset : ∀ i j, i ≠ j → (c i).2 ≠ (c j).2
  triple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → determinant (c i) (c j) (c k) ≠ 0

theorem det_cycle (p q r : Coeff) : determinant p q r = determinant q r p := by
  unfold determinant; ring

theorem det_swap (p q r : Coeff) : determinant p r q = -determinant p q r := by
  unfold determinant; ring

theorem Valid.noTriple {G : Type} {c : G → Coeff} (v : Valid c) :
    NoTriple (fun i => (c i).1) (fun i => (c i).2) := by
  rintro (_|i) (_|j) (_|k) ij ik jk <;> try contradiction
  · exact v.offset j k (fun h => jk (congrArg some h))
  · change (0:ℝ) ≠ ((c k).2-(c i).2)/((c i).1-(c k).1)
    exact (div_ne_zero (sub_ne_zero.mpr (v.offset k i fun h => ik (congrArg some h.symm)))
      (sub_ne_zero.mpr (v.slope i k fun h => ik (congrArg some h)))).symm
  · change ((c j).2-(c i).2)/((c i).1-(c j).1) ≠ (0:ℝ)
    exact div_ne_zero (sub_ne_zero.mpr (v.offset j i fun h => ij (congrArg some h.symm)))
      (sub_ne_zero.mpr (v.slope i j fun h => ij (congrArg some h)))
  · have dij : i ≠ j := fun h => ij (congrArg some h)
    have dik : i ≠ k := fun h => ik (congrArg some h)
    have djk : j ≠ k := fun h => jk (congrArg some h)
    intro same
    change ((c j).2-(c i).2)/((c i).1-(c j).1) =
      ((c k).2-(c i).2)/((c i).1-(c k).1) at same
    have prod := (div_eq_div_iff (sub_ne_zero.mpr (v.slope i j dij))
      (sub_ne_zero.mpr (v.slope i k dik))).mp same
    apply v.triple i j k dij dik djk
    unfold determinant
    linarith only [prod]

theorem Valid.shear {G : Type} {c : G → Coeff} (v : Valid c) (s t : ℝ) :
    Valid (fun i => ((c i).1-s,(c i).2-t)) where
  slope i j d := fun h => v.slope i j d (sub_left_inj.mp h)
  offset i j d := fun h => v.offset i j d (sub_left_inj.mp h)
  triple i j k a b d := by
    have eq : determinant ((c i).1-s,(c i).2-t) ((c j).1-s,(c j).2-t) ((c k).1-s,(c k).2-t) =
        determinant (c i) (c j) (c k) := by simp [determinant]
    rw [eq]; exact v.triple i j k a b d

def scaled (e : ℝ) (q : Coeff) : Coeff := (e*q.1,e^2*q.2)
def replace {O I : Type} (old : O → Coeff) (localLines : I → Coeff) (e : ℝ) :
    Sum O I → Coeff := Sum.elim old (fun i => scaled e (localLines i))

theorem far_pair (p q r : Coeff) (nonzero : determinant p q (0,0) ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), determinant p q (scaled e r) ≠ 0 := by
  have cont : ContinuousAt (fun e => determinant p q (scaled e r)) 0 := by
    unfold determinant scaled; fun_prop
  exact (cont.tendsto.eventually_ne (by simpa [scaled] using nonzero)).filter_mono nhdsWithin_le_nhds

theorem near_pair (p q r : Coeff) (offset : p.2 ≠ 0) (different : q.1 ≠ r.1) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), determinant (scaled e q) (scaled e r) p ≠ 0 := by
  let f := fun e : ℝ => (r.1-q.1)*(p.2-e^2*q.2)-e*(r.2-q.2)*(p.1-e*q.1)
  have cont : ContinuousAt f 0 := by unfold f; fun_prop
  have nonzero : f 0 ≠ 0 := by simpa [f] using mul_ne_zero (sub_ne_zero.mpr different.symm) offset
  have h := (cont.tendsto.eventually_ne nonzero).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [h,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he pos
  have eq : determinant (scaled e q) (scaled e r) p = e*f e := by
    unfold determinant scaled f; dsimp; ring
  rw [eq]; exact mul_ne_zero (ne_of_gt (show 0 < e from pos)) he

theorem scaled_triple (p q r : Coeff) (e : ℝ) :
    determinant (scaled e p) (scaled e q) (scaled e r) = e^3*determinant p q r := by
  simp [determinant,scaled]; ring

theorem eventually_valid {O I : Type} [Finite O] [Finite I]
    (old : Option O → Coeff) (template : I → Coeff)
    (oldOK : Valid old) (horizontal : old none = (0,0)) (localOK : Valid template) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Valid (replace (fun o => old (some o)) template e) := by
  let c := fun e => replace (fun o => old (some o)) template e
  have nzs (o : O) : (old (some o)).1 ≠ 0 := by
    simpa only [horizontal] using oldOK.slope (some o) none (by simp)
  have nzb (o : O) : (old (some o)).2 ≠ 0 := by
    simpa only [horizontal] using oldOK.offset (some o) none (by simp)
  have reg (x y : ℝ) (h : x ≠ 0) (k : ℕ) (hk : 0 < k) :
      ∀ᶠ e in 𝓝[>] (0:ℝ), x ≠ e^k*y := by
    have cont : ContinuousAt (fun e : ℝ => e^k*y) 0 := by fun_prop
    have hn : (fun e : ℝ => e^k*y) 0 ≠ x := by simpa [Nat.ne_of_gt hk] using h.symm
    exact ((cont.tendsto.eventually_ne hn).filter_mono nhdsWithin_le_nhds).mono (fun _ nz => nz.symm)
  have slopes : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → (c e i).1 ≠ (c e j).1 := by
    simp only [Filter.eventually_all]
    rintro (o|i) (p|j) ne
    · exact Filter.Eventually.of_forall (fun _ => oldOK.slope _ _
        (fun h => ne (congrArg Sum.inl (Option.some.inj h))))
    · simpa [c,replace,scaled] using reg _ (template j).1 (nzs o) 1 (by decide)
    · simpa [c,replace,scaled] using (reg _ (template i).1 (nzs p) 1 (by decide)).mono
        (fun _ h => h.symm)
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he
      exact mul_right_injective₀ (ne_of_gt (show 0 < e from he)) |>.ne
        (localOK.slope _ _ (fun h => ne (congrArg Sum.inr h)))
  have offsets : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → (c e i).2 ≠ (c e j).2 := by
    simp only [Filter.eventually_all]
    rintro (o|i) (p|j) ne
    · exact Filter.Eventually.of_forall (fun _ => oldOK.offset _ _
        (fun h => ne (congrArg Sum.inl (Option.some.inj h))))
    · exact reg _ (template j).2 (nzb o) 2 (by decide)
    · exact (reg _ (template i).2 (nzb p) 2 (by decide)).mono (fun _ h => h.symm)
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he
      exact mul_right_injective₀ (pow_ne_zero 2 (ne_of_gt (show 0 < e from he))) |>.ne
        (localOK.offset _ _ (fun h => ne (congrArg Sum.inr h)))
  have far (o p : O) (i : I) (op : o ≠ p) : ∀ᶠ e in 𝓝[>] (0:ℝ),
      determinant (old (some o)) (old (some p)) (scaled e (template i)) ≠ 0 := by
    apply far_pair
    simpa only [horizontal] using oldOK.triple (some o) (some p) none (by simpa) (by simp) (by simp)
  have near (i j : I) (o : O) (ij : i ≠ j) := near_pair (old (some o)) (template i)
    (template j) (nzb o) (localOK.slope i j ij)
  have triples : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      determinant (c e i) (c e j) (c e k) ≠ 0 := by
    simp only [Filter.eventually_all]
    rintro (o|i) (p|j) (q|k) x y z
    · exact Filter.Eventually.of_forall (fun _ => oldOK.triple _ _ _
        (fun h => x (congrArg Sum.inl (Option.some.inj h)))
        (fun h => y (congrArg Sum.inl (Option.some.inj h)))
        (fun h => z (congrArg Sum.inl (Option.some.inj h))))
    · exact far o p k (fun eq => x (congrArg Sum.inl eq))
    · filter_upwards [far q o j (fun eq => y (congrArg Sum.inl eq.symm))] with e h
      rwa [det_cycle,det_cycle]
    · filter_upwards [near j k o (fun eq => z (congrArg Sum.inr eq))] with e h
      rwa [det_cycle]
    · filter_upwards [far p q i (fun eq => z (congrArg Sum.inl eq))] with e h
      rwa [det_cycle]
    · filter_upwards [near k i p (fun eq => y (congrArg Sum.inr eq.symm))] with e h
      rwa [det_cycle,det_cycle]
    · exact near i j q (fun eq => x (congrArg Sum.inr eq))
    · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he
      change determinant (scaled e _) (scaled e _) (scaled e _) ≠ 0
      rw [scaled_triple]
      exact mul_ne_zero (pow_ne_zero 3 (ne_of_gt (show 0 < e from he)))
        (localOK.triple _ _ _ (fun h => x (congrArg Sum.inr h))
          (fun h => y (congrArg Sum.inr h)) (fun h => z (congrArg Sum.inr h)))
  filter_upwards [slopes,offsets,triples] with e s b t
  exact ⟨s,b,t⟩

end EvenOrderGeometry.Normalized
