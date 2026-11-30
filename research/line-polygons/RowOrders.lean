import Mathlib

/-! Simultaneous realization of the crossing orders in a thin line replacement.
Constant, linear and quadratic coordinates handle unchanged crossings, crossings
between new supports, and crossings on the fixed vertical line, respectively.
The fourth formula is the crossing of a new support with an old transversal. -/

namespace LineReplacement.RowOrders

open Filter Topology

structure Expansion where
  base : ℝ
  first : ℝ
  remainder : ℝ → ℝ
  regular : ContinuousAt remainder 0

def Expansion.value (a : Expansion) (e : ℝ) := a.base + e*a.first + e^2*a.remainder e

def Expansion.before (a b : Expansion) : Prop :=
  a.base < b.base ∨ (a.base = b.base ∧
    (a.first < b.first ∨ (a.first = b.first ∧ a.remainder 0 < b.remainder 0)))

theorem Expansion.ordered {a b : Expansion} (h : a.before b) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), a.value e < b.value e := by
  have lim (p : Expansion) : Tendsto p.value (𝓝 0) (𝓝 p.base) := by
    have hreg := p.regular
    have cont : ContinuousAt p.value 0 := by unfold value; fun_prop
    simpa [value] using cont.tendsto
  have limFirst (p : Expansion) :
      Tendsto (fun e : ℝ => p.first+e*p.remainder e) (𝓝 0) (𝓝 p.first) := by
    have hreg := p.regular
    have cont : ContinuousAt (fun e : ℝ => p.first+e*p.remainder e) 0 := by fun_prop
    simpa using cont.tendsto
  rcases h with h | ⟨z,h | ⟨one,h⟩⟩
  · exact ((lim a).eventually_lt (lim b) h).filter_mono nhdsWithin_le_nhds
  · have cmp := ((limFirst a).eventually_lt (limFirst b) h).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    filter_upwards [cmp,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he pos
    unfold value
    rw [z]
    linarith only [mul_lt_mul_of_pos_left he (show 0 < e from pos)]
  · have cmp := (a.regular.tendsto.eventually_lt b.regular.tendsto h).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    filter_upwards [cmp,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he pos
    unfold value
    rw [z,one]
    linarith only [mul_lt_mul_of_pos_left he (pow_pos (show 0 < e from pos) 2)]

def constX (x : ℝ) : Expansion := ⟨x,0,fun _ => 0,continuousAt_const⟩
def linearX (s : ℝ) : Expansion := ⟨0,s,fun _ => 0,continuousAt_const⟩
def quadraticY (b : ℝ) : Expansion := ⟨0,0,fun _ => b,continuousAt_const⟩

@[simp] theorem value_const (x e : ℝ) : (constX x).value e = x := by simp [constX,Expansion.value]
@[simp] theorem value_linear (s e : ℝ) : (linearX s).value e = e*s := by simp [linearX,Expansion.value]
@[simp] theorem value_quadratic (b e : ℝ) : (quadraticY b).value e = e^2*b := by simp [quadraticY,Expansion.value]

/-- Abscissa where y=m*x+b crosses y=e*a*x+e²*d. -/
noncomputable def transversal (m b a d : ℝ) (hm : m ≠ 0) : Expansion :=
  let x := -b/m
  let y := a*x/m
  ⟨x,y,fun e => (d+a*y)/(m-e*a),by fun_prop (disch := simpa using hm)⟩

theorem value_transversal (m b a d e : ℝ) (hm : m ≠ 0) (hne : m-e*a ≠ 0) :
    (transversal m b a d hm).value e = (e^2*d-b)/(m-e*a) := by
  let x := -b/m
  let y := a*x/m
  have hx : m*x = -b := by dsimp [x]; field_simp
  have hy : m*y = a*x := by dsimp [y]; field_simp
  change x+e*y+e^2*((d+a*y)/(m-e*a)) = _
  calc
    _ = ((m-e*a)*(x+e*y)+e^2*(d+a*y))/(m-e*a) := by field_simp
    _ = _ := by
      apply congrArg (fun numerator : ℝ => numerator / (m-e*a))
      calc
        _ = m*x + e*(m*y-a*x) + e^2*d := by ring
        _ = _ := by rw [hx,hy]; ring

theorem transverse_regular (m a : ℝ) (hm : m ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), m-e*a ≠ 0 := by
  have cont : ContinuousAt (fun e : ℝ => m-e*a) 0 := by fun_prop
  have nz : (fun e : ℝ => m-e*a) 0 ≠ 0 := by simpa using hm
  exact (cont.tendsto.eventually_ne nz).filter_mono nhdsWithin_le_nhds

theorem crossing_of_new_lines (a b c d e : ℝ) (h : a ≠ c) :
    let x := (linearX ((d-b)/(a-c))).value e
    e*a*x+e^2*b = e*c*x+e^2*d := by
  simp only [value_linear]
  field_simp [sub_ne_zero.mpr h]
  ring

/-- Every finite set of strict row comparisons holds at the same scale.
Extra eventual conditions can include nonvanishing denominators or separating
a local construction from other crossings. The scale can be rational and can
be chosen below any prescribed positive upper bound. -/
theorem rational_scale {ι : Type} [Finite ι] (a b : ι → Expansion)
    (ord : ∀ i, (a i).before (b i)) (extra : ℝ → Prop)
    (hx : ∀ᶠ e in 𝓝[>] (0:ℝ), extra e) {upper : ℝ} (hu : 0 < upper) :
    ∃ e : ℚ, 0 < (e : ℝ) ∧ (e : ℝ) < upper ∧ extra e ∧
      ∀ i, (a i).value e < (b i).value e := by
  have all : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, (a i).value e < (b i).value e := by
    rw [Filter.eventually_all]
    exact fun i => Expansion.ordered (ord i)
  obtain ⟨δ,hδ,inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hx.and all)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min hδ hu)
  exact ⟨q,hq,hq'.trans_le (min_le_right ..),inside ⟨hq,hq'.trans_le (min_le_left ..)⟩⟩

/-- The vertical axis, an unchanged transverse line, or an inserted line. -/
abbrev Label (O I : Type) := Option (Sum O I)

def graphAt {O I : Type} (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) :
    Sum O I → ℝ × ℝ
  | .inl i => (m i,b i)
  | .inr j => (e*a j,e^2*d j)

/-- Actual ordinate on the vertical axis, or abscissa on a graph. Callers use
different labels for meaningful intersections. -/
noncomputable def crossingCoord {O I : Type} (m b : O → ℝ) (a d : I → ℝ) (e : ℝ) :
    Label O I → Label O I → ℝ
  | none, none => 0
  | none, some j => (graphAt m b a d e j).2
  | some _, none => 0
  | some i, some j =>
    let l := graphAt m b a d e i
    let r := graphAt m b a d e j
    (r.2-l.2)/(l.1-r.1)

noncomputable def expansionAt {O I : Type} (m b : O → ℝ) (a d : I → ℝ) (hm : ∀ v, m v ≠ 0) :
    Label O I → Label O I → Expansion
  | none, none => constX 0
  | none, some (.inl o) => constX (b o)
  | none, some (.inr i) => quadraticY (d i)
  | some _, none => constX 0
  | some (.inl o), some (.inl p) => constX ((b p-b o)/(m o-m p))
  | some (.inl o), some (.inr i) => transversal (m o) (b o) (a i) (d i) (hm o)
  | some (.inr i), some (.inl o) => transversal (m o) (b o) (a i) (d i) (hm o)
  | some (.inr i), some (.inr j) => linearX ((d j-d i)/(a i-a j))

theorem crossingCoord_eq {O I : Type} (m b : O → ℝ) (a d : I → ℝ) (hm : ∀ v, m v ≠ 0)
    (row column : Label O I) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), crossingCoord m b a d e row column =
      ((expansionAt m b a d hm row column).value e) := by
  rcases row with _ | (o | i) <;> rcases column with _ | (p | j) <;>
    simp only [crossingCoord,expansionAt,graphAt,value_const,value_linear,value_quadratic,
      Filter.eventually_true,eq_self]
  · filter_upwards [transverse_regular (m o) (a j) (hm o)] with e reg
    exact (value_transversal (m o) (b o) (a j) (d j) e (hm o) reg).symm
  · filter_upwards [transverse_regular (m p) (a i) (hm p)] with e reg
    rw [value_transversal _ _ _ _ _ (hm p) reg]
    apply (div_eq_div_iff (sub_ne_zero.mpr (sub_ne_zero.mp reg).symm) reg).mpr
    ring
  · filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e pos
    have he : e ≠ 0 := ne_of_gt (show 0 < e from pos)
    by_cases same : a i = a j
    · simp [same]
    · rw [← mul_sub, ← mul_sub]
      field_simp [he,sub_ne_zero.mpr same]

/-- One rational scale simultaneously realizes the three kinds of row in the
actual straight-line arrangement, including arbitrary finite old supports. -/
theorem realize_rows {O I T : Type} [Finite O] [Finite I] [Finite T]
    (m b : O → ℝ) (a d : I → ℝ) (hm : ∀ v, m v ≠ 0)
    (which lower higher : T → Label O I)
    (ordered : ∀ t, (expansionAt m b a d hm (which t) (lower t)).before
      (expansionAt m b a d hm (which t) (higher t))) {upper : ℝ} (hu : 0 < upper) :
    ∃ e : ℚ, 0 < (e : ℝ) ∧ (e : ℝ) < upper ∧
      (∀ o i, m o-(e : ℝ)*a i ≠ 0) ∧
      ∀ t, crossingCoord m b a d e (which t) (lower t) < crossingCoord m b a d e (which t) (higher t) := by
  let regular := fun e : ℝ => ∀ o i, m o-e*a i ≠ 0
  have hreg : ∀ᶠ e in 𝓝[>] (0:ℝ), regular e := by
    change ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ o i, m o-e*a i ≠ 0
    simp only [Filter.eventually_all]
    exact fun o i => transverse_regular (m o) (a i) (hm o)
  have agreements : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ r s : Label O I,
      crossingCoord m b a d e r s = (expansionAt m b a d hm r s).value e := by
    simp only [Filter.eventually_all]
    exact crossingCoord_eq m b a d hm
  obtain ⟨e,he,small,⟨nonparallel,agree⟩,ord⟩ :=
    rational_scale _ _ ordered _ (hreg.and agreements) hu
  refine ⟨e,he,small,nonparallel,fun t => ?_⟩
  rw [agree,agree]
  exact ord t

end LineReplacement.RowOrders
