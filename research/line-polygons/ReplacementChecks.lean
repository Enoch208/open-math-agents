import Mathlib

/-! Exact finite certificates and stability lemmas for the line replacement.
The ordered crossing lists are checked against rational coordinates. The path
uses exactly the segments obtained by consecutive pairing on each line. -/

namespace LineReplacement

abbrev Vertex := Nat × Nat

def vertex (i j : Nat) : Vertex := (min i j, max i j)

def num (b : List ℤ) (i j : Nat) : ℤ :=
  if i < j then b[i]! - b[j]! else b[j]! - b[i]!

def den (i j : Nat) : ℤ := (Nat.dist i j : ℤ)

def earlier (b : List ℤ) (i j k : Nat) : Prop :=
  num b i j * den i k < num b i k * den i j

instance (b : List ℤ) (i j k : Nat) : Decidable (earlier b i j k) :=
  inferInstanceAs (Decidable (_ < (_ : ℤ)))

def ordered (b : List ℤ) (rows : List (List Nat)) : Bool :=
  (List.range b.length).all fun i =>
    let r := rows[i]!
    decide (r.Perm ((List.range b.length).erase i)) &&
      decide (r.Pairwise fun j k => earlier b i j k)

def pairs {α : Type} : List α → List (α × α)
  | a :: b :: tail => (a,b) :: pairs tail
  | _ => []

def undirected (a b : Vertex) : Vertex × Vertex :=
  if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) then (a,b) else (b,a)

def intervals (n i j : Nat) (row : List Nat) (opened : Bool) : List (Vertex × Vertex) :=
  let r := (row.erase j).map (vertex i)
  let r' := if opened && i == 0 then (n,0) :: r ++ [(n,1)] else r
  (pairs r').map fun (u,v) => undirected u v

def pathEdges (p : List Vertex) : List (Vertex × Vertex) :=
  (p.zip p.tail).map fun (u,v) => undirected u v

def occupied (rows : List (List Nat)) (m : List Nat) (opened : Bool) (i : Nat) : Bool :=
  ((rows[i]!.idxOf m[i]!) % 2 == 1) != (opened && i == 0)

def valid (b : List ℤ) (rows : List (List Nat)) (m : List Nat)
    (p : List Vertex) (opened : Bool) : Bool :=
  let n := b.length
  let labels := List.range n
  let points := labels.flatMap fun i =>
    ((List.range i).filter fun j => m[i]! != j).map (vertex i)
  let walk := if opened then (n,0) :: p ++ [(n,1)] else p ++ p.take 1
  let edges := labels.flatMap fun i => intervals n i m[i]! rows[i]! opened
  (rows.length == n && m.length == n && ordered b rows) &&
    (labels.all fun i => let j := m[i]!
                         j < n && j != i && m[j]! == i &&
                           !(occupied rows m opened i && occupied rows m opened j)) &&
    decide (p.Perm points) && decide ((pathEdges walk).Perm edges)

def baseB : List ℤ := [0,1,4,9]
def baseRows : List (List Nat) := [[3,2,1],[3,2,0],[3,1,0],[2,1,0]]
def baseM : List Nat := [2,3,0,1]
def basePath : List Vertex := [(0,3),(0,1),(1,2),(2,3)]

def threeB : List ℤ := [24,46,-14,46]
def threeRows : List (List Nat) := [[1,3,2],[0,3,2],[3,0,1],[2,0,1]]
def threeM : List Nat := [1,0,3,2]
def threePath : List Vertex := [(0,3),(1,3),(1,2),(0,2)]

def fiveB : List ℤ := [31,-16,-15,34,-9,21]
def fiveRows : List (List Nat) :=
  [[3,5,4,2,1],[3,5,4,2,0],[3,5,4,1,0],[2,1,0,5,4],[5,2,1,0,3],[4,2,1,0,3]]
def fiveM : List Nat := [1,0,4,5,2,3]
def fivePath : List Vertex :=
  [(0,3),(3,4),(0,4),(0,5),(1,5),(1,3),(2,3),(2,5),(4,5),(1,4),(1,2),(0,2)]

theorem base_valid : valid baseB baseRows baseM basePath false = true := by decide +kernel
theorem three_valid : valid threeB threeRows threeM threePath true = true := by decide +kernel

set_option maxRecDepth 16000 in
theorem five_valid : valid fiveB fiveRows fiveM fivePath true = true := by decide +kernel

/-- The numerator of height above the chosen line, with denominator `den`. -/
def sideNum (b : List ℤ) (pivot : Nat) (v : Vertex) : ℤ :=
  ((v.1 : ℤ) - pivot) * num b v.1 v.2 + (b[v.1]! - b[pivot]!) * den v.1 v.2

def hasHeight (b : List ℤ) (pivot : Nat) (v : Vertex) (h : ℤ) : Prop :=
  sideNum b pivot v = h * den v.1 v.2

instance (b : List ℤ) (p : Nat) (v : Vertex) (h : ℤ) : Decidable (hasHeight b p v h) :=
  inferInstanceAs (Decidable ((_ : ℤ) = _))

theorem base_pivot :
    occupied baseRows baseM false 3 = true ∧ occupied baseRows baseM false 1 = false ∧
    hasHeight baseB 1 (0,3) (2) ∧ hasHeight baseB 1 (2,3) (-2) := by decide +kernel

theorem five_pivot :
    occupied fiveRows fiveM true 0 = true ∧ occupied fiveRows fiveM true 1 = false ∧
    hasHeight fiveB 1 (2,3) (-48) ∧ hasHeight fiveB 1 (0,5) (45) ∧
    hasHeight fiveB 1 (4,5) (-83) ∧ hasHeight fiveB 1 (0,2) (24) := by decide +kernel

open Filter Topology

/-- The horizontal coordinate where an inserted line meets a transverse old line
converges to its original value. -/
theorem crossing_limit (s t m b : ℝ) (hm : m ≠ 0) :
    Tendsto (fun e : ℝ => (e^2*t-b)/(m-e*s)) (𝓝 0) (𝓝 (-b/m)) := by
  have h : ContinuousAt (fun e : ℝ => (e^2*t-b)/(m-e*s)) 0 := by
    fun_prop (disch := simpa using hm)
  simpa using h.tendsto

/-- Every finite list of strict comparisons with different limiting
values holds simultaneously for all sufficiently small scales. -/
theorem simultaneous_order {ι : Type} [Finite ι] (f g : ι → ℝ → ℝ)
    (a b : ι → ℝ) (hf : ∀ i, Tendsto (f i) (𝓝 0) (𝓝 (a i)))
    (hg : ∀ i, Tendsto (g i) (𝓝 0) (𝓝 (b i))) (h : ∀ i, a i < b i) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, f i e < g i e := by
  rw [Filter.eventually_all]
  exact fun i => (hf i).eventually_lt (hg i) (h i)

/-- The difference in height between two inserted lines, divided by the positive
scale, approaches their slope difference times the limiting abscissa. -/
theorem strand_order {x : ℝ → ℝ} {x₀ a b c d : ℝ}
    (hx : Tendsto x (𝓝 0) (𝓝 x₀)) (h : a*x₀ < c*x₀) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), e*a*x e + e^2*b < e*c*x e + e^2*d := by
  have limA : Tendsto (fun e : ℝ => a*x e + e*b) (𝓝 0) (𝓝 (a*x₀)) := by
    simpa using (tendsto_const_nhds.mul hx).add (tendsto_id.mul_const b)
  have limC : Tendsto (fun e : ℝ => c*x e + e*d) (𝓝 0) (𝓝 (c*x₀)) := by
    simpa using (tendsto_const_nhds.mul hx).add (tendsto_id.mul_const d)
  have ord := (limA.eventually_lt limC h).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [ord, self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he hp
  have hp' : 0 < e := hp
  have hh := mul_lt_mul_of_pos_left he hp'
  linarith only [hh]

/-- End of the old side at which copy i enters or exits, using zero-based indices. -/
def bank (i : ℕ) (outgoing : Bool) : Bool := (i % 2 == 1) ^^ outgoing

/-- The traversal takes both endpoints on each copy exactly once. -/
theorem all_strand_endpoints (r : ℕ) :
    Function.Bijective (fun p : Fin r × Bool => (p.1, bank p.1.val p.2)) := by
  apply Function.Involutive.bijective
  rintro ⟨i,b⟩
  cases h : (i.val % 2 == 1) <;> cases b <;> simp [bank, h]

/-- Consecutive copies meet at the same end of the old side. -/
theorem next_strand_bank (i : ℕ) : bank i true = bank (i+1) false := by
  rcases Nat.mod_two_eq_zero_or_one i with he | he
  · have ht : (i + 1) % 2 = 1 := by omega
    simp [bank, he, ht]
  · have ht : (i + 1) % 2 = 0 := by omega
    simp [bank, he, ht]

theorem last_exit (k : ℕ) : bank (2*k) true = true := by simp [bank]

/-- An even block of retained crossings has no effect on the subsequent
consecutive pairs. -/
theorem pairs_append_even {α : Type} (xs ys : List α) (h : Even xs.length) :
    pairs (xs ++ ys) = pairs xs ++ pairs ys := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a => simp at h
  | cons_cons a b xs ih _ =>
    have evenTail : Even xs.length := by
      obtain ⟨q,hq⟩ := h
      simp only [List.length_cons] at hq
      exact ⟨q-1, by omega⟩
    simpa only [List.cons_append, pairs] using congrArg ((a,b) :: ·) (ih evenTail)

/-- If the old continuation approaches from the lower end of a block, its
extremal point is joined to the exterior. The other points pair internally. -/
theorem splice_from_left {α : Type} (pre inside tail : List α) (outside first : α)
    (hp : Even pre.length) (hi : Even inside.length) :
    pairs (pre ++ (outside :: first :: (inside ++ tail))) =
      pairs pre ++ (outside, first) :: (pairs inside ++ pairs tail) := by
  rw [pairs_append_even _ _ hp]
  simp only [pairs, pairs_append_even inside tail hi]

/-- Opposite end of the same replacement, including all unchanged intervals. -/
theorem splice_from_right {α : Type} (pre inside tail : List α) (last outside : α)
    (hp : Even pre.length) (hi : Even inside.length) :
    pairs (pre ++ (inside ++ last :: outside :: tail)) =
      pairs pre ++ (pairs inside ++ (last, outside) :: pairs tail) := by
  rw [pairs_append_even _ _ hp, pairs_append_even _ _ hi]
  rfl

/-- The local drawing on J replaces exactly one occupied interval of that line,
with the two exterior subintervals in the prescribed order. -/
theorem splice_occupied_passage {α : Type} (pre mid tail : List α) (u first last v : α)
    (hp : Even pre.length) (hm : Even mid.length) :
    pairs (pre ++ (u :: first :: (mid ++ last :: v :: tail))) =
      pairs pre ++ (u, first) :: (pairs mid ++ (last, v) :: pairs tail) := by
  rw [pairs_append_even _ _ hp]
  simp only [pairs, pairs_append_even mid _ hm]

/-- Traversal of all endpoints in an odd bundle, in their cyclic-path order. -/
def walkAt (r : ℕ) (k : Fin (2*r)) : Fin r × Bool :=
  (⟨k.val/2, by have hk := k.isLt; omega⟩, bank (k.val/2) (k.val%2 == 1))

theorem walkAt_bijective (r : ℕ) : Function.Bijective (walkAt r) := by
  let unpack (k : Fin (2*r)) : Fin r × Bool :=
    (⟨k.val/2, by have hk := k.isLt; omega⟩, k.val%2 == 1)
  have hu : Function.Bijective unpack := by
    constructor
    · intro i j h
      have hi : i.val/2 = j.val/2 := congrArg (fun p : Fin r × Bool => p.1.val) h
      have hj : (i.val%2 == 1) = (j.val%2 == 1) := congrArg Prod.snd h
      apply Fin.ext
      by_cases he : i.val%2 = 1
      · have h' : j.val%2 = 1 := by simpa [he] using hj.symm
        omega
      · have h' : j.val%2 ≠ 1 := by simpa [he] using hj.symm
        omega
    · rintro ⟨i,b⟩
      cases b with
      | false =>
        refine ⟨⟨2*i.val, by have hi := i.isLt; omega⟩, ?_⟩
        apply Prod.ext
        · apply Fin.ext; simp [unpack]
        · simp [unpack]
      | true =>
        refine ⟨⟨2*i.val+1, by have hi := i.isLt; omega⟩, ?_⟩
        apply Prod.ext
        · apply Fin.ext; change (2*i.val+1)/2 = i.val; omega
        · change ((2*i.val+1)%2 == 1) = true; simp
  exact (all_strand_endpoints r).comp hu

/-- The next edge is either a side on the same copy or a connector between
successive copies at the exit end of the lower-indexed copy. -/
theorem walkAt_step {r : ℕ} (k : ℕ) (hk : k+1 < 2*r) :
    let a := walkAt r ⟨k, by omega⟩
    let b := walkAt r ⟨k+1,hk⟩
    (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
      (a.1.val + 1 = b.1.val ∧ a.2 = bank a.1.val true ∧ a.2 = b.2) := by
  dsimp only [walkAt]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · left
    have div : (k+1)/2 = k/2 := by omega
    have md : (k+1)%2=1 := by omega
    constructor
    · exact Fin.ext div.symm
    · rw [div]
      cases hh : (k / 2 % 2 == 1) <;> simp [bank, hh, h, md]
  · right
    have div : (k+1)/2 = k/2+1 := by omega
    have md : (k+1)%2=0 := by omega
    refine ⟨div.symm, ?_, ?_⟩
    · simp [h]
    · simpa [div, h, md] using next_strand_bank (k/2)

/-- Connectivity is preserved when each edge of a connected old graph becomes
a path and every new vertex belongs to one of the connected replacement paths. -/
theorem connected_substitution {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (port : α → β) (owner : β → α) (connected : ∀ a b, Relation.ReflTransGen R a b)
    (step : ∀ a b, R a b → Relation.ReflTransGen S (port a) (port b))
    (exitPath : ∀ x, Relation.ReflTransGen S x (port (owner x)))
    (entryPath : ∀ y, Relation.ReflTransGen S (port (owner y)) y) :
    ∀ x y, Relation.ReflTransGen S x y := by
  intro x y
  have middle := Relation.ReflTransGen.lift' port step _ _ (connected (owner x) (owner y))
  exact (exitPath x).trans (middle.trans (entryPath y))

/-- The actual abscissa of the intersection of a new line with a transverse
old line, expressed as its limiting coordinate plus the first-order change. -/
theorem transverse_expansion {m b x e a d : ℝ} (hx : m*x = -b) (hne : m-e*a ≠ 0) :
    (e^2*d-b)/(m-e*a) = x + e*((e*d+a*x)/(m-e*a)) := by
  field_simp
  linarith only [hx]

/-- Within the cluster replacing one transverse crossing, the order along the
old line is the order of signed slopes at the original crossing. -/
theorem transverse_order {m b x a c u v : ℝ} (hm : m ≠ 0) (hx : m*x = -b)
    (h : a*x/m < c*x/m) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (e^2*u-b)/(m-e*a) < (e^2*v-b)/(m-e*c) := by
  have regular (w : ℝ) : ∀ᶠ e in 𝓝 (0:ℝ), m - e*w ≠ 0 := by
    have lt : Tendsto (fun e : ℝ => m-e*w) (𝓝 0) (𝓝 m) := by
      have con : ContinuousAt (fun e : ℝ => m-e*w) 0 := by fun_prop
      simpa using con.tendsto
    exact lt.eventually_ne hm
  have scaled (s d : ℝ) : Tendsto (fun e : ℝ => (e*d+s*x)/(m-e*s)) (𝓝 0) (𝓝 (s*x/m)) := by
    have con : ContinuousAt (fun e : ℝ => (e*d+s*x)/(m-e*s)) 0 := by
      fun_prop (disch := simpa using hm)
    simpa using con.tendsto
  have ord := (scaled a u).eventually_lt (scaled c v) h
  have hreg := (ord.and ((regular a).and (regular c))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [hreg, self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e hh hp
  rw [transverse_expansion hx hh.2.1, transverse_expansion hx hh.2.2]
  linarith only [mul_lt_mul_of_pos_left hh.1 (show 0 < e from hp)]

/-- Affine map used to place the local drawing near the omitted crossing. -/
def warp (e b₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (e*(p.2-b₀), e^2*p.1)

theorem warp_injective {e : ℝ} (b₀ : ℝ) (he : e ≠ 0) : Function.Injective (warp e b₀) := by
  intro p q eq
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  change e*(p.2-b₀) = e*(q.2-b₀) at hx
  change e^2*p.1 = e^2*q.1 at hy
  exact Prod.ext (mul_left_cancel₀ (pow_ne_zero 2 he) hy)
    (sub_left_inj.mp (mul_left_cancel₀ he hx))

theorem warp_limit (b₀ : ℝ) (p : ℝ × ℝ) :
    Tendsto (fun e : ℝ => warp e b₀ p) (𝓝 0) (𝓝 (0,0)) := by
  have con : ContinuousAt (fun e : ℝ => (e*(p.2-b₀),e^2*p.1)) 0 := by fun_prop
  simpa [warp] using con.tendsto

/-- Signed height over a new line, in terms of the old signed height over its
model line. Nonzero opposite signs and line incidences are thus preserved. -/
theorem warp_height (e b₀ b : ℝ) {i : ℝ} (hi : i ≠ 0) (p : ℝ × ℝ) :
    (warp e b₀ p).2 - (e/i * (warp e b₀ p).1 + e^2/i*(b₀-b)) =
      -(e^2/i) * (p.2-i*p.1-b) := by
  unfold warp
  field_simp
  ring

theorem warp_preserves_opposite {e i : ℝ} (he : e ≠ 0) (hi : i ≠ 0) (b₀ b : ℝ)
    (p q : ℝ × ℝ) (h : (p.2-i*p.1-b) * (q.2-i*q.1-b) < 0) :
    ((warp e b₀ p).2 - (e/i*(warp e b₀ p).1 + e^2/i*(b₀-b))) *
      ((warp e b₀ q).2 - (e/i*(warp e b₀ q).1 + e^2/i*(b₀-b))) < 0 := by
  rw [warp_height e b₀ b hi p, warp_height e b₀ b hi q, mul_mul_mul_comm]
  have pos := mul_self_pos.mpr (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 he) hi))
  exact mul_neg_of_pos_of_neg pos h

/-- Paired endpoint neighborhoods of one old side. A transverse edge joins
successive copies at exactly the exit bank of the lower-indexed one. -/
def bundleForward {r : ℕ} (p q : Fin r × Bool) : Prop :=
  p.1.val+1=q.1.val ∧ p.2=bank p.1.val true ∧ p.2=q.2

def bundleAdj {r : ℕ} (p q : Fin r × Bool) : Prop :=
  (p.1=q.1 ∧ p.2≠q.2) ∨ bundleForward p q ∨ bundleForward q p

theorem bundle_connected (r : ℕ) (x y : Fin r × Bool) :
    Relation.ReflTransGen bundleAdj x y := by
  have positive : 0 < 2*r := by have h := x.1.isLt; omega
  have start (k : ℕ) (hk : k < 2*r) :
      Relation.ReflTransGen bundleAdj (walkAt r ⟨0,positive⟩) (walkAt r ⟨k,hk⟩) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      apply (ih (by omega)).tail
      rcases walkAt_step k hk with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have symm {u v : Fin r × Bool} (edge : bundleAdj u v) : bundleAdj v u := by
    rcases edge with ⟨h,ne⟩ | h | h
    · exact Or.inl ⟨h.symm,ne.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have rev {u v : Fin r × Bool} (p : Relation.ReflTransGen bundleAdj u v) :
      Relation.ReflTransGen bundleAdj v u := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head (symm e)
  obtain ⟨i,rfl⟩ := (walkAt_bijective r).surjective x
  obtain ⟨j,rfl⟩ := (walkAt_bijective r).surjective y
  exact (rev (start i.val i.isLt)).trans (start j.val j.isLt)

end LineReplacement
