import Mathlib

/-! The number of retained line crossings after omitting a perfect matching. -/
namespace LineReplacement

def retained {n : ℕ} (mate : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ p.2 ≠ mate p.1

theorem retained_card {n : ℕ} (mate : Fin n → Fin n) (inv : Function.Involutive mate)
    (diff : ∀ i, mate i ≠ i) : (retained mate).card = n*(n-2)/2 := by
  classical
  let D : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2 ∧ p.2 ≠ mate p.1
  let edges := retained mate
  have swapNot {i j : Fin n} (h : j ≠ mate i) : i ≠ mate j := by
    intro eq; apply h; rw [eq, inv]
  have directed : D = Finset.univ.biUnion
      (fun i : Fin n => ((Finset.univ.erase i).erase (mate i)).image (Prod.mk i)) := by
    ext ⟨i,j⟩
    simp [D, ne_comm]
    tauto
  have dc : D.card = n*(n-2) := by
    rw [directed,Finset.card_biUnion]
    · have rowCard (i : Fin n) :
          (((Finset.univ.erase i).erase (mate i)).image (Prod.mk i)).card = n-2 := by
        rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨diff i,Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
        omega
      simp [rowCard]
    · intro i _ j _ ne
      apply Finset.disjoint_left.mpr
      rintro p hp hq
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y,_,eq⟩ := Finset.mem_image.mp hq
      exact ne (congrArg Prod.fst eq).symm
  have union : D = edges ∪ edges.image Prod.swap := by
    ext ⟨i,j⟩
    constructor
    · intro h
      have hh : i ≠ j ∧ j ≠ mate i := (Finset.mem_filter.mp h).2
      rcases lt_or_gt_of_ne hh.1 with lt | gt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,hh.2⟩)
      · apply Finset.mem_union_right _
        exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt,swapNot hh.2⟩,rfl⟩
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · have hh := (Finset.mem_filter.mp h).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne_of_lt hh.1,hh.2⟩
      · obtain ⟨⟨u,v⟩,hv,eq⟩ := Finset.mem_image.mp h
        have hh := (Finset.mem_filter.mp hv).2
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne_of_gt hh.1,swapNot hh.2⟩
  have disjoint : Disjoint edges (edges.image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hs ht
    have hi : i < j := (Finset.mem_filter.mp hs).2.1
    obtain ⟨⟨u,v⟩,hv,eq⟩ := Finset.mem_image.mp ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact (lt_asymm hi (Finset.mem_filter.mp hv).2.1)
  rw [union,Finset.card_union_of_disjoint disjoint,Finset.card_image_of_injective _ Prod.swap_injective] at dc
  change edges.card = _
  omega

/-- Partner in the consecutive pairing of a row of even length. -/
def adjacentIndex {m : ℕ} (i : Fin (2*m)) : Fin (2*m) :=
  if parity : i.val%2 = 0 then ⟨i.val+1,by have hi := i.isLt; omega⟩
  else ⟨i.val-1,by have hi := i.isLt; omega⟩

theorem adjacentIndex_ne {m : ℕ} (i : Fin (2*m)) : adjacentIndex i ≠ i := by
  intro he
  have h := congrArg Fin.val he
  unfold adjacentIndex at h
  split at h <;> dsimp at h <;> omega

theorem adjacentIndex_involutive {m : ℕ} :
    Function.Involutive (adjacentIndex (m:=m)) := by
  intro i
  apply Fin.ext
  unfold adjacentIndex
  split <;> rename_i h
  · have h' : (i.val+1)%2 ≠ 0 := by omega
    simp [h']
  · have h' : (i.val-1)%2 = 0 := by omega
    simp [h']; omega

/-- An entry in a sorted row that lies in a selected closed interval is
one of its two endpoints. This is the retained-corner clearance condition. -/
theorem ordered_interval_endpoints {m : ℕ} (x : Fin (2*m) → ℝ) (hx : StrictMono x)
    (i j : Fin (2*m)) (lo : min (x i) (x (adjacentIndex i)) ≤ x j)
    (hi : x j ≤ max (x i) (x (adjacentIndex i))) :
    j = i ∨ j = adjacentIndex i := by
  by_cases p : i.val%2 = 0
  · have val : (adjacentIndex i).val = i.val+1 := by simp [adjacentIndex,p]
    have ii : i ≤ adjacentIndex i := by change i.val ≤ (adjacentIndex i).val; omega
    rw [min_eq_left (hx.monotone ii)] at lo
    rw [max_eq_right (hx.monotone ii)] at hi
    have a : i.val ≤ j.val := hx.le_iff_le.mp lo
    have b : j.val ≤ (adjacentIndex i).val := hx.le_iff_le.mp hi
    by_cases eq : j.val=i.val
    · exact Or.inl (Fin.ext eq)
    · exact Or.inr (Fin.ext (by omega))
  · have val : (adjacentIndex i).val = i.val-1 := by simp [adjacentIndex,p]
    have ii : adjacentIndex i ≤ i := by change (adjacentIndex i).val ≤ i.val; omega
    rw [min_eq_right (hx.monotone ii)] at lo
    rw [max_eq_left (hx.monotone ii)] at hi
    have a : (adjacentIndex i).val ≤ j.val := hx.le_iff_le.mp lo
    have b : j.val ≤ i.val := hx.le_iff_le.mp hi
    by_cases eq : j.val=i.val
    · exact Or.inl (Fin.ext eq)
    · exact Or.inr (Fin.ext (by omega))

end LineReplacement
