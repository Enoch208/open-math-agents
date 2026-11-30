import MatchingMaximum

/-! A general-position arrangement in the real plane supplies its own
ordered rows. The two-label representation of each retained point makes the
rank and omission tests independent of a supplied geometric polygon. -/

namespace EvenOrderGeometry
open OMA.S_even_order_simple_polygon_line_maximum
open LineReplacement

structure GeneralPosition (n : ℕ) where
  lines : Fin n → PlaneLine
  distinctLines : Function.Injective lines
  meet : Fin n → Fin n → ℝ × ℝ
  swap : ∀ i j, meet i j = meet j i
  exactLines : ∀ {i j}, i ≠ j → ∀ k, (lines k).on (meet i j) ↔ k = i ∨ k = j

namespace GeneralPosition

variable {n : ℕ} (A : GeneralPosition n)

theorem incidenceLeft {i j : Fin n} (d : i ≠ j) : (A.lines i).on (A.meet i j) :=
  (A.exactLines d i).mpr (Or.inl rfl)

theorem incidenceRight {i j : Fin n} (d : i ≠ j) : (A.lines j).on (A.meet i j) :=
  (A.exactLines d j).mpr (Or.inr rfl)

abbrev Corner (m : Fin n → Fin n) := ↥(retained m)

def pos {m : Fin n → Fin n} (v : Corner m) : ℝ × ℝ := A.meet v.val.1 v.val.2

def side {m : Fin n → Fin n} (v : Corner m) (b : Bool) : Fin n :=
  if b then v.val.2 else v.val.1

theorem mem_corner {m : Fin n → Fin n} (v : Corner m) :
    v.val.1 < v.val.2 ∧ v.val.2 ≠ m v.val.1 := (Finset.mem_filter.mp v.property).2

theorem on_iff {m : Fin n → Fin n} (v : Corner m) (i : Fin n) :
    (A.lines i).on (A.pos v) ↔ side v false = i ∨ side v true = i := by
  simpa only [pos,side,Bool.false_eq_true,if_false,if_true,eq_comm] using
    A.exactLines (ne_of_lt (mem_corner v).1) i

theorem pos_injective (m : Fin n → Fin n) : Function.Injective (A.pos (m:=m)) := by
  intro v w eq
  have h₁ : (A.lines v.val.1).on (A.pos w) := eq ▸ A.incidenceLeft (ne_of_lt (mem_corner v).1)
  have h₂ : (A.lines v.val.2).on (A.pos w) := eq ▸ A.incidenceRight (ne_of_lt (mem_corner v).1)
  obtain a | a := (A.exactLines (ne_of_lt (mem_corner w).1) _).mp h₁ <;>
    obtain b | b := (A.exactLines (ne_of_lt (mem_corner w).1) _).mp h₂
  · exact ((ne_of_lt (mem_corner v).1) (a.trans b.symm)).elim
  · exact Subtype.ext (Prod.ext a b)
  · have order := (mem_corner v).1
    rw [a,b] at order
    exact (lt_asymm order (mem_corner w).1).elim
  · exact ((ne_of_lt (mem_corner v).1) (a.trans b.symm)).elim

def partners (m : Fin n → Fin n) (i : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).erase (m i)

theorem mem_partners {m : Fin n → Fin n} {i j : Fin n} :
    j ∈ partners m i ↔ j ≠ i ∧ j ≠ m i := by simp [partners,and_comm]

theorem partners_card {m : Fin n → Fin n} (free : ∀ i, m i ≠ i) (i : Fin n) :
    (partners m i).card = n-2 := by
  rw [partners,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨free i,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp
  omega

def atPair {m : Fin n → Fin n} (inv : Function.Involutive m) (i : Fin n)
    (j : ↥(partners m i)) : Corner m :=
  if h : i < j.val then
    ⟨(i,j.val),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,(mem_partners.mp j.property).2⟩⟩
  else
    ⟨(j.val,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (le_of_not_gt h) (mem_partners.mp j.property).1,by
        intro e
        apply (mem_partners.mp j.property).2
        change i = m j.val at e
        exact (inv j.val).symm.trans (congrArg m e.symm)⟩⟩

@[simp] theorem pos_atPair {m : Fin n → Fin n} (inv : Function.Involutive m)
    (i : Fin n) (j : ↥(partners m i)) : A.pos (atPair inv i j) = A.meet i j.val := by
  unfold atPair
  split
  · rfl
  · exact A.swap _ _

theorem row_bijective {m : Fin n → Fin n} (inv : Function.Involutive m) (i : Fin n) :
    Function.Bijective (fun j : ↥(partners m i) =>
      (⟨atPair inv i j,by rw [A.pos_atPair]; exact A.incidenceLeft ((mem_partners.mp j.property).1.symm)⟩ :
        {v : Corner m // (A.lines i).on (A.pos v)})) := by
  constructor
  · intro j k eq
    have v := congrArg (fun p : {v : Corner m // (A.lines i).on (A.pos v)} => A.pos p.val) eq
    simp only [pos_atPair] at v
    have onk := A.incidenceRight ((mem_partners.mp k.property).1.symm)
    rw [← v] at onk
    have same := (A.exactLines ((mem_partners.mp j.property).1.symm) k.val).mp onk
    exact Subtype.ext (same.resolve_left (mem_partners.mp k.property).1).symm
  · rintro ⟨v,hv⟩
    have hv' := (A.exactLines (ne_of_lt (mem_corner v).1) i).mp hv
    rcases hv' with rfl | rfl
    · let j : ↥(partners m v.val.1) := ⟨v.val.2,mem_partners.mpr
        ⟨(ne_of_lt (mem_corner v).1).symm,(mem_corner v).2⟩⟩
      exact ⟨j,Subtype.ext (A.pos_injective m (A.pos_atPair inv _ j))⟩
    · have ne : v.val.1 ≠ m v.val.2 := by
        intro e; apply (mem_corner v).2; rw [e,inv]
      let j : ↥(partners m v.val.2) := ⟨v.val.1,mem_partners.mpr
        ⟨(ne_of_lt (mem_corner v).1),ne⟩⟩
      exact ⟨j,Subtype.ext (A.pos_injective m ((A.pos_atPair inv _ j).trans (A.swap _ _)))⟩

/-- Sort a finite family by an injective real coordinate. -/
theorem sorted_enumeration {V : Type} [Fintype V] (x : V → ℝ)
    (inj : Function.Injective x) {k : ℕ} (card : Fintype.card V = k) :
    ∃ e : Fin k ≃ V, StrictMono fun i => x (e i) := by
  classical
  let S := Finset.univ.image x
  have size : S.card = k := by simpa [S,Finset.card_image_of_injective _ inj] using card
  let toImage (v : V) : ↥S := ⟨x v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩
  have bij : Function.Bijective toImage := by
    constructor
    · exact fun _ _ h => inj (congrArg Subtype.val h)
    · rintro ⟨t,ht⟩
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨v,rfl⟩
  let e := Equiv.ofBijective toImage bij
  let o := S.orderIsoOfFin size
  refine ⟨o.toEquiv.trans e.symm,?_⟩
  have hx (u : ↥S) : x (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
  intro i j hij
  change x (e.symm (o i)) < x (e.symm (o j))
  rw [hx,hx]; exact o.strictMono hij

open Classical in
noncomputable def sortedRows {m : Fin n → Fin n} (inv : Function.Involutive m)
    (free : ∀ i, m i ≠ i) (he : Even n) : SortedRows n (Corner m) := by
  classical
  let incident (i : Fin n) := {v : Corner m // (A.lines i).on (A.pos v)}
  letI (i : Fin n) : Fintype (incident i) := Fintype.ofFinite _
  have enum (i : Fin n) : ∃ e : Fin (2*((n-2)/2)) ≃ incident i,
      StrictMono fun j => coord (A.lines i) (A.pos (e j).val) := by
    apply sorted_enumeration (fun v : incident i => coord (A.lines i) (A.pos v.val))
    · intro u v eq
      exact Subtype.ext (A.pos_injective m (coord_injective u.property v.property eq))
    · let eqv := Equiv.ofBijective _ (A.row_bijective inv i)
      have hc := Fintype.card_congr eqv
      change Fintype.card (incident i) = _
      rw [← hc,Fintype.card_coe,partners_card free]
      obtain ⟨k,hk⟩ := he
      omega
  exact {
    pos := A.pos
    injective := A.pos_injective m
    lines := A.lines
    side := side
    different := fun v => fun h => (ne_of_lt (mem_corner v).1) (A.distinctLines h)
    incidence := A.on_iff
    half := fun _ => (n-2)/2
    row := fun i => (enum i).choose
    increasing := fun i => (enum i).choose_spec
  }

end GeneralPosition
end EvenOrderGeometry
