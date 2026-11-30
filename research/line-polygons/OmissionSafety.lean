import ReplacementRows

/-! All omitted crossings after replacement. On the fixed vertical line the
central pattern has one incoming segment. Each other new support has an even
number of old points before the inserted pattern. Remote matched pairs keep
their rank parity at both ends. -/

namespace EvenOrderGeometry.Normalized
open Filter Topology

def entryOffset {I : Type} : Option I → ℕ
  | none => 1
  | some _ => 0

def openSafe {I : Type} [Fintype I] (t : LineMatching (Option I))
    (c : Option I → Option I → ℝ) := ∀ i,
  ¬((entryOffset i + t.rowRank c i (t.mate i))%2=1 ∧
    (entryOffset (t.mate i) + t.rowRank c (t.mate i) i)%2=1)

theorem old_separation {O : Type} (m b : O → ℝ)
    (old : Valid fun j => (oldSlopes m j,oldSlopes b j)) (o q : O) (ne : o ≠ q) :
    -b o/m o ≠ abscissa m b o q := by
  have h := old.noTriple (some (some o)) (some none) (some (some q))
    (by simp) (by simpa using ne) (by simp)
  simpa [crossing,meet,line,coord,abscissa,oldSlopes] using h

theorem replacement_safe {O I : Type} [Fintype O] [Fintype I]
    (p : LineMatching O) (t : LineMatching (Option I)) (m b : O → ℝ) (a d : I → ℝ)
    (old : Valid fun j => (oldSlopes m j,oldSlopes b j)) (odd : Odd (Fintype.card I))
    (safe : (p.sum axes).safe (oldCoord m b))
    (vertical : beforeCount b 0 % 2 = 1) (gap : beforeCount (fun o => -b o/m o) 0 %2 = 0)
    (localOK : openSafe t (crossing a d)) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), (p.sum t).safe (newCoord m b a d e) := by
  classical
  have hm (o : O) : m o ≠ 0 := old.slope (some o) none (by simp)
  have hb (o : O) : b o ≠ 0 := old.offset (some o) none (by simp)
  have remote := Filter.eventually_all.mpr fun o : O =>
    remote_rank_parity p t m b a d odd hm o (p.mate o)
      (old_separation m b old o (p.mate o) (p.free o).symm)
  have localRanks := Filter.eventually_all.mpr fun i : Option I =>
    central_rank p t m b a d hm hb i (t.mate i)
  have offset (i : Option I) : oldLeftCut m b i %2 = entryOffset i := by
    cases i with
    | none => exact vertical
    | some j => exact gap
  filter_upwards [remote,localRanks] with e oldParity localRank
  rintro (o|i)
  ·
    have h := safe (.inl o)
    change ¬((p.sum axes).rowRank (oldCoord m b) (.inl o) (.inl (p.mate o))%2=1 ∧
      (p.sum axes).rowRank (oldCoord m b) (.inl (p.mate o)) (.inl o)%2=1) at h
    have h' := oldParity (p.mate o)
    rw [p.inv] at h'
    exact fun b => h ⟨(oldParity o).symm.trans b.1,h'.symm.trans b.2⟩
  · have h := localOK i
    have first := localRank i
    have second := localRank (t.mate i)
    rw [t.inv] at second
    have oi := offset i
    have om := offset (t.mate i)
    change ¬((p.sum t).rowRank (newCoord m b a d e) (.inr i) (.inr (t.mate i))%2=1 ∧
      (p.sum t).rowRank (newCoord m b a d e) (.inr (t.mate i)) (.inr i)%2=1)
    rw [first,second]
    omega

end EvenOrderGeometry.Normalized
