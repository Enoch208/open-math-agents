import FourLineFrame
import InvariantStep

/-! The exact maximum for every even number of supporting straight lines. -/

namespace EvenOrderGeometry.Normalized
open OMA.S_even_order_simple_polygon_line_maximum

def hasFrame (n : ℕ) : Prop := ∃ (O : Type) (fi : Fintype O),
  Nonempty (@Frame O fi) ∧ @Fintype.card O fi+2=n ∧ 4≤n ∧ Even n

theorem every_even : ∀ n : ℕ, 4≤n → Even n → IsGreatest (possible n) (n*(n-2)/2) := by
  apply EvenOrderGeometry.even_induction (P:=hasFrame) (Q:=fun n => IsGreatest (possible n) (n*(n-2)/2))
  · exact ⟨Fin 2,inferInstance,⟨fourFrame⟩,by decide,by decide,by decide⟩
  · rintro n ⟨O,fi,⟨f⟩,sz,bound,even⟩
    refine ⟨Sum O (Fin 4),inferInstance,f.next_frame,?_,by omega,even.add (by decide)⟩
    rw [Fintype.card_sum,Fintype.card_fin]; omega
  · rintro n ⟨O,fi,⟨f⟩,sz,bound,even⟩
    exact f.exact sz bound even
  · rintro n ⟨O,fi,⟨f⟩,sz,bound,even⟩
    exact f.enlarged_exact threeCenter (by omega) (by omega) (even.add (by decide))

end EvenOrderGeometry.Normalized
