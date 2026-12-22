import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Atlas
import ImplicitAtlas.Specs.Full.GA.Restriction

noncomputable section
namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : Atlas X ι d)
example : FiniteSubatlasExists A ↔ ∃ S : Finset ι, ∀ x : X,
    ∃ I : Finset ι, (↑I : Set ι) ⊆ (↑S : Set ι) ∧ x ∈ A.regularImage I := Iff.rfl
example (I J : Finset ι) (x : ↥(A.charts.bd I)) :
    x ∈ BoundaryFoot A I J ↔ x.val ∈ A.charts.foot I J := Iff.rfl
example (I : Finset ι) (a : ↥I) (x : ↥(A.charts.bd I)) :
    BoundaryCoord A I a x = A.charts.coord I a x.val := rfl
example (I : Finset ι) (x : ↥(A.charts.bd I)) :
    x ∈ BoundaryReg A I ↔ x.val ∈ A.charts.reg I := Iff.rfl

end ImplicitAtlas.Full.GA
end
