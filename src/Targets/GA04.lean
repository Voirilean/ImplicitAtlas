import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.QuotientFootprints
import ImplicitAtlas.Specs.Full.GA.Atlas

noncomputable section
namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] {d : ℤ} (A : Atlas X ι d)
example : A.boundary = A.base ⁻¹' A.charts.bd ∅ := rfl
example (x : X) : ∃ I, x ∈ A.regularImage I := A.cover x
example (I J : Finset ι) (h : I ⊆ J) y x
    (p : Foot A.transitions I J y x) (q : x ∈ A.charts.reg I) :
    y ∈ A.charts.reg J ∧ LocalProjection A.charts d I J y ∧
      ∀ g : Gamma A.lab J, gammaRes A.lab h g = gammaOne A.lab I →
        A.charts.act J g y = y → g = gammaOne A.lab J := A.lifts I J h y x p q

end ImplicitAtlas.Full.GA
end
