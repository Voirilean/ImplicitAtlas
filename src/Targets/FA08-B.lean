import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.Resolution
import ImplicitAtlas.Specs.Full.FA.NovikovNerve
import ImplicitAtlas.Specs.Full.FA.DegenerateDescent
import ImplicitAtlas.Specs.Full.FA.RegularCounting

noncomputable section
namespace ImplicitAtlas.Full.FA

/-- (7.8.1)–(7.8.2) (p. 73): the oriented count of a finite (regular) flow space in virtual
dimension zero, with the orientations as weights; zero in any other virtual dimension. -/
example {R X : Type} [AddCommGroup R] [Fintype X] (n : ℕ) (gp gq : ℤ) (weight : X → R) :
    regularFlowCount n gp gq weight = if gq - gp = 1 - (n : ℤ) then ∑ x, weight x else 0 := rfl

end ImplicitAtlas.Full.FA
