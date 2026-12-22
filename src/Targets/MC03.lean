import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.MC.BrokenMorseLines
import ImplicitAtlas.Specs.Full.MC.SignedMorseDifferential

noncomputable section
namespace ImplicitAtlas.Full.MC

example {T : Type} [Fintype T] (positive : T → Bool) :
    orientedCount positive = ∑ t : T, if positive t then (1 : ℤ) else -1 := rfl
example {P : Type} (ind : P → ℤ) (c : P → P → ℤ) (p q : P) :
    morseEntry ind c p q = if ind q - ind p = 1 then c p q else 0 := rfl
example {P : Type} [Fintype P] (d : P → P → ℤ) (p r : P) :
    morseSquare d p r = ∑ q : P, d p q * d q r := rfl

end ImplicitAtlas.Full.MC
end
