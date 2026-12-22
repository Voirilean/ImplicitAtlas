import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Thickenings
import ImplicitAtlas.Specs.Full.GA.QuotientFootprints

noncomputable section
namespace ImplicitAtlas.Full.GA

variable {ι : Type} {L : Labels ι} {C : Charts L} (P : Footprints C) (I J : Finset ι)
example (h : I ⊆ J) (y z : ↥(extraZero C I J)) :
    P.psi I J h y = P.psi I J h z ↔
      ∃ g : Gamma L J, gammaRes L h g = gammaOne L I ∧ C.act J g y.val = z.val :=
  P.orbit I J h y z
example (h : I ⊆ J) : IsOpenMap (P.psi I J h) ∧ Function.Surjective (P.psi I J h) :=
  ⟨P.opn I J h, P.surj I J h⟩
example [DecidableEq ι] (hc : Compatible P) (y : C.space J) (x : C.space I)
    (h : Foot P I J y x) : y ∈ C.bd J ↔ x ∈ C.bd I :=
  hc.2.2.2.2.2.2 I J y x h

end ImplicitAtlas.Full.GA
end
