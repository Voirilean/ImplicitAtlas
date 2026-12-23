import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EQ.PrincipalFaces
import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains

noncomputable section
namespace ImplicitAtlas.Full.EQ

example (M A : Type) (k : A →₀ ℕ) :
    augmentedSource M A k = (M × ((a : A) → mfSimplex (k a))) := rfl
example {A : Type} (q : ℕ) (k : A →₀ ℕ) :
    augmentedDegree q k = q + k.sum (fun _ n => n) := rfl
example {I J E F : Type} (i : I → J) (t : E → F) :
    principalMono i t ↔ Function.Injective i ∧ Function.Injective t := Iff.rfl

end ImplicitAtlas.Full.EQ
end
