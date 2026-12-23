import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HF.FloerThickening
import ImplicitAtlas.Specs.Full.AN.GluingOrientation
import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Specs.Full.HF.FloerAtlas

noncomputable section
namespace ImplicitAtlas.Full.HF

example (gp gq : ℤ) (n c : ℕ) :
    flowDimension gp gq n c = gq - gp + (n : ℤ) - 1 - (c : ℤ) := rfl
example {X V W : Type} [TopologicalSpace X] [TopologicalSpace V]
    [TopologicalSpace W] {s : X → W} {x : X} (a : ProjectionChart (V := V) s x) :
    IsOpen a.source ∧ IsOpen a.target ∧ x ∈ a.source ∧
      ∀ y : ↥a.source, (a.coord y).val.2 = s y.val :=
  ⟨a.srcOpen, a.tgtOpen, a.atPoint, a.projects⟩

end ImplicitAtlas.Full.HF
end
