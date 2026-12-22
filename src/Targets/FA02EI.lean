import Mathlib
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Impl.Full.FA.FaceStepFactors

noncomputable section
namespace ImplicitAtlas.Full.FA
variable {Z : SemiBase} {P : Generators Z}
example {t : FlowTriple P} {a b : FlowFactors t}
    (c : FlowFactors.Coarsens a b) (h : c.IsFace) (i : Fin b.m) :
    ∃ j : Fin a.m, i.val = j.val ∧
      (b.factor i = a.factor j ∨ Nonempty (FaceDatum (b.factor i) (a.factor j))) :=
  c.face_factor h i


end ImplicitAtlas.Full.FA
end
