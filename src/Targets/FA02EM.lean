import Mathlib
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Impl.Full.FA.ProductStepFactors

noncomputable section
namespace ImplicitAtlas.Full.FA
variable {Z : SemiBase} {P : Generators Z}
example {t : FlowTriple P} {a b : FlowFactors t}
    (c : FlowFactors.Coarsens a b) (h : c.IsProd) (i : Fin b.m) :
    (∃ j : Fin a.m, b.factor i = a.factor j) ∨
    (∃ j l : Fin a.m, l.val = j.val + 1 ∧
      Nonempty (ProdDatum (b.factor i) (a.factor j) (a.factor l))) :=
  c.prod_factor h i


end ImplicitAtlas.Full.FA
end
