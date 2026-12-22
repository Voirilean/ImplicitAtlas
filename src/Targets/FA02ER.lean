import Mathlib
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Specs.Full.FA.FModuleDef
import ImplicitAtlas.Impl.Full.FA.DecompositionPrecedence

noncomputable section
namespace ImplicitAtlas.Full.FA
variable {Z : SemiBase} {P : Generators Z}
example (Z : SemiBase) (P : Generators Z) : decomposition_factors_precede Z P :=
  Decomposition.factors_precede Z P


end ImplicitAtlas.Full.FA
end
