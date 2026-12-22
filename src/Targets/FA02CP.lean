import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Impl.Full.FA.ProductCoarsening

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

example {u v : FlowFactors t} (c : Coarsens u v) (h : v.m < u.m) :
    ∃ w : FlowFactors t, Nonempty (Coarsens u w) ∧ w.m + 1 = u.m ∧ w.ell = u.ell ∧ Le w v := c.product_step h

end ImplicitAtlas.Full.FA.FlowFactors
end
