import ImplicitAtlas.Specs.Full.FA.FlowFactors

namespace ImplicitAtlas.Full.FA

/-- Def. 7.1.5: the codimension of a flow factor is `(m - 1) + (n - ℓ)` (definitional). -/
theorem FlowFactors.codim_impl {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} (u : FlowFactors t) :
    u.codim = (u.m - 1) + (t.n - u.ell) := FlowFactors.codim_def u

end ImplicitAtlas.Full.FA
