import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Impl.Full.FA.CoarseningOrder

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

example (u : FlowFactors t) : Coarsens u u := Coarsens.refl u

example {u v w : FlowFactors t} (c : Coarsens u v) (d : Coarsens v w) : Coarsens u w := c.trans d

example : PartialOrder (FlowFactors t) := inferInstance

example (u v : FlowFactors t) : u ≤ v ↔ Le u v := le_def u v

example (u : FlowFactors t) : 0 < u.m := u.m_pos

example (u : FlowFactors t) : u.ell ≤ t.n := u.ell_le

example {u v : FlowFactors t} (c : Coarsens u v) : v.m ≤ u.m := c.m_le

example {u v : FlowFactors t} (c : Coarsens u v) : u.ell ≤ v.ell := c.ell_le

example {u v : FlowFactors t} (h : u ≤ v) : v.codim ≤ u.codim := codim_antitone h

example {u v : FlowFactors t} (h : u < v) : v.codim < u.codim := codim_strictAnti h

end ImplicitAtlas.Full.FA.FlowFactors
end
