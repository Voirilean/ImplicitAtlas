import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder

noncomputable section
namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

example (u u' : FlowFactors t) : u ≤ u' ↔ FlowFactors.Le u u' := FlowFactors.le_def u u'

example (u : FlowFactors t) : u ≤ FlowFactors.top t := FlowFactors.le_top u

example {u u' : FlowFactors t} (h : u ≤ u') : u'.codim ≤ u.codim := FlowFactors.codim_antitone h

example (u : FlowFactors t) : u.codim = 0 ↔ u = FlowFactors.top t :=
  FlowFactors.codim_eq_zero_iff u

example (t : FlowTriple P) (i : Fin (FlowFactors.top t).m) : (FlowFactors.top t).factor i = t :=
  FlowFactors.top_factor t i

example (u : FlowFactors t) (h : u.codim ≠ 0) :
    ∃ (u' : FlowFactors t) (c : FlowFactors.Coarsens u u'), c.IsProd ∨ c.IsFace :=
  u.exists_elementary h

example {u u' : FlowFactors t} (c : FlowFactors.Coarsens u u') (hc : c.IsProd ∨ c.IsFace) :
    u'.codim + 1 = u.codim := c.codim_elementary hc

example (u u' : FlowFactors t) :
    u ≤ u' ↔ Relation.ReflTransGen
      (fun a b : FlowFactors t => ∃ c : FlowFactors.Coarsens a b, c.IsProd ∨ c.IsFace) u u' :=
  FlowFactors.le_iff_reflTransGen u u'

end ImplicitAtlas.Full.FA
end
