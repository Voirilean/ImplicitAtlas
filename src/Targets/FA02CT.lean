import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowFactorsCore
import ImplicitAtlas.Impl.Full.FA.CoarseningOrder
import ImplicitAtlas.Impl.Full.FA.TrivialDecomposition

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

example (u : FlowFactors t) : u ≤ top t := le_top u

example (t : FlowTriple P) : (top t).codim = 0 := codim_top t

example (u : FlowFactors t) : u.codim = 0 ↔ u = top t := codim_eq_zero_iff u

example (t : FlowTriple P) (i : Fin (top t).m) : (top t).factor i = t := top_factor t i

end ImplicitAtlas.Full.FA.FlowFactors
end
