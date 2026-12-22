import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeightedInclusion
import ImplicitAtlas.Specs.Full.EL.LinearizedPerturbation

noncomputable section
namespace ImplicitAtlas.Full.EL

#check @LinearizedDatum
#check @LinearizedDatum.data
#check @LinearizedDatum.E
#check @LinearizedDatum.endDecay
#check @ZeroOrderPart
#check @ZeroOrderPart.ordinary
#check @ZeroOrderPart.weighted
#check @ZeroOrderPart.actsOnRepresentatives
#check @CompactZeroOrder
#check @NodalLifting
#check @LinearizedPerturbationAnalysis

example (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ)
    (R : ComparisonRealization L.data k δb δm) (x : R.XsW) (η : R.XtOrd)
    (h : R.opW x = R.incT η) (hl : NodalLifting L k δb δm R) : x ∈ Set.range R.incS :=
  hl x (Set.mem_range.mpr ⟨η, h.symm⟩)

example (ι : Type) [Fintype ι] [DecidableEq ι] (L : LinearizedDatum ι) (k : ℕ) (δb δm : ℝ)
    (R : ComparisonRealization L.data k δb δm) (Z : ZeroOrderPart L k δb δm R)
    (h : CompactZeroOrder L k δb δm R Z) : IsCompactOperator Z.weighted := h.2

end ImplicitAtlas.Full.EL
end
