import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeightedInclusion

noncomputable section
namespace ImplicitAtlas.Full.EL

#check @ordinarySrcSections
#check @ordinarySrcNorm
#check @ordinaryTgtSections
#check @ordinaryTgtNorm
#check @ComparisonRealization
#check @ComparisonRealization.opOrd
#check @ComparisonRealization.opW
#check @ComparisonRealization.incS
#check @ComparisonRealization.incT
#check @ComparisonRealization.incS_injective
#check @ComparisonRealization.incT_injective
#check @ComparisonRealization.incT_dense
#check @ComparisonRealization.commute
#check @WeightedInclusionStatement

example (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ)
    (δb δm : ℝ) (R : ComparisonRealization D k δb δm) (x : R.XsOrd) :
    R.opW (R.incS x) = R.incT (R.opOrd x) := R.commute x

end ImplicitAtlas.Full.EL
end
