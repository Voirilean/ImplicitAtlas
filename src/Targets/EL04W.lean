import Mathlib
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
example : Prop := CylindricalEllipticAnalysis
example (bubble main : ℝ) : comparisonWeights bubble main true = (some bubble, main) := rfl
example (bubble main : ℝ) : comparisonWeights bubble main false = (none, main) := rfl

end ImplicitAtlas.Full.EL
end
