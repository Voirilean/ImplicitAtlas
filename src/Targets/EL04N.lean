import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
variable {W Y V Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
example : Prop := CompactNormalizationAnalysis
example (D : W →L[ℝ] Y) (L : Submodule ℝ W) (x : L) :
    restrictedOperator D L x = D x.val := rfl

end ImplicitAtlas.Full.EL
end
