import Mathlib
import ImplicitAtlas.Specs.Full.AN.NodalFamily

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.AN

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  (IM : ModelWithCorners ℝ EM HM) (IC : ModelWithCorners ℝ EC HC)
  {Mbar : Type} [TopologicalSpace Mbar] [ChartedSpace HM Mbar]
  {C : Type} [TopologicalSpace C] [ChartedSpace HC C] {m : ℕ}

example (F : NodalCurveFamily Mbar C m) (i : Fin m) (s : Mbar) : F.proj (F.mark i s) = s :=
  F.mark_section i s
example (F : NodalCurveFamily Mbar C m) :
    F.smoothLocus IM IC = {c | Function.Surjective (mfderiv IC IM F.proj c)} := rfl
example (F : NodalCurveFamily Mbar C m) (s : Mbar) : F.fibre s = F.proj ⁻¹' {s} := rfl

end ImplicitAtlas.Full.AN
end
