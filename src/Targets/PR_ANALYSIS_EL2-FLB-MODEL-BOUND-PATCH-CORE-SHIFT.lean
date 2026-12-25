import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Shift

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_MODEL_BOUND_PATCH_CORE_SHIFT :
  ∀ (X : FloerCylinderInput) (Q : FloerPatch X) (n : ℤ),
    ∃ Q' : FloerPatch X,
      Q'.region = (fun y : PlaneCoord => y + n • planeDir 0) ⁻¹' Q.region ∧
      ∀ (m : ℕ) (f : FloerAlong X), IsPeriodicAE f → X.IsLocalSobolev m f →
        chartSobolevNormVec Q'.region m 2 (Q'.expr f) =
          chartSobolevNormVec Q.region m 2 (Q.expr f) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Shift.shiftPatchNorm
