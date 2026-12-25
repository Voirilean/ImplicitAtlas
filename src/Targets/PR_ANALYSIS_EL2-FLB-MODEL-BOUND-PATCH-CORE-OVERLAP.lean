import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Overlap

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_MODEL_BOUND_PATCH_CORE_OVERLAP :
  ∀ (x : FloerOperatorDatum) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
  ∀ (P Q : FloerPatch x.raw) (y : PlaneCoord), y ∈ closure P.region → y ∈ Q.region →
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ f : FloerAlong x.raw, x.raw.IsLocalSobolev m f →
      chartSobolevNormVec (P.region ∩ Metric.ball y r) m 2 (P.expr f) ≤
        C * chartSobolevNormVec Q.region m 2 (Q.expr f) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Overlap.overlapBound
