import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Tail

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_MODEL_BOUND_PATCH_TAIL :
  ∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
    ∀ (P : FloerPatch x.raw) (y : PlaneCoord), y ∈ closure P.region → c.cut < |y 1| →
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ f : FloerAlong x.raw, IsPeriodicAE f → x.raw.IsLocalSobolev m f →
      (∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)) →
      chartSobolevNormVec (P.region ∩ Metric.ball y r) m 2 (P.expr f) ≤ C * c.alongNorm m x.raw.δ f :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Tail.tailLocalBound
