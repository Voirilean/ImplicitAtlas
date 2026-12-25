import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Cover

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_MODEL_BOUND_PATCH_COVER :
  ∀ (d m N : ℕ) (U : Set PlaneCoord) (V : Fin N → Set PlaneCoord),
   IsOpen U → (∀ j, IsOpen (V j)) → (∀ j, V j ⊆ U) → U ⊆ ⋃ j, V j →
   ∀ f : PlaneCoord → Fin d → ℝ, IsChartSobolevVec U m 2 f →
      chartSobolevNormVec U m 2 f ≤ ∑ j, chartSobolevNormVec (V j) m 2 f :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Cover.finiteCoverNorm
