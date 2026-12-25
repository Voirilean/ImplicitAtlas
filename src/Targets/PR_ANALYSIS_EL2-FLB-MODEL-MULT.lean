import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.Basic

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_MODEL_MULT :
  ∀ (n m l k : ℕ), 4 ≤ k → ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V →
    IsChartRelCompact V U →
    ∀ (W K : Set (ℝ × (Fin n → ℝ))), IsOpen W → IsCompact K → K ⊆ W →
    ∀ Φ : ℝ × (Fin n → ℝ) → (Fin m → ℝ) →L[ℝ] (Fin l → ℝ), ContDiffOn ℝ ∞ Φ W →
    ∀ R : ℝ≥0∞, R ≠ ⊤ → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (f : PlaneCoord → Fin n → ℝ) (g : PlaneCoord → Fin m → ℝ),
        ContinuousOn f U → (∀ y ∈ U, (y 0, f y) ∈ K) →
        (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
        (∀ i, IsChartSobolev U k 2 (fun y => g y i)) →
        (∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) (g y) j)) ∧
        (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) (g y) j)) ≤
          C * ∑ i, chartSobolevENorm U k 2 (fun y => g y i) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Multiplier.linearMultiplier
