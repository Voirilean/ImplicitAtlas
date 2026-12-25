import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.Basic

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_MODEL_SEMINORM :
  ∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ),
    let S : Set (FloerAlong x.raw) := {f | IsPeriodicAE f ∧ x.raw.IsLocalSobolev m f ∧
      ∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)}
    (∀ f : FloerAlong x.raw, (∀ᵐ y : PlaneCoord, f y = 0) →
      f ∈ S ∧ c.alongNorm m x.raw.δ f = 0) ∧
    (∀ f ∈ S, ∀ g ∈ S, f + g ∈ S ∧
      c.alongNorm m x.raw.δ (f + g) ≤ c.alongNorm m x.raw.δ f + c.alongNorm m x.raw.δ g) ∧
    (∀ (a : ℝ), ∀ f ∈ S, a • f ∈ S ∧ c.alongNorm m x.raw.δ (a • f) = |a| * c.alongNorm m x.raw.δ f) ∧
    (∀ f : ℕ → FloerAlong x.raw, (∀ n, f n ∈ S) →
      (∀ n, c.alongNorm m x.raw.δ (f n) ≤ (1 / 2 : ℝ) ^ n) →
      ∀ᵐ y : PlaneCoord, Tendsto (fun n => f n y) atTop (𝓝 0)) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.alongSeminorm
