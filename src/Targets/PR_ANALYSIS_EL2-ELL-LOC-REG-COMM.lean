import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Commutator.Basic

open MeasureTheory
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier (mollKer)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Commutator

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-COMM** · Pardon B.5.2 (B.5.8): mollifier commutator. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_COMM {ι : Type} [Fintype ι] :
    (∃ C : ℝ, 0 < C ∧ ∀ (v : PlaneCoord) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (∫ z, ‖z‖ * |mollKer ε z| ∂volume ≤ C) ∧
      (∫ z, (‖z‖ * |mollKer ε z|) ^ 2 ∂volume ≤ C) ∧
      (∫ z, ‖z‖ * |fderiv ℝ (mollKer ε) z v| ∂volume ≤ C * ‖v‖) ∧
      (∫ z, (‖z‖ * |fderiv ℝ (mollKer ε) z v|) ^ 2 ∂volume ≤ C * ‖v‖ ^ 2 * ε⁻¹ ^ 2)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 0 ≤ L → ∀ κ : PlaneCoord → ℝ, Measurable κ →
      ∀ M : PlaneCoord → Matrix ι ι ℝ, (∀ i j, Measurable (fun x => M x i j)) →
      (∀ x y, κ (x - y) ≠ 0 → ∀ i j, |M x i j - M y i j| ≤ L * ‖x - y‖) →
      ∀ g : PlaneCoord → ι → ℝ, (∀ i, AEStronglyMeasurable (fun y => g y i) volume) →
        Integrable (fun y => ∑ i, g y i ^ 2) volume →
        Integrable (fun z => ‖z‖ * |κ z|) volume →
        Integrable (fun z => (‖z‖ * |κ z|) ^ 2) volume →
        ∫ x, ∑ i, (∫ y, (κ (x - y) • (M x - M y).mulVec (g y)) i ∂volume) ^ 2 ∂volume ≤
          (C * L * ∫ z, ‖z‖ * |κ z| ∂volume) ^ 2 * ∫ y, ∑ i, g y i ^ 2 ∂volume) :=
  ⟨kernelMoments, commutatorBound (ι := ι)⟩
