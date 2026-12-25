import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.Converge.Estimates.Basic
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinNonlinear.Solver.NodalDatum
open Set Filter Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {m δ : ℕ}
  (D : NodalDatum E m δ)
theorem verify_pr_analysis_dm2_node_cousin_solver_v2_converge_estimates :
    ∃ (K r s0 Mg A : ℝ), 0 ≤ K ∧ 0 < r ∧ 0 < s0 ∧ 0 ≤ Mg ∧ 1 ≤ A ∧
    (∀ i j, ∀ z ∈ D.KΩ (7 / 8) i j,
      ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ),
        r ≤ R ∧ HasFPowerSeriesOnBall (fun q : ℂ × E => D.g i j q.1 q.2) p x0
          (ENNReal.ofReal R) ∧
        (∀ k, ‖p k‖ ≤ K / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4) ∧
    (∀ i j, ∀ z ∈ D.KΩ (7 / 8) i j, ∀ s : E, ‖s‖ ≤ s0 →
      AnalyticAt ℂ (fun q : ℂ × E => D.g' i j q.1 q.2) (z, s) ∧ ‖D.g' i j z s‖ ≤ Mg) ∧
    (∀ i j, ∀ z ∈ D.Nc i j,
      ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ),
        r ≤ R ∧ HasFPowerSeriesOnBall (fun q : ℂ × E => D.x i j q.1 q.2) p x0
          (ENNReal.ofReal R) ∧
        (∀ k, ‖p k‖ ≤ K / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4) ∧
    (∀ i j, ∀ z ∈ D.Nc i j,
      ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ),
        r ≤ R ∧ HasFPowerSeriesOnBall (fun q : ℂ × E => D.y i j q.1 q.2) p x0
          (ENNReal.ofReal R) ∧
        (∀ k, ‖p k‖ ≤ K / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4) ∧
    (∀ i j, ∀ z ∈ D.Nc i j, ∀ s : E, ‖s‖ ≤ s0 →
      AnalyticAt ℂ (fun q : ℂ × E => D.x' i j q.1 q.2) (z, s) ∧ ‖D.x' i j z s‖ ≤ Mg) ∧
    (∀ i j, ∀ z ∈ D.Nc i j, ∀ s : E, ‖s‖ ≤ s0 →
      AnalyticAt ℂ (fun q : ℂ × E => D.y' i j q.1 q.2) (z, s) ∧ ‖D.y' i j z s‖ ≤ Mg) ∧
    (∀ j, ∀ s : E, ‖s‖ ≤ s0 → ‖D.τ j s‖ ≤ Mg ∧ ‖D.τ' j s‖ ≤ Mg) ∧
    (∀ i j, ∀ z ∈ D.KΩ (7 / 8) i j,
      deriv (D.Gc i j) z ≠ 0 ∧ ‖(deriv (D.Gc i j) z)⁻¹‖ ≤ A ∧
      ‖(fderiv ℂ (fun q : ℂ × E => D.g i j q.1 q.2) (z, 0)).comp
          (ContinuousLinearMap.inr ℂ ℂ E)‖ ≤ A) ∧
    (∀ i j, ∀ z ∈ D.Nm i j, ‖z‖ < 7 / 8 → D.x i j z 0 ≠ 0 → deriv (D.xb i j) z ≠ 0) ∧
    (∀ i j, ∀ z ∈ D.Nm i j, ‖z‖ < 7 / 8 → D.y i j z 0 ≠ 0 → deriv (D.yb i j) z ≠ 0) ∧
    (∀ i j, ∀ z ∈ D.Nc i j,
      ‖(fderiv ℂ (fun q : ℂ × E => D.x i j q.1 q.2) (z, 0)).comp
          (ContinuousLinearMap.inr ℂ ℂ E)‖ ≤ A) ∧
    (∀ i j, ∀ z ∈ D.Nc i j,
      ‖(fderiv ℂ (fun q : ℂ × E => D.y i j q.1 q.2) (z, 0)).comp
          (ContinuousLinearMap.inr ℂ ℂ E)‖ ≤ A) :=
  exists_estimates D
