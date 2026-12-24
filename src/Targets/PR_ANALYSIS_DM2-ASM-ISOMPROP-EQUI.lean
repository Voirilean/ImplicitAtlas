import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Atlas
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Homology
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Equicontinuity.Basic

noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

theorem verify_pr_analysis_dm2_asm_isomprop_equi :
  ∀ (m : ℕ) (d η : ℝ), 0 < d → 0 < η → ∃ r > (0 : ℝ), r ≤ 1 ∧
    ∀ (N N' : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
      [TopologicalSpace N'] [T2Space N'] [CompactSpace N'] [ConnectedSpace N']
      [ChartedSpace ℂ N'] [IsManifold 𝓘(ℂ, ℂ) ω N']
      (A : HoloAtlas N) (A' : HoloAtlas N'), Fintype.card A'.J ≤ m →
      ∀ (n : ℕ) (p : Fin n → N) (p' : Fin n → N'),
      (3 ≤ n ∨ Module.finrank ℚ (VFC.HQ 1 N') ≠ 0) →
      (∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s t, p s ∈ A.ψ j '' closedBall c d →
        p t ∈ A.ψ j '' closedBall c d → s = t) →
      (∀ j (c : ℂ), ‖c‖ ≤ 2 → ∀ s t, p' s ∈ A'.ψ j '' closedBall c d →
        p' t ∈ A'.ψ j '' closedBall c d → s = t) →
      ∀ φ : N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ N', (∀ s, φ (p s) = p' s) →
      ∀ j (a : ℂ), ‖a‖ ≤ 2 → ∃ i, ∃ z0 ∈ ball (0 : ℂ) 1,
        ∀ w ∈ ball a r, φ (A.ψ j w) ∈ A'.ψ i '' closedBall z0 η :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.uniform_equicontinuity
