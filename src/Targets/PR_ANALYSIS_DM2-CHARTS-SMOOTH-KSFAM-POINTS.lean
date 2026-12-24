import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Points.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

theorem verify_ksfam_points :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    ∃ p : Fin (3*g+n-3) → A.val.curve.N, Function.Injective p ∧
      (∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) ∧
      ∀ (v : BaseModel g n) (η : A.val.curve.N → ℂ),
      (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ,
      AnalyticAt ℂ h (chartAt ℂ x x) ∧
      (∀ᶠ z in 𝓝 (chartAt ℂ x x),
        η ((chartAt ℂ x).symm z) / chartFactor A.val.curve.N x z = h z) ∧
      ((∃ j : Fin n, A.val.curve.ν x = A.val.mark j) → h (chartAt ℂ x x) = 0)) →
      (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
        η ((chartAt ℂ (p i)).symm z) / chartFactor A.val.curve.N (p i) z =
        v i / (z - chartAt ℂ (p i) (p i)) + h z) → v = 0 :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.chooseMarkedSchifferPoints
