import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Separation.Basic

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

theorem verify_pr_analysis_dm2_asm_isomprop_sep :
    ∀ (g n : ℕ) (F : CurveFamilyData g n)
      (hn : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B)
      {V₀ : Set F.B} {m : ℕ} {Ψ : Fin m → ℂ → F.B → F.T},
      IsOpen V₀ → b ∈ V₀ →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V₀)) →
      (∀ a ∈ V₀, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
        ∀ j, ∀ w ∈ ball (0 : ℂ) 4, (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a) →
      ∃ (V₁ : Set F.B) (d : ℝ), IsOpen V₁ ∧ b ∈ V₁ ∧ IsCompact (closure V₁) ∧ closure V₁ ⊆ V₀ ∧
        0 < d ∧ d ≤ 1 ∧
        ∀ a ∈ V₁, ∀ j : Fin m, ∀ c : ℂ, ‖c‖ ≤ 2 → ∀ s t : Fin n,
          (∃ w ∈ closedBall c d, Ψ j w a = F.F.mark s a) →
          (∃ w' ∈ closedBall c d, Ψ j w' a = F.F.mark t a) → s = t :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Separation.uniform_mark_separation
