import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Equidisc.Basic

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

theorem verify_pr_analysis_dm2_asm_isomprop_equif :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n)
      (hn : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B)
      {V₀ : Set F.B} {m : ℕ} {Ψ : Fin m → ℂ → F.B → F.T},
      IsOpen V₀ → b ∈ V₀ →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V₀)) →
      (∀ a ∈ V₀, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
        ∀ j, ∀ w ∈ ball (0 : ℂ) 4, (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a) →
      ∃ (V₁ : Set F.B) (r η : ℝ), IsOpen V₁ ∧ b ∈ V₁ ∧ IsCompact (closure V₁) ∧ closure V₁ ⊆ V₀ ∧
        0 < r ∧ r ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
        ∀ a ∈ V₁, ∀ c ∈ V₁, ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
          ∀ j : Fin m, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 → ∃ i : Fin m, ∃ z0 ∈ ball (0 : ℂ) 1,
            ∀ w ∈ ball a₀ r, ∀ x : (F.obj a).val.curve.C,
              (F.realise a x).val = Ψ j w a →
              ∃ z ∈ closedBall z0 η, (F.realise c (e.hom x)).val = Ψ i z c :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Equidisc.uniform_equidisc
