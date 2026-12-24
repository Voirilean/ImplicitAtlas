import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.NormalLimit.Basic

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.NormalLimit

theorem verify_pr_analysis_dm2_asm_isomprop_normlim :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n)
      (hn : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B)
      {V₀ : Set F.B} {m : ℕ} {Ψ : Fin m → ℂ → F.B → F.T},
      IsOpen V₀ → b ∈ V₀ →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V₀)) →
      (∀ a ∈ V₀, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
        ∀ j, ∀ w ∈ ball (0 : ℂ) 4, (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a) →
      ∀ (a c : ℕ → F.B), (∀ k, a k ∈ V₀) → (∀ k, c k ∈ V₀) →
        Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
        ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
        ∃ (ρ : ℝ) (φ : ℕ → ℕ), 0 < ρ ∧ ρ ≤ 1 ∧ StrictMono φ ∧
          (∀ j : Fin m, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
            ∃ (i : Fin m) (h : ℂ → ℂ),
              DifferentiableOn ℂ h (ball a₀ ρ) ∧ (∀ w ∈ ball a₀ ρ, ‖h w‖ ≤ 2) ∧
              ∀ (w : ℕ → ℂ) (w₁ : ℂ), Tendsto w atTop (𝓝 w₁) → w₁ ∈ ball a₀ ρ →
                Tendsto (fun k => realisedIso g n F (a (φ k)) (c (φ k)) (e (φ k)) (Ψ j (w k) (a (φ k))))
                  atTop (𝓝 (Ψ i (h w₁) b))) ∧
          (∀ j : Fin m, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
            ∃ (i : Fin m) (h : ℂ → ℂ),
              DifferentiableOn ℂ h (ball a₀ ρ) ∧ (∀ w ∈ ball a₀ ρ, ‖h w‖ ≤ 2) ∧
              ∀ (w : ℕ → ℂ) (w₁ : ℂ), Tendsto w atTop (𝓝 w₁) → w₁ ∈ ball a₀ ρ →
                Tendsto (fun k => realisedIso g n F (c (φ k)) (a (φ k)) ((e (φ k)).symm) (Ψ j (w k) (c (φ k))))
                  atTop (𝓝 (Ψ i (h w₁) b))) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.NormalLimit.normal_family_limit
