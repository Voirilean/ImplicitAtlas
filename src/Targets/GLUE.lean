import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Gluing.Basic

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

theorem verify_pr_analysis_dm2_asm_isomprop_glue :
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
        ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ γ : MarkedCurve.Iso (F.obj b).val (F.obj b).val,
          ∀ (x₀ : (F.obj b).val.curve.C) (x : (k : ℕ) → (F.obj (a (φ k))).val.curve.C),
            Tendsto (fun k => ((F.realise (a (φ k)) (x k)).val : F.T)) atTop (𝓝 ((F.realise b x₀).val)) →
            Tendsto (fun k => ((F.realise (c (φ k)) ((e (φ k)).hom (x k))).val : F.T))
              atTop (𝓝 ((F.realise b (γ.hom x₀)).val)) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Gluing.isom_limit
