import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Norm.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_NORM :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] (E : Type) [Finite E] (u : E × Bool → PartialHomeomorph X ℂ)
    (ρ : ℝ) (s : E → ℂ),
    0 < ρ →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k) (u k).source) →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k).symm (u k).target) →
    (∀ k, Metric.closedBall 0 ρ ⊆ (u k).target) →
    Pairwise (fun k k' => Disjoint ((u k).symm '' Metric.closedBall 0 ρ)
      ((u k').symm '' Metric.closedBall 0 ρ)) →
    (∀ e, s e ≠ 0) → (∀ e, ‖s e‖ < ρ ^ 2 / 4) →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ChartedSpace ℂ Y) (_ : IsManifold 𝓘(ℂ, ℂ) ω Y)
      (f : PartialHomeomorph X Y) (h : E → PartialHomeomorph ℂ Y),
      f.source = (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ ∧
      (∀ e, (h e).source = {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f f.source ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f.symm f.target ∧
      (∀ e, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e) (h e).source ∧
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e).symm (h e).target) ∧
      (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e x = f ((u (e, true)).symm x)) ∧
      (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e (s e / x) = f ((u (e, false)).symm x)) ∧
      f.target ∪ (⋃ e, (h e).target) = univ ∧
      (∀ e x, ‖s e‖ / ρ < ‖x‖ → ‖x‖ ≤ ρ / 2 → ‖s e / x‖ ≤ ρ / 2 → h e x ∉ f.target) ∧
      Pairwise (fun e e' => Disjoint (h e).target (h e').target) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.plumbingNormalization
