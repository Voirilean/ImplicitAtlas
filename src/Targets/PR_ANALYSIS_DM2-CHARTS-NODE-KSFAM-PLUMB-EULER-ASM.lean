import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_ASM :
∀ (X Y : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y] (E : Type) [Fintype E]
    (u : E × Bool → PartialHomeomorph X ℂ) (ρ : ℝ) (s : E → ℂ) (f : X → Y) (h : E → ℂ → Y),
    0 < ρ →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k) (u k).source) →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k).symm (u k).target) →
    (∀ k, Metric.closedBall 0 ρ ⊆ (u k).target) →
    Pairwise (fun k k' => Disjoint ((u k).symm '' Metric.closedBall 0 ρ)
      ((u k').symm '' Metric.closedBall 0 ρ)) →
    (∀ e, s e ≠ 0) → (∀ e, ‖s e‖ < ρ ^ 2 / 4) →
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ →
    Set.InjOn f (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ →
    (∀ U ⊆ (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ, IsOpen U → IsOpen (f '' U)) →
    (∀ e, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e) {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) →
    (∀ e, Set.InjOn (h e) {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) →
    (∀ e, ∀ U ⊆ {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}, IsOpen U → IsOpen (h e '' U)) →
    (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e x = f ((u (e, true)).symm x)) →
    (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e (s e / x) = f ((u (e, false)).symm x)) →
    f '' (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ ∪
      (⋃ e, h e '' {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) = Set.univ →
    (∀ e x, ‖s e‖ / ρ < ‖x‖ → ‖x‖ ≤ ρ / 2 → ‖s e / x‖ ≤ ρ / 2 →
      h e x ∉ f '' (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ) →
    Pairwise (fun e e' => Disjoint (h e '' {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ})
      (h e' '' {x : ℂ | ‖s e'‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ})) →
    Module.finrank ℚ (VFC.HQ 1 Y) + 2 * Nat.card (ConnectedComponents X) =
      Module.finrank ℚ (VFC.HQ 1 X) + 2 * Nat.card (ConnectedComponents Y) + 2 * Fintype.card E :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.plumbing_finrank_H1
