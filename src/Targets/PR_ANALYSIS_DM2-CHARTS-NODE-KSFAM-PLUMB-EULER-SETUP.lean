import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Setup

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Setup

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_SETUP :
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
    IsOpen (cutSet u ρ) ∧
    (∀ k, IsOpen (diskSet u ρ k)) ∧
    Pairwise (fun k k' => Disjoint (diskSet u ρ k) (diskSet u ρ k')) ∧
    cutSet u ρ ∪ (⋃ k, diskSet u ρ k) = Set.univ ∧
    (∀ k, cutSet u ρ ∩ diskSet u ρ k = (u k).symm '' outerBand ρ) ∧
    (∀ k, Nonempty (Homeomorph ↥(outerBand ρ) ↥(cutSet u ρ ∩ diskSet u ρ k))) ∧
    (∀ k, Nonempty (Homeomorph ↥(Metric.ball (0 : ℂ) ρ) ↥(diskSet u ρ k))) ∧
    IsOpen (f '' cutSet u ρ) ∧
    Nonempty (Homeomorph ↥(cutSet u ρ) ↥(f '' cutSet u ρ)) ∧
    (∀ e, IsOpen (h e '' plumbAnn (s e) ρ) ∧
      Nonempty (Homeomorph ↥(plumbAnn (s e) ρ) ↥(h e '' plumbAnn (s e) ρ))) ∧
    (∀ e, (f '' cutSet u ρ) ∩ (h e '' plumbAnn (s e) ρ) =
      (h e '' outerBand ρ) ∪ (h e '' innerBand (s e) ρ)) ∧
    (∀ e, IsOpen (h e '' outerBand ρ) ∧ IsOpen (h e '' innerBand (s e) ρ)) ∧
    (∀ e, Nonempty (Homeomorph ↥(outerBand ρ) ↥(h e '' outerBand ρ)) ∧
      Nonempty (Homeomorph ↥(innerBand (s e) ρ) ↥(h e '' innerBand (s e) ρ))) ∧
    (Pairwise (fun e e' => Disjoint (h e '' outerBand ρ) (h e' '' outerBand ρ))) ∧
    (Pairwise (fun e e' => Disjoint (h e '' innerBand (s e) ρ) (h e' '' innerBand (s e') ρ))) ∧
    (∀ e e', Disjoint (h e '' outerBand ρ) (h e' '' innerBand (s e') ρ)) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Setup.plumbing_decomposition
