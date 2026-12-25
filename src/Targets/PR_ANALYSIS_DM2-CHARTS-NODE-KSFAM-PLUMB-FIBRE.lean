import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Specs.Full.DM.CurveIsomorphismClasses
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Fibre.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_ksfam_plumb_fibre :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n) (Γ : NodalCurve) (mark : Fin n → Γ.C)
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] (τ : A.val.curve.N ≃ₜ X) (E : Type) [Fintype E]
    (node : E → A.val.curve.C) (p : E × Bool → A.val.curve.N)
    (u : E × Bool → PartialHomeomorph X ℂ) (ρ : ℝ) (s : E → ℂ) (f : X → Γ.N)
    (h : E → ℂ → Γ.N),
    Function.Injective node → Function.Injective p →
    (∀ e b, A.val.curve.ν (p (e, b)) = node e) →
    0 < ρ →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k) (u k).source) →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k).symm (u k).target) →
    (∀ k, Metric.closedBall 0 ρ ⊆ (u k).target) →
    (∀ k, τ (p k) ∈ (u k).source ∧ u k (τ (p k)) = 0) →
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
    (∀ a, (a ∈ A.val.curve.branchPoints ∧ A.val.curve.ν a ∉ Set.range node) ∨
        A.val.curve.ν a ∈ Set.range A.val.mark →
      ∀ k, τ a ∉ (u k).symm '' Metric.closedBall 0 ρ) →
    (∀ y z : Γ.N, (y ≠ z ∧ Γ.ν y = Γ.ν z) ↔ ∃ a b, A.val.curve.Paired a b ∧
      A.val.curve.ν a ∉ Set.range node ∧ y = f (τ a) ∧ z = f (τ b)) →
    (∀ i a, A.val.curve.ν a = A.val.mark i → mark i = Γ.ν (f (τ a))) →
    ∃ (hlegal : legalMarks Γ.ν mark) (hgen : Γ.arithmeticGenus = g),
      IsStable (markedRelation g n) ⟨Γ, mark, hlegal, hgen⟩ :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.plumbedFibreStable
