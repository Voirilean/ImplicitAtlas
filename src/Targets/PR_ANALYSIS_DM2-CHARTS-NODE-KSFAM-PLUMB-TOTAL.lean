import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Total.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_TOTAL :
  ∀ (m : ℕ) (E : Type) [Fintype E] [DecidableEq E]
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin (m + 1) → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) ω M] [Nonempty M]
    (P : Set (Fin m → ℂ)) (q : M → (Fin m → ℂ)) (ρ : ℝ)
    (j : E × Bool → PartialHomeomorph ((Fin m → ℂ) × ℂ) M),
    IsOpen P → P.Nonempty → 0 < ρ →
    ContMDiff 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin m → ℂ) ω q → (∀ x, q x ∈ P) →
    (∀ K, IsCompact K → K ⊆ P → IsCompact (q ⁻¹' K)) →
    (∀ k, ContMDiffOn 𝓘(ℂ, (Fin m → ℂ) × ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ω (j k) (j k).source) →
    (∀ k, ContMDiffOn 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, (Fin m → ℂ) × ℂ) ω (j k).symm (j k).target) →
    (∀ k, P ×ˢ Metric.closedBall 0 ρ ⊆ (j k).source) →
    (∀ k, ∀ c ∈ (j k).source, q (j k c) = c.1) →
    Pairwise (fun k k' => Disjoint (j k '' (P ×ˢ Metric.closedBall 0 ρ))
      (j k' '' (P ×ˢ Metric.closedBall 0 ρ))) →
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T)
      (_ : ChartedSpace ((Fin (m + 1) → ℂ) × (E → ℂ)) T)
      (_ : IsManifold 𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ)) ω T)
      (proj : T → (Fin m → ℂ) × (E → ℂ))
      (a : PartialHomeomorph (M × (E → ℂ)) T)
      (b : (e : E) → PartialHomeomorph (ℂ × ℂ × (Fin m → ℂ) × ({e' : E // e' ≠ e} → ℂ)) T),
      a.source = {c | (∀ e, ‖c.2 e‖ < ρ ^ 2 / 4) ∧
        ∀ k, c.1 ∉ j k '' (P ×ˢ Metric.closedBall 0 (ρ / 2))} ∧
      (∀ e, (b e).source = {d | ‖d.1‖ < ρ ∧ ‖d.2.1‖ < ρ ∧ ‖d.1 * d.2.1‖ < ρ ^ 2 / 4 ∧
        d.2.2.1 ∈ P ∧ ∀ e', ‖d.2.2.2 e'‖ < ρ ^ 2 / 4}) ∧
      ContMDiff 𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ)) 𝓘(ℂ, (Fin m → ℂ) × (E → ℂ)) ω proj ∧
      (∀ x, (proj x).1 ∈ P ∧ ∀ e, ‖(proj x).2 e‖ < ρ ^ 2 / 4) ∧
      (∀ K, IsCompact K → (∀ c ∈ K, c.1 ∈ P ∧ ∀ e, ‖c.2 e‖ < ρ ^ 2 / 4) →
        IsCompact (proj ⁻¹' K)) ∧
      ContMDiffOn (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ))
        𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ)) ω a a.source ∧
      ContMDiffOn 𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ))
        (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, E → ℂ)) ω a.symm a.target ∧
      (∀ e, ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ) × ({e' : E // e' ≠ e} → ℂ))
          𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ)) ω (b e) (b e).source ∧
        ContMDiffOn 𝓘(ℂ, (Fin (m + 1) → ℂ) × (E → ℂ))
          𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ) × ({e' : E // e' ≠ e} → ℂ)) ω (b e).symm (b e).target) ∧
      (∀ c ∈ a.source, proj (a c) = (q c.1, c.2)) ∧
      (∀ e, ∀ d ∈ (b e).source, proj (b e d) =
        (d.2.2.1, Function.extend Subtype.val d.2.2.2 (fun _ => d.1 * d.2.1))) ∧
      a.target ∪ (⋃ e, (b e).target) = univ ∧
      Pairwise (fun e e' => Disjoint (b e).target (b e').target) ∧
      (∀ c ∈ a.source, ∀ e, ∀ d ∈ (b e).source, a c = b e d ↔
        ∃ (t : Fin m → ℂ) (z : ℂ), ρ / 2 < ‖z‖ ∧ ‖z‖ < ρ ∧ t ∈ P ∧
          (c.1 = j (e, true) (t, z) ∧ d = (z, c.2 e / z, t, fun e' => c.2 e'.1) ∨
            c.1 = j (e, false) (t, z) ∧ d = (c.2 e / z, z, t, fun e' => c.2 e'.1))) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.plumbingTotalSpace
