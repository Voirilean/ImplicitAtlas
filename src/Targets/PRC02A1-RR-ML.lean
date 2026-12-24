import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM

theorem verify_PRC02A1_RR_ML (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (D E : M → ℤ) (p : M) (hD : (Function.support D).Finite)
    (hp : E p = D p + 1)
    (hne : ∀ x, x ≠ p → E x = D x) :
    (∃ q ∈ diffSpace M 0 E, ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 0 =
              (z - chartAt ℂ p p) ^ (-D p) * h z) ∨
      (∃ q ∈ diffSpace M 1 (fun x => -D x), ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ 1 =
              (z - chartAt ℂ p p) ^ (E p) * h z) :=
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.jump_or_jump M D E p hD hp hne
