import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.OrbitOpen.Complex

open scoped Manifold ContDiff Topology

theorem verify_PRC05E_ORBIT_OPEN_L1 :
    (∀ {U : Set ℂ} {g : ℂ → ℂ}, DifferentiableOn ℂ g U → IsOpen U → ∀ {s : Set ℂ}, s ⊆ U →
        IsOpen s → IsPreconnected s → (∃ z ∈ s, deriv g z ≠ 0) → IsOpen (g '' s)) ∧
    (∀ {U : Set ℂ} {g : ℂ → ℂ}, DifferentiableOn ℂ g U → IsOpen U → ∀ {t₀ : ℂ}, t₀ ∈ U →
        deriv g t₀ ≠ 0 → ∃ r : ℝ, 0 < r ∧ Metric.ball t₀ r ⊆ U ∧
          ∀ z ∈ Metric.ball t₀ r, g z = g t₀ → z = t₀) ∧
    (∀ {g : ℂ → ℂ} {t₀ : ℂ} {r : ℝ}, DifferentiableOn ℂ g (Metric.ball t₀ r) →
        (∀ z ∈ Metric.ball t₀ r, deriv g z = 0) → ∀ {z : ℂ}, z ∈ Metric.ball t₀ r → g z = g t₀) :=
  ⟨ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Complex.isOpen_image_of_deriv_ne_zero,
    ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Complex.exists_ball_inj_of_deriv_ne_zero,
    ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Complex.eq_const_of_deriv_eq_zero_on_ball⟩