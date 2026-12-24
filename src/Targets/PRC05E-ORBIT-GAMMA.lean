import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.DiscreteSubgroup.Basic

open scoped Manifold ContDiff Topology QuotientAddGroup

theorem verify_PRC05E_ORBIT_GAMMA :
    (∀ (Γ : AddSubgroup ℂ), (∃ r : ℝ, 0 < r ∧ ∀ γ ∈ Γ, Complex.abs γ < r → γ = 0) →
      ((∀ γ : ℂ, γ ∈ Γ → γ = 0) ∨
    (∃ w : ℂ, w ≠ 0 ∧ ∀ γ : ℂ, γ ∈ Γ ↔ ∃ n : ℤ, γ = (n : ℂ) * w) ∨
    (∃ w1 w2 : ℂ, w1.re * w2.im - w1.im * w2.re ≠ 0 ∧
      ∀ γ : ℂ, γ ∈ Γ ↔ ∃ a b : ℤ, γ = (a : ℂ) * w1 + (b : ℂ) * w2))) ∧
    (∀ (Γ : AddSubgroup ℂ), (∀ γ : ℂ, γ ∈ Γ → γ = 0) → Nonempty ((ℂ ⧸ Γ) ≃ₜ ℂ)) ∧
    (∀ (Γ : AddSubgroup ℂ) (w : ℂ), w ≠ 0 →
      (∀ γ : ℂ, γ ∈ Γ ↔ ∃ n : ℤ, γ = (n : ℂ) * w) → Nonempty ((ℂ ⧸ Γ) ≃ₜ ℂˣ)) ∧
    (∀ (Γ : AddSubgroup ℂ) (w1 w2 : ℂ), w1.re * w2.im - w1.im * w2.re ≠ 0 →
      (∀ γ : ℂ, γ ∈ Γ ↔ ∃ a b : ℤ, γ = (a : ℂ) * w1 + (b : ℂ) * w2) → CompactSpace (ℂ ⧸ Γ)) :=
  ⟨fun Γ hΓ => ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.discrete_subgroup_classification Γ hΓ,
    fun Γ hΓ => ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.quotient_homeo_plane Γ hΓ,
    fun Γ w hw hΓ => ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.quotient_homeo_cylinder Γ w hw hΓ,
    fun Γ w1 w2 hw hΓ => ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.quotient_compact_of_lattice Γ w1 w2 hw hΓ⟩
