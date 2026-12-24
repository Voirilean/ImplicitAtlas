import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.DiscreteSubgroup.NormMinimum

theorem verify_PRC05E_ORBIT_GAMMA_MINIMUM (Γ : AddSubgroup ℂ)
    (hdiscrete : ∃ r : ℝ, 0 < r ∧ ∀ γ ∈ Γ, Complex.abs γ < r → γ = 0)
    (S : Set ℂ) (hS : S ⊆ (Γ : Set ℂ)) (hne : S.Nonempty) :
    ∃ w ∈ S, ∀ z ∈ S, Complex.abs w ≤ Complex.abs z :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.orbitGammaNormMinimum Γ hdiscrete S hS hne
