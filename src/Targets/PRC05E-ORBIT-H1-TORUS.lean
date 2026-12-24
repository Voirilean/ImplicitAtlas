import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.H1Torus.Basic

open scoped Manifold ContDiff Topology QuotientAddGroup

theorem verify_PRC05E_ORBIT_H1_TORUS (Γ : AddSubgroup ℂ) (w1 w2 : ℂ)
    (hω : w1.re * w2.im - w1.im * w2.re ≠ 0)
    (hΓ : ∀ γ : ℂ, γ ∈ Γ ↔ ∃ a b : ℤ, γ = (a : ℂ) * w1 + (b : ℂ) * w2)
    (X : Type) [TopologicalSpace X] (e : X ≃ₜ (ℂ ⧸ Γ)) :
    Module.finrank ℚ (VFC.HQ 1 X) ≤ 3 :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.finrank_H1_torus Γ w1 w2 hω hΓ X e
