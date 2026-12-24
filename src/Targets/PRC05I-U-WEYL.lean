import Mathlib
import ImplicitAtlas.Impl.Full.DM.RiemannWeyl.Basic

open scoped Manifold ContDiff Topology

theorem verify_PRC05I_U_WEYL (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ)
    (hg : MeasureTheory.LocallyIntegrableOn g U)
    (h : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ z, g z * (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I) = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ g =ᵐ[MeasureTheory.volume.restrict U] G :=
  ImplicitAtlas.Full.DM.Impl.RiemannWeyl.weylHolomorphic U hU g hg h
