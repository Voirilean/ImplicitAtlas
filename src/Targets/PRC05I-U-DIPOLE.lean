import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Impl.Full.DM.RiemannDipole.Basic

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full

theorem verify_PRC05I_U_DIPOLE (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (p : M) (c : ℂ) :
    ∃ u : M → ℝ,
      (∀ x, x ≠ p → ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ p ∉ V ∧
        ∃ F : M → ℂ, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F V ∧ ∀ y ∈ V, u y = (F y).re) ∧
      ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt ℂ p).source ∧
        ∃ H : M → ℂ, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H V ∧ ∀ y ∈ V, y ≠ p →
          u y = (c / (chartAt ℂ p y - chartAt ℂ p p)).re + (H y).re :=
  ImplicitAtlas.Full.DM.Impl.RiemannDipole.dipoleExistence M p c
