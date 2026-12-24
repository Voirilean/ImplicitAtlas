import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree
import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full

theorem verify_PRC05I_U_SPHERE (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (p : M) (f : M → ℂ)
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f {p}ᶜ)
    (hpole : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt ℂ p).source ∧
      ∃ H : M → ℂ, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H V ∧ ∀ y ∈ V, y ≠ p →
        f y = (chartAt ℂ p y - chartAt ℂ p p)⁻¹ + H y) :
    Nonempty (M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere) :=
  ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne.sphereOfSimplePole M p f hf hpole
