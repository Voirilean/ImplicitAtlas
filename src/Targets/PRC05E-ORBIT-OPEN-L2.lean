import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.OrbitOpen.Chart

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Chart

theorem verify_PRC05E_ORBIT_OPEN_L2 {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K] :
    (∀ {α : ℂ → K}, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α → ∀ y : K,
        IsOpen (α ⁻¹' (chartAt ℂ y).source)) ∧
    (∀ {α : ℂ → K}, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α → ∀ y : K,
        DifferentiableOn ℂ (chartCoord α y) (α ⁻¹' (chartAt ℂ y).source)) ∧
    (∀ {α : ℂ → K}, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α → ∀ y : K, ∀ {t : ℂ},
        α t ∈ (chartAt ℂ y).source → DifferentiableAt ℂ (chartCoord α y) t) ∧
    (∀ {α : ℂ → K}, ∀ (y : K) {s : Set ℂ}, s ⊆ α ⁻¹' (chartAt ℂ y).source →
        (chartAt ℂ y).symm '' (chartCoord α y '' s) = α '' s) ∧
    (∀ {α : ℂ → K}, ∀ (y : K) {s : Set ℂ}, s ⊆ α ⁻¹' (chartAt ℂ y).source →
        Set.MapsTo (chartCoord α y) s (chartAt ℂ y).target) ∧
    (∀ {α : ℂ → K}, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α → ∀ {h : K → K},
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h → ∀ (y : K) {t : ℂ}, α t ∈ (chartAt ℂ y).source →
        h (α t) ∈ (chartAt ℂ (h y)).source →
        DifferentiableAt ℂ (fun z => chartAt ℂ (h y) (h ((chartAt ℂ y).symm z))) (chartCoord α y t)) ∧
    (∀ {α : ℂ → K}, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α → ∀ {h : K → K},
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h → ∀ (y : K) {t : ℂ}, α t ∈ (chartAt ℂ y).source →
        h (α t) ∈ (chartAt ℂ (h y)).source →
        deriv (chartCoord (h ∘ α) (h y)) t =
          deriv (fun z => chartAt ℂ (h y) (h ((chartAt ℂ y).symm z))) (chartCoord α y t) *
            deriv (chartCoord α y) t) ∧
    (∀ {α : ℂ → K}, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α → ∀ (y y' : K) {t : ℂ},
        α t ∈ (chartAt ℂ y).source → α t ∈ (chartAt ℂ y').source →
        deriv (chartCoord α y) t =
          deriv (fun z => chartAt ℂ y ((chartAt ℂ y').symm z)) (chartCoord α y' t) *
            deriv (chartCoord α y') t) :=
  ⟨isOpen_preimage_source, differentiableOn_chartCoord, differentiableAt_chartCoord,
    image_eq_symm_image, mapsTo_target, differentiableAt_chart_comp, deriv_chart_comp,
    deriv_coordChange⟩