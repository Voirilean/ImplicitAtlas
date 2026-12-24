import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.OrbitOpen.Deriv

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Chart

theorem verify_PRC05E_ORBIT_OPEN_L3 (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K]
    (Φ : ℂ → K → K) (hc : Continuous (fun p : ℂ × K => Φ p.1 p.2))
    (hx : ∀ t, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Φ t))
    (ht : ∀ x, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun t => Φ t x))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ a b x, Φ (a + b) x = Φ a (Φ b x))
    (x : K) (hx' : ∃ t, Φ t x ≠ x) :
    ∀ t : ℂ, deriv (chartCoord (fun s => Φ s x) (Φ t x)) t ≠ 0 :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Deriv.deriv_chartCoord_ne_zero K Φ hc hx
    ht h0 hadd x hx'