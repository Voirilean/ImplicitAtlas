import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.FixedFinite.Basic

open scoped Manifold ContDiff Topology QuotientAddGroup

theorem verify_PRC05E_ORBIT_FIX (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K]
    (Φ : ℂ → K → K) (hc : Continuous (fun p : ℂ × K => Φ p.1 p.2))
    (hx : ∀ t, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Φ t))
    (ht : ∀ x, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun t => Φ t x))
    (h0 : ∀ x, Φ 0 x = x) (hadd : ∀ a b x, Φ (a + b) x = Φ a (Φ b x))
    (hne : ∃ t x, Φ t x ≠ x) : {x : K | ∀ t, Φ t x = x}.Finite :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.fixedSet_finite K Φ hc hx ht h0 hadd hne
