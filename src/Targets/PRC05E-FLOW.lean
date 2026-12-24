import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Basic

open scoped Manifold ContDiff Topology

theorem verify_PRC05E_FLOW (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K] (S : Finset K)
    (hS : 3 ≤ S.card ∨ Module.finrank ℚ (VFC.HQ 1 K) ≠ 0)
    (hinf : Set.Infinite {e : K ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ K | ∀ s ∈ S, e s = s}) :
    ∃ Φ : ℂ → K → K,
      Continuous (fun p : ℂ × K => Φ p.1 p.2) ∧
      (∀ t, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Φ t)) ∧
      (∀ x, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun t => Φ t x)) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ a b x, Φ (a + b) x = Φ a (Φ b x)) ∧
      (∀ t, ∀ s ∈ S, Φ t s = s) ∧ ∃ t x, Φ t x ≠ x :=
  ImplicitAtlas.Full.DM.Impl.AutomorphismFlow.automorphismFlow K S hS hinf
