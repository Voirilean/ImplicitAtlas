import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Impl.Full.DM.RiemannPeriods.Basic

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full

theorem verify_PRC05I_U_PERIOD (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hM : Module.finrank ℚ (VFC.HQ 1 M) / 2 = 0)
    (ι : Type) (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : Fin 2 → ι → ι → M → ℝ)
    (hlc : ∀ k i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, c k i j y = c k i j x)
    (hco : ∀ k i j l, ∀ x ∈ U i ∩ U j ∩ U l, c k i j x + c k j l x = c k i l x) :
    ∃ a : Fin 2 → ℝ, a ≠ 0 ∧ ∃ d : ι → M → ℝ,
      (∀ i, ∀ x ∈ U i, ∀ᶠ y in 𝓝 x, d i y = d i x) ∧
      ∀ i j, ∀ x ∈ U i ∩ U j, ∑ k, a k * c k i j x = d j x - d i x :=
  ImplicitAtlas.Full.DM.Impl.RiemannPeriods.periodDependence M hM ι U hU hcover c hlc hco
