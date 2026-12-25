import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic
import ImplicitAtlas.Impl.Homology.SurfaceTop.Basic
import ImplicitAtlas.Impl.Full.DM.RiemannPeriods.Homology

/-!
# Homology of a compact Riemann surface, not necessarily connected

A compact Riemann surface is second countable, has finitely many connected components, and has
finite dimensional rational homology in degrees `0`, `1`, `2`.  In degrees `0` and `2` the
dimension is the number of connected components.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set VFC
open ImplicitAtlas.Impl.Homology.MayerVietoris

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.CFD

theorem compact_surface_ranks :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℂ, ℂ) ω M],
      SecondCountableTopology M ∧ Finite (ConnectedComponents M) ∧
        FiniteDimensional ℚ (VFC.HQ 0 M) ∧ FiniteDimensional ℚ (VFC.HQ 1 M) ∧
        FiniteDimensional ℚ (VFC.HQ 2 M) ∧
        Module.finrank ℚ (VFC.HQ 0 M) = Nat.card (ConnectedComponents M) ∧
        Module.finrank ℚ (VFC.HQ 2 M) = Nat.card (ConnectedComponents M) := by
  intro M _ _ _ _ _
  have h2c : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  have hlc : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have hlp : LocPathConnectedSpace M := ChartedSpace.locPathConnectedSpace ℂ M
  have hfib : ∀ c : ConnectedComponents M, ∃ x : M,
      ((↑) : M → ConnectedComponents M) ⁻¹' {c} = connectedComponent x := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨x, connectedComponents_preimage_singleton⟩
  have hopen : ∀ c : ConnectedComponents M,
      IsOpen (((↑) : M → ConnectedComponents M) ⁻¹' {c}) := by
    intro c
    obtain ⟨x, hx⟩ := hfib c
    rw [hx]
    exact isOpen_connectedComponent
  have hdisc : DiscreteTopology (ConnectedComponents M) := by
    refine singletons_open_iff_discrete.1 fun c => ?_
    exact (ConnectedComponents.isQuotientMap_coe.isOpen_preimage).1 (hopen c)
  have hcpt : CompactSpace (ConnectedComponents M) := Quotient.compactSpace
  have hfin : Finite (ConnectedComponents M) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents M)
  set V : ConnectedComponents M → Set M := fun c => (↑) ⁻¹' {c} with hV
  have hVo : ∀ c, IsOpen (V c) := hopen
  have hd : Pairwise (fun i j => Disjoint (V i) (V j)) := fun i j hij =>
    (Set.disjoint_singleton.2 hij).preimage _
  have hcov : (⋃ i, V i) = Set.univ := by
    ext x
    simp [hV]
  have hpc : ∀ c, PathConnectedSpace (V c) := by
    intro c
    obtain ⟨x, hx⟩ := hfib c
    have h1 : IsConnected (V c) := by
      have e : V c = connectedComponent x := hx
      rw [e]
      exact isConnected_connectedComponent
    exact isPathConnected_iff_pathConnectedSpace.1 ((hVo c).isConnected_iff_isPathConnected.1 h1)
  have hH0 : ∀ c, FiniteDimensional ℚ (HQ 0 (V c)) ∧ Module.finrank ℚ (HQ 0 (V c)) = 1 :=
    fun c => by
      have := hpc c
      exact pathConnected_H0
  have : ∀ c, FiniteDimensional ℚ (HQ 0 (V c)) := fun c => (hH0 c).1
  let L : (∀ c, HQ 0 (V c)) →ₗ[ℚ] HQ 0 M :=
    ∑ c, (((rationalH 0).map (X := TopCat.of (V c)) (Y := TopCat.of M) (incl (V c))).hom).comp
      (LinearMap.proj c)
  have hL : ⇑L = fun a => ∑ c, push 0 (incl (V c)) (a c) := by
    funext a
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  have hb : Function.Bijective L := by
    rw [hL]
    exact disjoint_bijective V hVo hd hcov 0
  let E := LinearEquiv.ofBijective L hb
  have h0fd : FiniteDimensional ℚ (HQ 0 M) := Module.Finite.equiv E
  have h0 : Module.finrank ℚ (HQ 0 M) = Nat.card (ConnectedComponents M) := by
    rw [← E.finrank_eq, Module.finrank_pi_fintype]
    simp only [(hH0 _).2, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Nat.card_eq_fintype_card]
  have h1fd : FiniteDimensional ℚ (VFC.HQ 1 M) :=
    ImplicitAtlas.Full.DM.Impl.RiemannPeriods.finite_H1
  obtain ⟨h2fd, h2⟩ := ImplicitAtlas.Impl.Homology.SurfaceTop.surface_H2 M
  refine ⟨h2c, hfin, h0fd, h1fd, h2fd, h0, ?_⟩
  rw [h2]
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun c => ?_)
  obtain ⟨x, hx⟩ := hfib c
  rw [hx]
  exact isClosed_connectedComponent.isCompact

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.CFD
end
