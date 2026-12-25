import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic

/-!
# Top homology of a surface with finitely many components

Given that a connected compact Riemann surface has one dimensional `H₂` and a connected
non-compact one has vanishing `H₂`, the rank of `H₂` of a surface with finitely many connected
components is the number of its compact components.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set VFC

namespace ImplicitAtlas.Impl.Homology.SurfaceTop

theorem surface_H2_of_connected
    (hcompact : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M],
      IsCompact (Set.univ : Set M) →
        FiniteDimensional ℚ (VFC.HQ 2 M) ∧ Module.finrank ℚ (VFC.HQ 2 M) = 1)
    (hnoncompact : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M],
      ¬ IsCompact (Set.univ : Set M) → Subsingleton (VFC.HQ 2 M)) :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
      [IsManifold 𝓘(ℂ, ℂ) ω M] [Finite (ConnectedComponents M)],
      FiniteDimensional ℚ (VFC.HQ 2 M) ∧
      Module.finrank ℚ (VFC.HQ 2 M) =
        Nat.card {c : ConnectedComponents M //
          IsCompact ((fun x : M => (x : ConnectedComponents M)) ⁻¹' {c})} := by
  intro M _ _ _ _ _ _
  classical
  have : Fintype (ConnectedComponents M) := Fintype.ofFinite _
  let C : ConnectedComponents M → Set M :=
    fun c => (fun x : M => (x : ConnectedComponents M)) ⁻¹' {c}
  have hclosed : ∀ c, IsClosed (C c) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change IsClosed ((fun y : M => (y : ConnectedComponents M)) ⁻¹' {(x : ConnectedComponents M)})
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent
  have hopen : ∀ c, IsOpen (C c) := by
    intro c
    have e : (C c)ᶜ = ⋃ d ∈ ({c}ᶜ : Set (ConnectedComponents M)), C d := by
      ext x
      simp only [C, mem_compl_iff, mem_preimage, mem_singleton_iff, mem_iUnion, exists_prop]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨d, hd, hx⟩ => hx ▸ hd⟩
    rw [← isClosed_compl_iff, e]
    exact (Set.toFinite _).isClosed_biUnion fun d _ => hclosed d
  have hdisj : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    exact hij (hi.symm.trans hj)
  have hcover : (⋃ c, C c) = Set.univ :=
    Set.eq_univ_of_forall fun x => mem_iUnion.2 ⟨(x : ConnectedComponents M), rfl⟩
  have hconn : ∀ c, ConnectedSpace (C c) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    have h : IsConnected (C (x : ConnectedComponents M)) := by
      change IsConnected
        ((fun y : M => (y : ConnectedComponents M)) ⁻¹' {(x : ConnectedComponents M)})
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    exact isConnected_iff_connectedSpace.1 h
  -- the two cases for a component
  have hpiece : ∀ c, FiniteDimensional ℚ (VFC.HQ 2 (C c)) ∧
      Module.finrank ℚ (VFC.HQ 2 (C c)) = if IsCompact (C c) then 1 else 0 := by
    intro c
    let O : TopologicalSpace.Opens M := ⟨C c, hopen c⟩
    have : ConnectedSpace O := hconn c
    have hiff : IsCompact (C c) ↔ IsCompact (Set.univ : Set O) :=
      isCompact_iff_isCompact_univ
    by_cases h : IsCompact (C c)
    · rw [if_pos h]
      exact hcompact O (hiff.1 h)
    · rw [if_neg h]
      have hs : Subsingleton (VFC.HQ 2 O) := hnoncompact O (fun h' => h (hiff.2 h'))
      have hs' : Subsingleton (VFC.HQ 2 (C c)) := hs
      exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  let Φ : (∀ c, VFC.HQ 2 (C c)) →ₗ[ℚ] VFC.HQ 2 M :=
    ∑ c, (((rationalH 2).map (X := TopCat.of (C c)) (Y := TopCat.of M)
      (MayerVietoris.incl (C c))).hom).comp (LinearMap.proj c)
  have hΦ : ∀ a, Φ a = ∑ c, VFC.push 2 (MayerVietoris.incl (C c)) (a c) := by
    intro a
    simp only [Φ, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    rfl
  have hbij : Function.Bijective Φ := by
    have h : (Φ : (∀ c, VFC.HQ 2 (C c)) → VFC.HQ 2 M) =
        fun a => ∑ c, VFC.push 2 (MayerVietoris.incl (C c)) (a c) := funext hΦ
    rw [h]
    exact MayerVietoris.disjoint_bijective C hopen hdisj hcover 2
  let E := LinearEquiv.ofBijective Φ hbij
  have hfin : ∀ c, FiniteDimensional ℚ (VFC.HQ 2 (C c)) := fun c => (hpiece c).1
  refine ⟨LinearEquiv.finiteDimensional E, ?_⟩
  rw [← E.finrank_eq, Module.finrank_pi_fintype, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun c _ => (hpiece c).2

end ImplicitAtlas.Impl.Homology.SurfaceTop

end
