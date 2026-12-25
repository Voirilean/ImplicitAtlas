import ImplicitAtlas.Specs.Full.XP.Completion.PurityParts
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf.Manifold

/-!
# Pardon, Lemma 4.3.1 · high-degree vanishing on half-space product manifolds

The chain-level vanishing theorem for closed sets (established for the relief `K`-sheaf)
applies to any Hausdorff space charted in convex subsets of `ℝⁿ`; the orthant charts of
the statement are of this kind.
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.XP.ReliefStalks
open ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux
open scoped Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCPurityHigh

theorem van_le (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y] {d d' : ℕ}
    (h : d ≤ d') {Z : Set Y} (hZ : Van R d Z) : Van R d' Z :=
  fun k hk => hZ k (h.trans hk)

/-- The model vanishing, including the zero-dimensional case. -/
theorem van_model (R : Type) [CommRing R] (n : ℕ) (P : Set (Eu n)) (hP : Convex ℝ P)
    (K : Set ↥P) (hK : IsCompact K) : Van R (2*n+1) K := by
  by_cases hn : n = 0
  · subst hn
    rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]
      exact van_empty R _
    · have hKu : K = Set.univ := by
        refine Set.eq_univ_of_forall fun y => ?_
        have h1 : y = x := Subtype.ext (Subsingleton.elim _ _)
        rw [h1]
        exact hx
      intro k _ c hc
      have h0 : bd R k c = 0 := by
        rw [hKu, Set.compl_univ] at hc
        have hpt : Nonempty (Pt k) := by
          change Nonempty {f : Fin (k+1) → NNReal | ∑ i, f i = 1}
          exact ⟨⟨Pi.single 0 1, by simp [Finset.sum_pi_single']⟩⟩
        have h2 : (show C(Pt k, ↥P) →₀ R from bd R k c) = 0 := by
          refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_not_mem fun σ hσ => ?_)
          have h3 := (mem_supp_iff R _ _ _).1 hc σ hσ
          obtain ⟨u⟩ := hpt
          exact (h3 ⟨u, rfl⟩ : False)
        exact h2
      have huniv : Acyc R 0 (Set.univ : Set ↥P) :=
        acyc_convex R P Set.univ (by rwa [Set.image_univ, Subtype.range_coe])
      obtain ⟨t, _, ht⟩ := huniv k (Nat.zero_le _) c (supp_top R _) h0
      exact ⟨t, 0, zero_mem _, by rw [ht, add_zero]⟩
  · haveI : NeZero n := ⟨hn⟩
    exact van_le R (Nat.le_succ _) (van_model_compact R P hP K hK)

theorem van_charted (R : Type) [CommRing R] {n : ℕ} {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [LocallyCompactSpace Y] (h : Charted n Y) (Z : Set Y) (hZ : IsClosed Z) :
    Van R (2*n+1) Z := by
  refine van_closed_of_compact R (van_compact_of_local R fun y => ?_) Z hZ
  obtain ⟨W, hW, hyW, P, hP, O, hO, ⟨φ⟩⟩ := h y
  obtain ⟨L, hL, hyL, hLW⟩ := exists_compact_subset hW hyW
  refine ⟨L, hL, mem_interior_iff_mem_nhds.1 hyL, fun K hKL hK => ?_⟩
  have hKW : K ⊆ W := hKL.trans hLW
  refine van_of_open R hW hK.isClosed hKW ?_
  have hK1 : IsCompact (Subtype.val ⁻¹' K : Set ↥W) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, Set.inter_eq_right.2 hKW]
    exact hK
  have hK2 : IsCompact (φ '' (Subtype.val ⁻¹' K)) := hK1.image φ.continuous
  have hK3 : IsCompact (Subtype.val '' (φ '' (Subtype.val ⁻¹' K)) : Set ↥P) :=
    hK2.image continuous_subtype_val
  have h4 := van_restrict R hO hK3.isClosed (Subtype.coe_image_subset _ _)
    (van_model R n P hP _ hK3)
  rw [Set.preimage_image_eq _ Subtype.val_injective] at h4
  have h5 := van_preimage R φ _ h4
  rwa [φ.injective.preimage_image] at h5

theorem proved : ImplicitAtlas.Full.XP.PurityParts.HighDegreeVanishingStatement := by
  intro n M _ _ hloc Z hZ q hq
  -- charts in convex subsets of Euclidean space
  have hch : ∀ y : M, ∃ W : Set M, IsOpen W ∧ y ∈ W ∧ ∃ P : Set (Eu n), Convex ℝ P ∧
      IsClosed P ∧ ∃ O : Set ↥P, IsOpen O ∧ Nonempty (↥W ≃ₜ ↥O) := by
    intro y
    obtain ⟨W, O, β, hW, hyW, hO, ⟨φ⟩⟩ := hloc y
    let e := EuclideanSpace.equiv (Fin n) ℝ
    set Q : Set (Fin n → ℝ) := {v | ∀ i ∈ β, 0 ≤ v i} with hQ
    have hQ' : Q = ⋂ i ∈ β, {v : Fin n → ℝ | 0 ≤ v i} := by
      ext v
      simp [hQ]
    have hQc : Convex ℝ Q := by
      rw [hQ']
      exact convex_iInter₂ fun i _ =>
        (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    have hQcl : IsClosed Q := by
      rw [hQ']
      exact isClosed_biInter fun i _ => isClosed_le continuous_const (continuous_apply i)
    refine ⟨W, hW, hyW, e ⁻¹' Q, hQc.linear_preimage e.toLinearEquiv.toLinearMap,
      hQcl.preimage e.continuous, {p | e p.1 ∈ O}, hO.preimage (e.continuous.comp
        continuous_subtype_val), ⟨φ.trans ?_⟩⟩
    have hmem : ∀ x : ↥(O ∩ Q), e (e.symm x.1) = x.1 := fun x => e.apply_symm_apply x.1
    refine
      { toFun := fun x => ⟨⟨e.symm x.1, ?_⟩, ?_⟩
        invFun := fun p => ⟨e p.1.1, p.2, p.1.2⟩
        left_inv := fun x => Subtype.ext (hmem x)
        right_inv := fun p => Subtype.ext (Subtype.ext (e.symm_apply_apply p.1.1))
        continuous_toFun := ?_
        continuous_invFun := ?_ }
    · show e (e.symm x.1) ∈ Q
      rw [hmem x]
      exact x.2.2
    · show e (e.symm x.1) ∈ O
      rw [hmem x]
      exact x.2.1
    · exact Continuous.subtype_mk (Continuous.subtype_mk
        (e.symm.continuous.comp continuous_subtype_val) _) _
    · exact Continuous.subtype_mk (e.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)) _
  -- local compactness
  haveI : WeaklyLocallyCompactSpace M := by
    refine ⟨fun y => ?_⟩
    obtain ⟨W, hW, hyW, P, _, hPc, O, hO, ⟨φ⟩⟩ := hch y
    haveI : LocallyCompactSpace ↥P := hPc.isClosedEmbedding_subtypeVal.locallyCompactSpace
    haveI : LocallyCompactSpace ↥O := hO.locallyCompactSpace
    haveI : LocallyCompactSpace ↥W := φ.isClosedEmbedding.locallyCompactSpace
    obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (⟨y, hyW⟩ : ↥W)
    refine ⟨Subtype.val '' K, hK.image continuous_subtype_val, ?_⟩
    exact hW.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hKn
  have hC : Charted n M := by
    intro y
    obtain ⟨W, hW, hyW, P, hP, _, O, hO, hφ⟩ := hch y
    exact ⟨W, hW, hyW, P, hP, O, hO, hφ⟩
  have hV : Van ℚ (2*n+1) Z := van_charted ℚ hC Z hZ
  obtain ⟨k, rfl⟩ : ∃ k, q = k+1 := ⟨q-1, by omega⟩
  haveI := subsingleton_singularPair_homology_succ (R := ℚ) Zᶜ k (hV k (by omega))
  exact ModuleCat.isZero_of_subsingleton _

end ImplicitAtlas.Impl.Full.XP.Completion.PCPurityHigh

end
