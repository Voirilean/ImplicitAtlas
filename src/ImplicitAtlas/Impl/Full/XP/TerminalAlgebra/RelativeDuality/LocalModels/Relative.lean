import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Covering
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-!
# Chain-level relative vanishing and passing to point local homology

If `H ⊆ E` is star-shaped and `Y ⊆ H` is nonempty with vanishing reduced homology
(`H_0` reduced and all positive reduced groups), then every relative chain of
`(H, Y)` is a boundary modulo chains in `Y`.  Combined with the description of
`singularPair` through representatives, this yields vanishing of point local
homology `H_k(E, E ∖ {x})`.
-/

open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open scoped NNReal
noncomputable section

namespace ImplicitAtlas.Full.XP.LocalModels

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable (R : Type) [CommRing R]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chain-level relative vanishing in a star-shaped set `H` for a subset `Y ⊆ H`
whose reduced homology vanishes. -/
theorem rel_boundary_of_acyclic (H Y : Set E) (p : E)
    (hH : StarConvex ℝ p H)
    (hYne : Y.Nonempty)
    (hYH : Y ⊆ H)
    (hY0 : ∀ u ∈ InSet R Y 0, aug R u = 0 → ∃ t ∈ InSet R Y 1, bd R 0 t = u)
    (hYpos : ∀ m, 1 ≤ m → ∀ u ∈ InSet R Y m, IsRed R m u →
      ∃ t ∈ InSet R Y (m+1), bd R m t = u) :
    (∀ c ∈ InSet R H 0, ∃ t ∈ InSet R H 1, ∃ a ∈ InSet R Y 0, c = bd R 0 t + a) ∧
    (∀ k' : ℕ, ∀ c : singularChain R E (k'+1), c ∈ InSet R H (k'+1) →
      bd R k' c ∈ InSet R Y k' →
      ∃ t ∈ InSet R H (k'+2), ∃ a ∈ InSet R Y (k'+1), c = bd R (k'+1) t + a) := by
  constructor
  · intro c hc
    obtain ⟨y, hy⟩ := hYne
    let zc : singularChain R E 0 := single R (ContinuousMap.const (Pt 0) y) 1
    have hzc : zc ∈ InSet R Y 0 :=
      single_mem R _ (by rintro x ⟨u, rfl⟩; exact hy) 1
    have hzcH : zc ∈ InSet R H 0 := InSet_mono R hYH hzc
    have hzc_aug : aug R zc = 1 := aug_single R _ _
    have hcH : c - aug R c • zc ∈ InSet R H 0 :=
      sub_mem hc (Submodule.smul_mem _ _ hzcH)
    have hcaug : aug R (c - aug R c • zc) = 0 := by
      rw [map_sub, map_smul, hzc_aug, smul_eq_mul, mul_one, sub_self]
    obtain ⟨t, ht, htbd⟩ := acyclic_zero R hH hcH hcaug
    exact ⟨t, ht, aug R c • zc, Submodule.smul_mem _ _ hzc, by rw [htbd]; abel⟩
  · intro k' c hc hbd
    have hget : ∃ t1 ∈ InSet R Y (k'+1), bd R k' t1 = bd R k' c := by
      cases k' with
      | zero => exact hY0 (bd R 0 c) hbd (aug_bd R c)
      | succ k'' =>
        have hred : IsRed R (k''+1) (bd R (k''+1) c) := by
          change bd R k'' (bd R (k''+1) c) = 0
          rw [bd_bd]
        exact hYpos (k''+1) (by omega) _ hbd hred
    obtain ⟨t1, ht1, ht1bd⟩ := hget
    have hsub : c - t1 ∈ InSet R H (k'+1) :=
      sub_mem hc (InSet_mono R hYH ht1)
    have hsubbd : bd R k' (c - t1) = 0 := by rw [map_sub, ht1bd, sub_self]
    obtain ⟨t, ht, htbd⟩ := acyclic_succ R hH hsub hsubbd
    exact ⟨t, ht, t1, ht1, by rw [htbd]; abel⟩


/-- The degree-zero part alone of `rel_boundary_of_acyclic`: no hypothesis on the
reduced homology of `Y` is needed, only `Y ≠ ∅`. -/
theorem rel_boundary_zero (H Y : Set E) (p : E)
    (hH : StarConvex ℝ p H) (hYne : Y.Nonempty) (hYH : Y ⊆ H) :
    ∀ c ∈ InSet R H 0, ∃ t ∈ InSet R H 1, ∃ a ∈ InSet R Y 0, c = bd R 0 t + a := by
  intro c hc
  obtain ⟨y, hy⟩ := hYne
  let zc : singularChain R E 0 := single R (ContinuousMap.const (Pt 0) y) 1
  have hzc : zc ∈ InSet R Y 0 :=
    single_mem R _ (by rintro x ⟨u, rfl⟩; exact hy) 1
  have hzcH : zc ∈ InSet R H 0 := InSet_mono R hYH hzc
  have hzc_aug : aug R zc = 1 := aug_single R _ _
  have hcH : c - aug R c • zc ∈ InSet R H 0 :=
    sub_mem hc (Submodule.smul_mem _ _ hzcH)
  have hcaug : aug R (c - aug R c • zc) = 0 := by
    rw [map_sub, map_smul, hzc_aug, smul_eq_mul, mul_one, sub_self]
  obtain ⟨t, ht, htbd⟩ := acyclic_zero R hH hcH hcaug
  exact ⟨t, ht, aug R c • zc, Submodule.smul_mem _ _ hzc, by rw [htbd]; abel⟩

/-- Degree one relative vanishing from vanishing of reduced `H_0` of `Y`. -/
theorem rel_boundary_one (H Y : Set E) (p : E)
    (hH : StarConvex ℝ p H) (hYH : Y ⊆ H)
    (hY0 : ∀ u ∈ InSet R Y 0, aug R u = 0 → ∃ t ∈ InSet R Y 1, bd R 0 t = u) :
    ∀ c ∈ InSet R H 1, bd R 0 c ∈ InSet R Y 0 →
      ∃ t ∈ InSet R H 2, ∃ a ∈ InSet R Y 1, c = bd R 1 t + a := by
  intro c hc hbd
  obtain ⟨t1, ht1, ht1bd⟩ := hY0 (bd R 0 c) hbd (aug_bd R c)
  have hsub : c - t1 ∈ InSet R H 1 := sub_mem hc (InSet_mono R hYH ht1)
  have hsubbd : bd R 0 (c - t1) = 0 := by rw [map_sub, ht1bd, sub_self]
  obtain ⟨t, ht, htbd⟩ := acyclic_succ R hH hsub hsubbd
  exact ⟨t, ht, t1, ht1, by rw [htbd]; abel⟩

/-- Positive-degree relative vanishing in a single degree `k' ≥ 1` from vanishing
of reduced `H_{k'}` of `Y`. -/
theorem rel_boundary_succ_pos (H Y : Set E) (p : E)
    (hH : StarConvex ℝ p H) (hYH : Y ⊆ H)
    (k' : ℕ) (hk' : 1 ≤ k')
    (hYk : ∀ u ∈ InSet R Y k', IsRed R k' u →
      ∃ t ∈ InSet R Y (k'+1), bd R k' t = u) :
    ∀ c ∈ InSet R H (k'+1), bd R k' c ∈ InSet R Y k' →
      ∃ t ∈ InSet R H (k'+2), ∃ a ∈ InSet R Y (k'+1), c = bd R (k'+1) t + a := by
  intro c hc hbd
  obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
  obtain ⟨t1, ht1, ht1bd⟩ := hYk (bd R (k''+1) c) hbd (by
    change bd R k'' (bd R (k''+1) c) = 0
    rw [bd_bd])
  have hsub : c - t1 ∈ InSet R H (k''+2) := sub_mem hc (InSet_mono R hYH ht1)
  have hsubbd : bd R (k''+1) (c - t1) = 0 := by rw [map_sub, ht1bd, sub_self]
  obtain ⟨t, ht, htbd⟩ := acyclic_succ R hH hsub hsubbd
  exact ⟨t, ht, t1, ht1, by rw [htbd]; abel⟩

/-- Degree-zero subsingleton of `H_0(X, Y)` from chain-level surjectivity onto
boundaries modulo `Y`. -/
theorem subsingleton_homology_zero (Y : Set E)
    (h : ∀ c : singularChain R E 0,
      ∃ t : singularChain R E 1, ∃ a ∈ InSet R Y 0, c = bd R 0 t + a) :
    Subsingleton ↥((singularPair R Y).homology 0) := by
  have hzero : ∀ x : ↥((singularPair R Y).homology 0), x = 0 := by
    intro x
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((singularPair R Y).homologyπ 0)).mp
      (inferInstance : Epi ((singularPair R Y).homologyπ 0)) x
    rw [← hz]
    obtain ⟨c, hc⟩ := proj_surjective R Y 0 ((singularPair R Y).iCycles 0 z)
    obtain ⟨t, a, ha, hca⟩ := h c
    have h1 : ((singularPairProj R Y).f 0).hom' (bd R 0 t) =
        ((singularPairProj R Y).f 0).hom' c := by
      have h2 : ((singularPairProj R Y).f 0).hom' a = 0 :=
        (proj_eq_zero_iff R Y 0 a).mpr ha
      rw [hca, map_add, h2, add_zero]
    have hx' : (singularPair R Y).d 1 0 ((singularPairProj R Y).f 1 t) =
        (singularPair R Y).iCycles 0 z := by
      have hpd : (singularPair R Y).d 1 0 ((singularPairProj R Y).f 1 t) =
          ((singularPairProj R Y).f 0).hom' (bd R 0 t) := proj_d R Y 0 t
      rw [hpd]
      exact h1.trans hc
    have hz0 : (singularPair R Y).homologyπ 0 z = 0 :=
      (homologyπ_eq_zero (singularPair R Y) 0 z).mpr
        ⟨(singularPairProj R Y).f 1 t, hx'⟩
    exact hz0
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

/-- Positive-degree subsingleton of `H_k(X, Y)` from chain-level surjectivity
onto boundaries modulo `Y`. -/
theorem subsingleton_homology_succ (Y : Set E) (k' : ℕ)
    (h : ∀ c : singularChain R E (k'+1), bd R k' c ∈ InSet R Y k' →
      ∃ t : singularChain R E (k'+2), ∃ a ∈ InSet R Y (k'+1),
        c = bd R (k'+1) t + a) :
    Subsingleton ↥((singularPair R Y).homology (k'+1)) := by
  have hzero : ∀ x : ↥((singularPair R Y).homology (k'+1)), x = 0 := by
    intro x
    obtain ⟨z, hz⟩ :=
      (ModuleCat.epi_iff_surjective ((singularPair R Y).homologyπ (k'+1))).mp
        (inferInstance : Epi ((singularPair R Y).homologyπ (k'+1))) x
    rw [← hz]
    obtain ⟨c, hc⟩ := proj_surjective R Y (k'+1) ((singularPair R Y).iCycles (k'+1) z)
    have hdx : (singularPair R Y).d (k'+1) k' ((singularPair R Y).iCycles (k'+1) z) = 0 :=
      congrArg (fun g : (singularPair R Y).cycles (k'+1) ⟶ (singularPair R Y).X k' => g z)
        ((singularPair R Y).iCycles_d (k'+1) k')
    have hbd : bd R k' c ∈ InSet R Y k' := by
      refine (proj_eq_zero_iff R Y k' (bd R k' c)).mp ?_
      rw [show ((singularPairProj R Y).f k').hom' (bd R k' c) =
          (singularPair R Y).d (k'+1) k' ((singularPairProj R Y).f (k'+1) c) from
        (proj_d R Y k' c).symm]
      rw [hc]
      exact hdx
    obtain ⟨t, a, ha, hca⟩ := h c hbd
    have h1 : ((singularPairProj R Y).f (k'+1)).hom' (bd R (k'+1) t) =
        ((singularPairProj R Y).f (k'+1)).hom' c := by
      have h2 : ((singularPairProj R Y).f (k'+1)).hom' a = 0 :=
        (proj_eq_zero_iff R Y (k'+1) a).mpr ha
      rw [hca, map_add, h2, add_zero]
    have hx' : (singularPair R Y).d (k'+2) (k'+1) ((singularPairProj R Y).f (k'+2) t) =
        (singularPair R Y).iCycles (k'+1) z := by
      have hpd : (singularPair R Y).d (k'+2) (k'+1) ((singularPairProj R Y).f (k'+2) t) =
          ((singularPairProj R Y).f (k'+1)).hom' (bd R (k'+1) t) :=
        proj_d R Y (k'+1) t
      rw [hpd]
      exact h1.trans hc
    have hz0 : (singularPair R Y).homologyπ (k'+1) z = 0 :=
      (homologyπ_eq_zero (singularPair R Y) (k'+1) z).mpr
        ⟨(singularPairProj R Y).f (k'+2) t, hx'⟩
    exact hz0
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

/-- From a bijective multiple map `R → M` one gets an isomorphism `M ≅ R` of
`R`-modules. -/
theorem iso_of_bijective_smul {M : ModuleCat.{0} R} (v : ↥M)
    (hb : Function.Bijective (fun r : R => r • v)) :
    Nonempty (M ≅ ModuleCat.of R R) := by
  let f : R →ₗ[R] ↥M := LinearMap.toSpanSingleton R ↥M v
  have hfb : Function.Bijective f := hb
  let e : R ≃ₗ[R] ↥M := LinearEquiv.ofBijective f hfb
  exact ⟨(e.toModuleIso).symm⟩

end ImplicitAtlas.Full.XP.LocalModels
end
