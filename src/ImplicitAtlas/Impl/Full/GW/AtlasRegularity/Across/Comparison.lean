import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing.Comparison
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior

/-!
# Degree-generalized comparison between `AN.SingHom.relHomology` and `HA.singularPair`

Generalizes the degree-2 chain isomorphism from `ClassCollapseGluing.Comparison` to any positive
degree `k + 1`, upgrading it to a `ℤ`-linear equivalence compatible with inclusion maps `rs` and
the orientation sheaf `orientationOpen ℤ (k + 1) Y`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.HA.Impl.ReliefConvention ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across

variable {Y : Type} [TopologicalSpace Y]

theorem relCycles_mono {A B : Set Y} (hAB : A ⊆ B) (m : ℕ) {c : AN.SingHom.Chain m Y}
    (hc : c ∈ AN.SingHom.relCycles A m) : c ∈ AN.SingHom.relCycles B m := by
  have hsub : AN.SingHom.relChains A (m - 1) ≤ AN.SingHom.relChains B (m - 1) := by
    unfold AN.SingHom.relChains
    exact Finsupp.supported_mono fun σ hσ => hσ.trans hAB
  exact hsub hc

theorem anCycle_to_haRel (k : ℕ) (A : Set Y) {c : AN.SingHom.Chain (k + 1) Y}
    (hc : c ∈ AN.SingHom.relCycles A (k + 1)) :
    GA.Impl.ReliefStalk.Rel ℤ A (k + 1) (anToHaChain (k + 1) c) := by
  unfold GA.Impl.ReliefStalk.Rel pr
  rw [ChainComplex.next_nat_succ k]
  change (singularPair ℤ A).d (k + 1) k ((singularPairProj ℤ A).f (k + 1) (anToHaChain (k + 1) c)) = 0
  rw [proj_d, anToHaChain_boundaryPos, proj_eq_zero]
  exact anToHaChain_mem_supp A k hc

private def anCycleToHa (k : ℕ) (A : Set Y) :
    ↥(AN.SingHom.relCycles A (k + 1)) →ₗ[ℤ] (singularPair ℤ A).homology (k + 1) :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun c => cl ℤ A (k + 1) (anToHaChain (k + 1) c.1)
      map_zero' := by
        have h0 := anCycle_to_haRel k A (Submodule.zero_mem _)
        change cl ℤ A (k + 1) (anToHaChain (k + 1) 0) = 0
        rw [cl_of h0, chainClass_eq_zero_iff]
        exact ⟨0, by simp⟩
      map_add' := fun c₁ c₂ => by
        dsimp only
        have h₁ := anCycle_to_haRel k A c₁.2
        have h₂ := anCycle_to_haRel k A c₂.2
        have h₁₂ := anCycle_to_haRel k A (Submodule.add_mem _ c₁.2 c₂.2)
        change cl ℤ A (k + 1) (anToHaChain (k + 1) (c₁.1 + c₂.1)) =
          cl ℤ A (k + 1) (anToHaChain (k + 1) c₁.1) + cl ℤ A (k + 1) (anToHaChain (k + 1) c₂.1)
        rw [cl_of h₁, cl_of h₂, cl_of h₁₂]
        have heq : pr ℤ A (k + 1) (anToHaChain (k + 1) (c₁.1 + c₂.1)) =
            pr ℤ A (k + 1) (anToHaChain (k + 1) c₁.1) +
            pr ℤ A (k + 1) (anToHaChain (k + 1) c₂.1) := by
          rw [map_add, map_add]
        have hsum := chainClass_add (singularPair ℤ A) (k + 1)
          (pr ℤ A (k + 1) (anToHaChain (k + 1) c₁.1))
          (pr ℤ A (k + 1) (anToHaChain (k + 1) c₂.1)) h₁ h₂ (by rw [← heq]; exact h₁₂)
        rw [← hsum]
        congr 1 }

private theorem anCycleToHa_ker (k : ℕ) (A : Set Y) :
    (AN.SingHom.relBoundaries A (k + 1)).comap (AN.SingHom.relCycles A (k + 1)).subtype ≤
      LinearMap.ker (anCycleToHa k A) := by
  intro c hc
  rw [LinearMap.mem_ker]
  change cl ℤ A (k + 1) (anToHaChain (k + 1) c.1) = 0
  have hrel := anCycle_to_haRel k A c.2
  rw [cl_of hrel, chainClass_eq_zero_iff]
  obtain ⟨b, ⟨d, rfl⟩, a, ha, heq⟩ := Submodule.mem_sup.1 hc
  change AN.SingHom.boundaryPos (k + 1) d + a = c.1 at heq
  refine ⟨pr ℤ A (k + 2) (anToHaChain (k + 2) d), ?_⟩
  change (singularPair ℤ A).d (k + 2) (k + 1)
    ((singularPairProj ℤ A).f (k + 2) (anToHaChain (k + 2) d)) =
    (singularPairProj ℤ A).f (k + 1) (anToHaChain (k + 1) c.1)
  rw [proj_d, anToHaChain_boundaryPos, ← heq, map_add, map_add,
    (proj_eq_zero ℤ A (k + 1) _).2 (anToHaChain_mem_supp A (k + 1) ha), add_zero]

/-- `ℤ`-linear map from `AN.SingHom.relHomology (k + 1) Y A` to `(HA.singularPair ℤ A).homology (k + 1)`. -/
def anRelToHa (k : ℕ) (A : Set Y) :
    AN.SingHom.relHomology (k + 1) Y A →ₗ[ℤ] (singularPair ℤ A).homology (k + 1) :=
  Submodule.liftQ _ (anCycleToHa k A) (anCycleToHa_ker k A)

theorem anRelToHa_relClass (k : ℕ) (A : Set Y) {c : AN.SingHom.Chain (k + 1) Y}
    (hc : c ∈ AN.SingHom.relCycles A (k + 1)) :
    anRelToHa k A (AN.SingHom.relClass c hc) = cl ℤ A (k + 1) (anToHaChain (k + 1) c) :=
  rfl

theorem anRelToHa_bijective (k : ℕ) (A : Set Y) :
    Function.Bijective (anRelToHa (Y := Y) k A) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change anRelToHa k A (AN.SingHom.relClass c hc) = 0 at hx
    rw [anRelToHa_relClass, cl_of (anCycle_to_haRel k A hc), chainClass_eq_zero_iff] at hx
    obtain ⟨w, hw⟩ := hx
    obtain ⟨b, rfl⟩ := proj_surjective ℤ A (k + 2) w
    change (singularPair ℤ A).d (k + 2) (k + 1) ((singularPairProj ℤ A).f (k + 2) b) =
      (singularPairProj ℤ A).f (k + 1) (anToHaChain (k + 1) c) at hw
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    have hmem : haToAnChain (k + 1) (bd ℤ (k + 1) b - anToHaChain (k + 1) c) ∈
        AN.SingHom.relChains A (k + 1) :=
      haToAnChain_mem_relChains A (k + 1) hw
    rw [map_sub, haToAn_anToHa, ← haToAnChain_bd] at hmem
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change c ∈ AN.SingHom.relBoundaries A (k + 1)
    have heq : c = AN.SingHom.boundaryPos (k + 1) (haToAnChain (k + 2) b) +
        (-(AN.SingHom.boundaryPos (k + 1) (haToAnChain (k + 2) b) - c)) := by
      abel
    rw [heq]
    exact Submodule.add_mem_sup ⟨haToAnChain (k + 2) b, rfl⟩ (Submodule.neg_mem _ hmem)
  · intro v
    obtain ⟨b, hb, rfl⟩ := chainClass_surj (singularPair ℤ A) (k + 1) v
    obtain ⟨c_ha, rfl⟩ := proj_surjective ℤ A (k + 1) b
    have hbd : bd ℤ k c_ha ∈ supp ℤ A k := by
      rw [ChainComplex.next_nat_succ k, proj_d, proj_eq_zero] at hb
      exact hb
    have hc : haToAnChain (k + 1) c_ha ∈ AN.SingHom.relCycles A (k + 1) := by
      show AN.SingHom.boundaryPos k (haToAnChain (k + 1) c_ha) ∈ AN.SingHom.relChains A k
      rw [haToAnChain_bd]
      exact haToAnChain_mem_relChains A k hbd
    refine ⟨AN.SingHom.relClass (haToAnChain (k + 1) c_ha) hc, ?_⟩
    rw [anRelToHa_relClass, anToHa_haToAn, cl_of hb]
    rfl

/-- `ℤ`-linear equivalence between `AN.SingHom.relHomology (k + 1) Y A` and
`(HA.singularPair ℤ A).homology (k + 1)`. -/
def anRelEquivHa (k : ℕ) (A : Set Y) :
    AN.SingHom.relHomology (k + 1) Y A ≃ₗ[ℤ] (singularPair ℤ A).homology (k + 1) :=
  LinearEquiv.ofBijective (anRelToHa k A) (anRelToHa_bijective k A)

theorem anRelEquivHa_relClass (k : ℕ) (A : Set Y) {c : AN.SingHom.Chain (k + 1) Y}
    (hc : c ∈ AN.SingHom.relCycles A (k + 1)) :
    anRelEquivHa k A (AN.SingHom.relClass c hc) = cl ℤ A (k + 1) (anToHaChain (k + 1) c) :=
  rfl

theorem rs_anRelEquivHa_relClass (k : ℕ) {A B : Set Y} (hAB : A ⊆ B)
    {c : AN.SingHom.Chain (k + 1) Y} (hc : c ∈ AN.SingHom.relCycles A (k + 1)) :
    rs A B hAB (k + 1) (anRelEquivHa k A (AN.SingHom.relClass c hc)) =
      anRelEquivHa k B (AN.SingHom.relClass c (relCycles_mono hAB (k + 1) hc)) := by
  rw [anRelEquivHa_relClass, anRelEquivHa_relClass]
  exact rs_cl hAB (anCycle_to_haRel k A hc)

/-- A relative cycle on `(Y, Uᶜ)` defines a section of `orientationOpen ℤ (k + 1) Y` over `U`. -/
theorem sectionOfCycle (k : ℕ) (U : Opens Y) {c : AN.SingHom.Chain (k + 1) Y}
    (hc : c ∈ AN.SingHom.relCycles U.1ᶜ (k + 1)) :
    ∃ s : (orientationOpen ℤ (k + 1) Y).obj U,
      ∀ (z : Y) (hz : z ∈ U),
        evP ℤ (k + 1) U z hz s =
          anRelEquivHa k ({z}ᶜ)
            (AN.SingHom.relClass c
              (relCycles_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hz)) (k + 1) hc)) := by
  let G := orientationK ℤ (k + 1) Y
  let g : ∀ K : CompactInside U, G.obj K.1 := fun K =>
    anRelEquivHa k K.1.1ᶜ
      (AN.SingHom.relClass c (relCycles_mono (compl_subset_compl.mpr K.2) (k + 1) hc))
  have hg : ∀ (K L : CompactInside U) (h : L.1 ≤ K.1), (G.res K.1 L.1 h).hom (g K) = g L := by
    intro K L h
    exact rs_anRelEquivHa_relClass k (compl_subset_compl.mpr h)
      (relCycles_mono (compl_subset_compl.mpr K.2) (k + 1) hc)
  obtain ⟨s, hs⟩ := inside_mk G U g hg
  refine ⟨s, fun z hz => ?_⟩
  exact hs ⟨{z}, isCompact_singleton⟩ (singleton_subset_iff.mpr hz)

/-- Restricting a section of `orientationOpen ℤ (k + 1) Y` over `U` to a compact subset `K ⊆ U`
yields a relative cycle in `AN.SingHom.relCycles Kᶜ (k + 1)` representing all point values in `K`. -/
theorem cycleOfSection (k : ℕ) (U : Opens Y) (s : (orientationOpen ℤ (k + 1) Y).obj U)
    (K : KSet Y) (hKU : K.1 ⊆ U.1) :
    ∃ c : AN.SingHom.Chain (k + 1) Y, ∃ hc : c ∈ AN.SingHom.relCycles K.1ᶜ (k + 1),
      ∀ (z : Y) (hz : z ∈ K.1),
        anRelEquivHa k ({z}ᶜ)
          (AN.SingHom.relClass c
            (relCycles_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hz)) (k + 1) hc)) =
          evP ℤ (k + 1) U z (hKU hz) s := by
  let α : (singularPair ℤ K.1ᶜ).homology (k + 1) :=
    (insideπ (orientationK ℤ (k + 1) Y) U K hKU).hom s
  obtain ⟨⟨c, hc⟩, hcα⟩ := Submodule.Quotient.mk_surjective _ ((anRelEquivHa k K.1ᶜ).symm α)
  have hα : anRelEquivHa k K.1ᶜ (AN.SingHom.relClass c hc) = α := by
    change anRelEquivHa k K.1ᶜ (Submodule.Quotient.mk ⟨c, hc⟩) = α
    rw [hcα, LinearEquiv.apply_symm_apply]
  refine ⟨c, hc, fun z hz => ?_⟩
  have hsub : ({z} : Set Y) ⊆ K.1 := singleton_subset_iff.mpr hz
  have h1 := rs_anRelEquivHa_relClass k (compl_subset_compl.mpr hsub) hc
  rw [hα] at h1
  rw [← h1]
  exact ConcreteCategory.congr_hom
    (insideπ_res (orientationK ℤ (k + 1) Y) U K ⟨{z}, isCompact_singleton⟩ hKU hsub) s

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across
