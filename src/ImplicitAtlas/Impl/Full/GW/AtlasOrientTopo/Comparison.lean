import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across.Comparison

/-!
# Functoriality of `AN.SingHom.relMap` and all-degree natural comparison with `HA.singularPair`

1. Basic functoriality (`relMap_id`, `relMap_comp`, `relMap_congr`) and homeomorphism equivalences
   on `AN.SingHom.relHomology`.
2. All-degree (`k = 0` and `k = k' + 1`) `ℤ`-linear equivalence
   `anRelEquivHaAny k A : AN.SingHom.relHomology k Y A ≃ₗ[ℤ] (HA.singularPair ℤ A).homology k`
   and its naturality with respect to `HA.pairMap ℤ A B f hf`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientTopo

/-! ## Functoriality of `AN.SingHom.relMap` -/

section RelMapFunctor

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem pushChain_comp (g : C(Y, Z)) (f : C(X, Y)) (k : ℕ) (c : AN.SingHom.Chain k X) :
    AN.SingHom.pushChain (g.comp f) k c =
      AN.SingHom.pushChain g k (AN.SingHom.pushChain f k c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    rw [AN.SingHom.pushChain_single, AN.SingHom.pushChain_single, AN.SingHom.pushChain_single,
      ContinuousMap.comp_assoc]

theorem relMap_id (A : Set Y) (k : ℕ) (x : AN.SingHom.relHomology k Y A) :
    AN.SingHom.relMap (ContinuousMap.id Y) (fun _ h => h) k x = x := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change AN.SingHom.relClass (AN.SingHom.pushChain (ContinuousMap.id Y) k c) _ =
    AN.SingHom.relClass c hc
  exact congrArg (Submodule.Quotient.mk (p := (AN.SingHom.relBoundaries A k).comap
    (AN.SingHom.relCycles A k).subtype)) (Subtype.ext (AN.SingHom.pushChain_id k c))

theorem relMap_comp (g : C(Y, Z)) (f : C(X, Y)) {A : Set X} {B : Set Y} {C : Set Z}
    (hg : ∀ y ∈ B, g y ∈ C) (hf : ∀ x ∈ A, f x ∈ B) (k : ℕ)
    (x : AN.SingHom.relHomology k X A) :
    AN.SingHom.relMap (g.comp f) (fun _ ha => hg _ (hf _ ha)) k x =
      AN.SingHom.relMap g hg k (AN.SingHom.relMap f hf k x) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change AN.SingHom.relClass (AN.SingHom.pushChain (g.comp f) k c) _ =
    AN.SingHom.relClass (AN.SingHom.pushChain g k (AN.SingHom.pushChain f k c)) _
  exact congrArg (Submodule.Quotient.mk (p := (AN.SingHom.relBoundaries C k).comap
    (AN.SingHom.relCycles C k).subtype)) (Subtype.ext (pushChain_comp g f k c))

theorem relMap_congr {f₁ f₂ : C(X, Y)} (h : f₁ = f₂) {A : Set X} {B : Set Y}
    (hf₁ : ∀ x ∈ A, f₁ x ∈ B) (hf₂ : ∀ x ∈ A, f₂ x ∈ B) (k : ℕ)
    (x : AN.SingHom.relHomology k X A) :
    AN.SingHom.relMap f₁ hf₁ k x = AN.SingHom.relMap f₂ hf₂ k x := by
  subst h
  rfl

/-- Relative homology isomorphism induced by a homeomorphism of pairs. -/
def relMapHomeo (φ : X ≃ₜ Y) {A : Set X} {B : Set Y}
    (hAB : ∀ x ∈ A, φ x ∈ B) (hBA : ∀ y ∈ B, φ.symm y ∈ A) (k : ℕ) :
    AN.SingHom.relHomology k X A ≃ₗ[ℤ] AN.SingHom.relHomology k Y B :=
  LinearEquiv.ofLinear
    (AN.SingHom.relMap (φ : C(X, Y)) hAB k)
    (AN.SingHom.relMap (φ.symm : C(Y, X)) hBA k)
    (LinearMap.ext fun y => by
      change AN.SingHom.relMap (φ : C(X, Y)) hAB k
        (AN.SingHom.relMap (φ.symm : C(Y, X)) hBA k y) = y
      rw [← relMap_comp]
      have hid : (φ : C(X, Y)).comp (φ.symm : C(Y, X)) = ContinuousMap.id Y := by
        ext z; exact φ.apply_symm_apply z
      rw [relMap_congr hid _ (fun _ h => h), relMap_id])
    (LinearMap.ext fun x => by
      change AN.SingHom.relMap (φ.symm : C(Y, X)) hBA k
        (AN.SingHom.relMap (φ : C(X, Y)) hAB k x) = x
      rw [← relMap_comp]
      have hid : (φ.symm : C(Y, X)).comp (φ : C(X, Y)) = ContinuousMap.id X := by
        ext z; exact φ.symm_apply_apply z
      rw [relMap_congr hid _ (fun _ h => h), relMap_id])

end RelMapFunctor

/-! ## All-degree comparison between `AN.SingHom.relHomology` and `HA.singularPair` -/

section Comparison

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

private theorem anCycle_to_haRel_any (k : ℕ) (A : Set Y) {c : AN.SingHom.Chain k Y}
    (hc : c ∈ AN.SingHom.relCycles A k) :
    GA.Impl.ReliefStalk.Rel ℤ A k (anToHaChain k c) := by
  cases k with
  | zero => exact rel_zero A (anToHaChain 0 c)
  | succ k' => exact anCycle_to_haRel k' A hc

private def anCycleToHaZero (A : Set Y) :
    ↥(AN.SingHom.relCycles A 0) →ₗ[ℤ] (singularPair ℤ A).homology 0 :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun c => cl ℤ A 0 (anToHaChain 0 c.1)
      map_zero' := by
        have h0 := rel_zero (R := ℤ) A (anToHaChain 0 (0 : AN.SingHom.Chain 0 Y))
        change cl ℤ A 0 (anToHaChain 0 0) = 0
        rw [cl_of h0, chainClass_eq_zero_iff]
        exact ⟨0, by simp⟩
      map_add' := fun c₁ c₂ => by
        dsimp only
        have h₁ := rel_zero (R := ℤ) A (anToHaChain 0 c₁.1)
        have h₂ := rel_zero (R := ℤ) A (anToHaChain 0 c₂.1)
        change cl ℤ A 0 (anToHaChain 0 (c₁.1 + c₂.1)) =
          cl ℤ A 0 (anToHaChain 0 c₁.1) + cl ℤ A 0 (anToHaChain 0 c₂.1)
        rw [map_add, cl_add h₁ h₂] }

private theorem anCycleToHaZero_ker (A : Set Y) :
    (AN.SingHom.relBoundaries A 0).comap (AN.SingHom.relCycles A 0).subtype ≤
      LinearMap.ker (anCycleToHaZero A) := by
  intro c hc
  rw [LinearMap.mem_ker]
  change cl ℤ A 0 (anToHaChain 0 c.1) = 0
  have hrel := rel_zero (R := ℤ) A (anToHaChain 0 c.1)
  rw [cl_of hrel, chainClass_eq_zero_iff]
  obtain ⟨b, ⟨d, rfl⟩, a, ha, heq⟩ := Submodule.mem_sup.1 hc
  change AN.SingHom.boundaryPos 0 d + a = c.1 at heq
  refine ⟨pr ℤ A 1 (anToHaChain 1 d), ?_⟩
  change (singularPair ℤ A).d 1 0 ((singularPairProj ℤ A).f 1 (anToHaChain 1 d)) =
    (singularPairProj ℤ A).f 0 (anToHaChain 0 c.1)
  rw [proj_d, anToHaChain_boundaryPos, ← heq, map_add, map_add,
    (proj_eq_zero ℤ A 0 _).2 (anToHaChain_mem_supp A 0 ha), add_zero]

private def anRelToHaZero (A : Set Y) :
    AN.SingHom.relHomology 0 Y A →ₗ[ℤ] (singularPair ℤ A).homology 0 :=
  Submodule.liftQ _ (anCycleToHaZero A) (anCycleToHaZero_ker A)

private theorem anRelToHaZero_bijective (A : Set Y) :
    Function.Bijective (anRelToHaZero (Y := Y) A) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change cl ℤ A 0 (anToHaChain 0 c) = 0 at hx
    rw [cl_of (rel_zero A _), chainClass_eq_zero_iff] at hx
    obtain ⟨w, hw⟩ := hx
    obtain ⟨b, rfl⟩ := proj_surjective ℤ A 1 w
    change (singularPair ℤ A).d 1 0 ((singularPairProj ℤ A).f 1 b) =
      (singularPairProj ℤ A).f 0 (anToHaChain 0 c) at hw
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    have hmem : haToAnChain 0 (bd ℤ 0 b - anToHaChain 0 c) ∈ AN.SingHom.relChains A 0 :=
      haToAnChain_mem_relChains A 0 hw
    rw [map_sub, haToAn_anToHa, ← haToAnChain_bd] at hmem
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change c ∈ AN.SingHom.relBoundaries A 0
    have heq : c = AN.SingHom.boundaryPos 0 (haToAnChain 1 b) +
        (-(AN.SingHom.boundaryPos 0 (haToAnChain 1 b) - c)) := by abel
    rw [heq]
    exact Submodule.add_mem_sup ⟨haToAnChain 1 b, rfl⟩ (Submodule.neg_mem _ hmem)
  · intro v
    obtain ⟨b, hb, rfl⟩ := chainClass_surj (singularPair ℤ A) 0 v
    obtain ⟨c_ha, rfl⟩ := proj_surjective ℤ A 0 b
    have hc : haToAnChain 0 c_ha ∈ AN.SingHom.relCycles A 0 := by
      show AN.SingHom.boundary 0 (haToAnChain 0 c_ha) ∈ AN.SingHom.relChains A 0
      simp [AN.SingHom.boundary]
    refine ⟨AN.SingHom.relClass (haToAnChain 0 c_ha) hc, ?_⟩
    change cl ℤ A 0 (anToHaChain 0 (haToAnChain 0 c_ha)) = _
    rw [anToHa_haToAn, cl_of hb]
    rfl

/-- All-degree `ℤ`-linear equivalence between `AN.SingHom.relHomology k Y A` and
`(HA.singularPair ℤ A).homology k`. -/
def anRelEquivHaAny : (k : ℕ) → (A : Set Y) →
    AN.SingHom.relHomology k Y A ≃ₗ[ℤ] (singularPair ℤ A).homology k
  | 0, A => LinearEquiv.ofBijective (anRelToHaZero A) (anRelToHaZero_bijective A)
  | k' + 1, A => anRelEquivHa k' A

theorem anRelEquivHaAny_relClass (k : ℕ) (A : Set Y) {c : AN.SingHom.Chain k Y}
    (hc : c ∈ AN.SingHom.relCycles A k) :
    anRelEquivHaAny k A (AN.SingHom.relClass c hc) = cl ℤ A k (anToHaChain k c) := by
  cases k <;> rfl

/-- Naturality of `anRelEquivHaAny` with respect to `HA.pairMap`. -/
theorem anRelEquivHaAny_natural (k : ℕ) (f : C(Y, Z)) {A : Set Y} {B : Set Z}
    (hf : Set.MapsTo f A B) (x : AN.SingHom.relHomology k Y A) :
    anRelEquivHaAny k B (AN.SingHom.relMap f hf k x) =
      (HomologicalComplex.homologyMap (pairMap ℤ A B f hf) k).hom
        (anRelEquivHaAny k A x) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hrelA : GA.Impl.ReliefStalk.Rel ℤ A k (anToHaChain k c) := anCycle_to_haRel_any k A hc
  have hrelB : GA.Impl.ReliefStalk.Rel ℤ B k (anToHaChain k (AN.SingHom.pushChain f k c)) :=
    anCycle_to_haRel_any k B (AN.SingHom.pushChain_relCycles f hf k hc)
  change anRelEquivHaAny k B (AN.SingHom.relClass (AN.SingHom.pushChain f k c)
      (AN.SingHom.pushChain_relCycles f hf k hc)) =
    (HomologicalComplex.homologyMap (pairMap ℤ A B f hf) k).hom
      (anRelEquivHaAny k A (AN.SingHom.relClass c hc))
  rw [anRelEquivHaAny_relClass, anRelEquivHaAny_relClass, cl_of hrelA, cl_of hrelB]
  have hmap : ((pairMap ℤ A B f hf).f k).hom (pr ℤ A k (anToHaChain k c)) =
      pr ℤ B k (anToHaChain k (AN.SingHom.pushChain f k c)) := by
    change (pairMap ℤ A B f hf).f k ((singularPairProj ℤ A).f k (anToHaChain k c)) =
      (singularPairProj ℤ B).f k (anToHaChain k (AN.SingHom.pushChain f k c))
    rw [pairMap_proj_apply, anToHaChain_push]
  have hrelB' : (singularPair ℤ B).d k ((ComplexShape.down ℕ).next k)
      (((pairMap ℤ A B f hf).f k).hom (pr ℤ A k (anToHaChain k c))) = 0 := by
    rw [hmap]; exact hrelB
  have hcm := chainClass_map (singularPair ℤ A) k (pairMap ℤ A B f hf)
    (pr ℤ A k (anToHaChain k c)) hrelA hrelB'
  rw [hcm]
  have hcc : ∀ (b₁ b₂ : (singularPair ℤ B).X k) (hb : b₁ = b₂)
      (h₁ : (singularPair ℤ B).d k ((ComplexShape.down ℕ).next k) b₁ = 0)
      (h₂ : (singularPair ℤ B).d k ((ComplexShape.down ℕ).next k) b₂ = 0),
      GA.chainClass (singularPair ℤ B) k b₁ h₁ = GA.chainClass (singularPair ℤ B) k b₂ h₂ := by
    rintro b _ rfl _ _; rfl
  exact hcc _ _ hmap.symm hrelB hrelB'

end Comparison

end ImplicitAtlas.Impl.Full.GW.AtlasOrientTopo

end
