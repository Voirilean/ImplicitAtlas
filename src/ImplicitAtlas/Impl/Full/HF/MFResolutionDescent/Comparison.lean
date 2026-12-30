import Mathlib
import ImplicitAtlas.Specs.Full.HF.AugmentedMFResolution
import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Main
import ImplicitAtlas.Impl.Full.FA.DiagonalUnit.Unit
import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Coefficients

/-!
# MF resolution descent: comparison chains

Uniqueness and section-retraction naturality of `EQ.SimplexFrame.IsComparison` (Pardon (8.7.24)).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.HF.MFResolutionDescent

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.DgModule
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.DiagonalUnit
open ImplicitAtlas.Full.FA.DescentAlgebra
open ImplicitAtlas.Full.FA.TwistedRelations

section Comparison

variable {I A : Type} {Y : MFSet I}

/-- `SimplexFrame.IsImage` determines the augmented chain uniquely. -/
theorem isImage_unique (F : SimplexFrame Y) {S : Type} [TopologicalSpace S]
    (n : ℕ) (σ : VA.SingularIndex S n) {c₁ c₂ : augmentedChain Y A S n}
    (h₁ : F.IsImage n σ c₁) (h₂ : F.IsImage n σ c₂) : c₁ = c₂ := by
  obtain ⟨f₁, hn₁, hf₁, rfl⟩ := h₁
  obtain ⟨f₂, hn₂, hf₂, rfl⟩ := h₂
  have hf : f₁ = f₂ := ContinuousMap.ext fun m => (hf₁ m).trans (hf₂ m).symm
  subst hf
  rfl

/-- `SimplexFrame.IsComparison` determines the chain map uniquely. -/
theorem isComparison_unique (F : SimplexFrame Y) {S : Type} [TopologicalSpace S]
    {T : Set S} {R : Type} [CommRing R] (M : MFPairModel Y A T R)
    {g₁ g₂ : HA.singularPair R T ⟶ M.C}
    (h₁ : F.IsComparison M g₁) (h₂ : F.IsComparison M g₂) : g₁ = g₂ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := VA.pairProj_surjective R T n y
  induction x using Finsupp.induction_linear with
  | h0 =>
    simp only [map_zero]
  | hadd x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, hx₁, hx₂]
  | hsingle σ r =>
    have hsingle : Finsupp.single σ r = r • Finsupp.single σ (1 : R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, map_smul, map_smul]
    congr 1
    obtain ⟨c₁, hi₁, hg₁⟩ := h₁ n σ
    obtain ⟨c₂, hi₂, hg₂⟩ := h₂ n σ
    have hc : c₁ = c₂ := isImage_unique F n σ hi₁ hi₂
    apply (M.rep n).injective
    rw [hg₁, hg₂, hc]

/-- Postcomposition along a left-invertible continuous map commutes with `SimplexFrame.IsImage`. -/
theorem isImage_postcompose_of_retract (F : SimplexFrame Y)
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    (h₁ : C(S, V)) (h₂ : C(V, S)) (hret : ∀ x, h₂ (h₁ x) = x)
    (n : ℕ) (σ : VA.SingularIndex S n) {c' : augmentedChain Y A V n}
    (hc' : F.IsImage n
      ((TopCat.toSSet.map (X := TopCat.of S) (Y := TopCat.of V) h₁).app
        (Opposite.op (SimplexCategory.mk n)) σ) c') :
    F.IsImage n σ (mfPostcompose Y A h₂ n c') := by
  obtain ⟨f', hn, hf', rfl⟩ := hc'
  refine ⟨h₂.comp f', hn, fun m => ?_, ?_⟩
  · change h₂ (f' m) = _
    rw [hf' m]
    exact hret _
  · have hf'_eq : ∀ m, f' m = h₁ ((h₂.comp f') m) := fun m => by
      change f' m = h₁ (h₂ (f' m))
      rw [hf' m]
      exact congrArg h₁ (hret _).symm
    have hmpV : mfPush V F.map n
        (DirectSum.lof ℤ (MFGen F.model.toFaceIndex V n) (fun p => MFOr F.model.toFaceIndex p.1.1)
          ⟨⟨n, f'⟩, hn⟩ (F.orient n)) =
        mfPushGen V F.map n ⟨⟨n, f'⟩, hn⟩ (F.orient n) := by
      unfold mfPush
      exact DirectSum.toModule_lof _ _ _
    have hmpS : mfPush S F.map n
        (DirectSum.lof ℤ (MFGen F.model.toFaceIndex S n) (fun p => MFOr F.model.toFaceIndex p.1.1)
          ⟨⟨n, h₂.comp f'⟩, hn⟩ (F.orient n)) =
        mfPushGen S F.map n ⟨⟨n, h₂.comp f'⟩, hn⟩ (F.orient n) := by
      unfold mfPush
      exact DirectSum.toModule_lof _ _ _
    rw [hmpV, hmpS]
    unfold mfPushGen
    have hcont_iff :
        (Continuous (⇑f' ∘ (F.map.cellMap n).symm) ∧
          (Y.toFaceIndex.obj (F.map.toFun n)).topDim = n) ↔
        (Continuous (⇑(h₂.comp f') ∘ (F.map.cellMap n).symm) ∧
          (Y.toFaceIndex.obj (F.map.toFun n)).topDim = n) := by
      constructor
      · rintro ⟨hc, hd⟩
        exact ⟨h₂.continuous.comp hc, hd⟩
      · rintro ⟨hc, hd⟩
        have hfun : (⇑f' ∘ (F.map.cellMap n).symm) = ⇑h₁ ∘ (⇑(h₂.comp f') ∘ (F.map.cellMap n).symm) := by
          funext z
          exact hf'_eq _
        rw [hfun]
        exact ⟨h₁.continuous.comp hc, hd⟩
    by_cases hcond : Continuous (⇑f' ∘ (F.map.cellMap n).symm) ∧
        (Y.toFaceIndex.obj (F.map.toFun n)).topDim = n
    · rw [dif_pos hcond, dif_pos (hcont_iff.mp hcond)]
      dsimp only [LinearMap.comp_apply, augZero, mfPostcompose]
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof, DirectSum.toModule_lof]
      rfl
    · rw [dif_neg hcond, dif_neg (mt hcont_iff.mpr hcond)]
      simp only [LinearMap.zero_apply, map_zero]

/-- Pulling back along a section and pushing forward along an `Induced` retraction preserves
`SimplexFrame.IsComparison`. -/
theorem isComparison_section_retract (F : SimplexFrame Y)
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    {T : Set S} {U : Set V} {R : Type} [CommRing R]
    (h₁ : C(S, V)) (hh₁ : Set.MapsTo h₁ T U)
    (h₂ : C(V, S)) (hret : ∀ x, h₂ (h₁ x) = x)
    (M : MFPairModel Y A U R) (N : MFPairModel Y A T R)
    {ι : HA.singularPair R U ⟶ M.C} (hι : F.IsComparison M ι)
    {φ : M.C ⟶ N.C} (hφ : M.Induced N h₂ φ) :
    F.IsComparison N (HA.pairMap R T U h₁ hh₁ ≫ ι ≫ φ) := by
  intro n σ
  let σ' : VA.SingularIndex V n :=
    (TopCat.toSSet.map (X := TopCat.of S) (Y := TopCat.of V) h₁).app
      (Opposite.op (SimplexCategory.mk n)) σ
  obtain ⟨c', hc', hι'⟩ := hι n σ'
  refine ⟨mfPostcompose Y A h₂ n c', isImage_postcompose_of_retract F h₁ h₂ hret n σ hc', ?_⟩
  have hproj : ((HA.pairMap R T U h₁ hh₁).f n).hom
      (((HA.singularPairProj R T).f n).hom (Finsupp.single σ (1 : R))) =
      ((HA.singularPairProj R U).f n).hom (Finsupp.single σ' (1 : R)) := by
    have hp := congrArg (fun m => (m.f n).hom (Finsupp.single σ (1 : R)))
      (HA.pairMap_proj R T U h₁ hh₁)
    refine hp.trans ?_
    change ((HA.singularPairProj R U).f n).hom
      (Finsupp.mapDomain
        ((TopCat.toSSet.map (X := TopCat.of S) (Y := TopCat.of V) h₁).app
          (Opposite.op (SimplexCategory.mk n)))
        (Finsupp.single σ (1 : R))) =
      ((HA.singularPairProj R U).f n).hom (Finsupp.single σ' (1 : R))
    congr 1
    exact Finsupp.mapDomain_single
  change N.rep n ((φ.f n).hom ((ι.f n).hom (((HA.pairMap R T U h₁ hh₁).f n).hom
    (((HA.singularPairProj R T).f n).hom (Finsupp.single σ 1))))) = _
  rw [hproj]
  have hre : (ι.f n).hom (((HA.singularPairProj R U).f n).hom (Finsupp.single σ' 1)) =
      (M.rep n).symm ((1 : R) ⊗ₜ[ℤ] (Submodule.mkQ (mfPairSupported Y A U n)) c') := by
    rw [← hι', LinearEquiv.symm_apply_apply]
  rw [hre]
  exact hφ n 1 c'

end Comparison

end ImplicitAtlas.Full.HF.MFResolutionDescent
end
