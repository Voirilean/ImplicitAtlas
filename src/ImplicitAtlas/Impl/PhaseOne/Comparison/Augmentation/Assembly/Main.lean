import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Bridge.Main
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.Main

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (F : KPresheaf X) (h₁ : ∀ i : ℤ, F.vanishes ⟨∅, isCompact_empty⟩ i)
  (h₂ : F.mvDescent)

include h₁ h₂

/-- Pardon A.4.14, finite covers. Merge the first two pieces at each induction step. -/
theorem cechAugmentation_bijective {n : ℕ} (C : CompactCover X n) (q : ℤ) :
    Function.Bijective ((HomologicalComplex.homologyMap (cechAugmentation C F) q).hom) := by
  induction n with
  | zero => exact cechAugmentation_bijective_empty F h₁ C q
  | succ n ih =>
    cases n with
    | zero => exact cechAugmentation_bijective_one F C q
    | succ k =>
      rw [← cechAugmentation_refine (mergedCover C) C (mergeFun k) (mergedCover_refines C) F,
        HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.coe_comp]
      exact (mergeRefine_bijective F h₂ C q).comp (ih (mergedCover C))

/-- Pardon A.4.14, direct limit. The inverses of the finite-cover augmentations
agree on every refinement relation, so they induce an inverse on the quotient. -/
theorem cechAugment_bijective (q : ℤ) : Function.Bijective (cechAugmentH F q) := by
  let H := ↥((F.obj ⟨Set.univ, isCompact_univ⟩).homology q)
  let e (U : CoverIndex X) : H ≃ₗ[ℚ] ↥((cechTotal U.2 F).homology q) :=
    LinearEquiv.ofBijective _ (cechAugmentation_bijective F h₁ h₂ U.2 q)
  let σ : CoverSum F q →ₗ[ℚ] H :=
    DirectSum.toModule ℚ (CoverIndex X) H (fun U => (e U).symm.toLinearMap)
  have eval {n : ℕ} (C : CompactCover X n) (y : H) :
      σ (coverIn F q C (HomologicalComplex.homologyMap (cechAugmentation C F) q y)) = y := by
    unfold σ coverIn
    rw [DirectSum.toModule_lof]
    exact (e ⟨n, C⟩).symm_apply_apply y
  have ker : cechRelations F q ≤ LinearMap.ker σ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, m, C, D, f, h, x, rfl⟩
    obtain ⟨y, hy⟩ := (cechAugmentation_bijective F h₁ h₂ C q).surjective x
    have he : HomologicalComplex.homologyMap (cechRefine C D f h F) q x =
        HomologicalComplex.homologyMap (cechAugmentation D F) q y := by
      rw [← hy, ← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
        cechAugmentation_refine]
    apply LinearMap.mem_ker.mpr
    rw [map_sub, he, ← hy, eval D, sub_eq_zero]
    exact eval C y
  have left : Function.LeftInverse ((cechRelations F q).liftQ σ ker) (cechAugmentH F q) := by
    intro y
    exact eval (trivialCover X) y
  have right : (cechAugmentH F q).comp σ = (cechRelations F q).mkQ := by
    apply DirectSum.linearMap_ext ℚ
    rintro ⟨n, C⟩
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (cechAugmentation_bijective F h₁ h₂ C q).surjective x
    change cechAugmentH F q (σ (coverIn F q C
      (HomologicalComplex.homologyMap (cechAugmentation C F) q y))) = _
    rw [eval]
    exact cechAugmentH_cover F C q y
  refine ⟨left.injective, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := (cechRelations F q).mkQ_surjective z
  exact ⟨σ x, LinearMap.congr_fun right x⟩

end ImplicitAtlas.PhaseOne
end
