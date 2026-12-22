import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.Main

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.PhaseOne

theorem verify_p03b
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : KPresheaf X) (h₂ : F.mvDescent) {n : ℕ} (D : CompactCover X (n+2)) (q : ℤ) :
    Function.Bijective ((HomologicalComplex.homologyMap
      (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F) q).hom) :=
  mergeRefine_bijective F h₂ D q

end ImplicitAtlas.PhaseOne
end
