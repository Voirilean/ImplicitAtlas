import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Assembly.Main

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.PhaseOne

theorem verify_p03c
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : KPresheaf X) (h₁ : ∀ i : ℤ, F.vanishes ⟨∅, isCompact_empty⟩ i)
    (h₂ : F.mvDescent) {n : ℕ} (C : CompactCover X n) (q : ℤ) :
    Function.Bijective ((HomologicalComplex.homologyMap (cechAugmentation C F) q).hom) ∧
      Function.Bijective (cechAugmentH F q) :=
  ⟨cechAugmentation_bijective F h₁ h₂ C q, cechAugment_bijective F h₁ h₂ q⟩

end ImplicitAtlas.PhaseOne
end
