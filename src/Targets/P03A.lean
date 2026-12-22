import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Bridge.Main

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.PhaseOne

theorem verify_p03a
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : KPresheaf X) (h₁ : ∀ i : ℤ, F.vanishes ⟨∅, isCompact_empty⟩ i) (q : ℤ)
    {K L : CochainComplex (ModuleCat.{0} ℚ) ℤ} (f : K ⟶ L) [IsIso f]
    (hinj : ∀ z : K.X q, K.d q (q+1) z = 0 →
      (∃ x : L.X (q-1), L.d (q-1) q x = f.f q z) →
      ∃ y : K.X (q-1), K.d (q-1) q y = z)
    (hsurj : ∀ x : L.X q, L.d q (q+1) x = 0 →
      ∃ (y : K.X q) (x' : L.X (q-1)), K.d q (q+1) y = 0 ∧ L.d (q-1) q x' + f.f q y = x) :
    Function.Bijective ((HomologicalComplex.homologyMap f q).hom) ∧
      (∀ C : CompactCover X 0,
        Function.Bijective ((HomologicalComplex.homologyMap (cechAugmentation C F) q).hom)) ∧
      (∀ C : CompactCover X 1,
        Function.Bijective ((HomologicalComplex.homologyMap (cechAugmentation C F) q).hom)) :=
  ⟨homologyMap_bijective_of_cycle_bounds f q hinj hsurj,
    fun C => cechAugmentation_bijective_empty F h₁ C q,
    fun C => cechAugmentation_bijective_one F C q⟩

end ImplicitAtlas.PhaseOne
end
