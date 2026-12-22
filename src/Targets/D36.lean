import ImplicitAtlas.Specs.CechAugmentationLimit

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (F : KPresheaf X) {n : ℕ} (C : CompactCover X n)

theorem verify_d36_cover (q : ℤ) (x : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q) :
    cechAugmentH F q x = (cechRelations F q).mkQ (coverIn F q C
      (HomologicalComplex.homologyMap (cechAugmentation C F) q x)) :=
  cechAugmentH_cover F C q x

end ImplicitAtlas
end
