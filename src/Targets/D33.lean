import ImplicitAtlas.Specs.CechCoefficientMap

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {F G : KPresheaf X} (u : KMap F G) {n m : ℕ} (C : CompactCover X n)

theorem verify_d33_refine (D : CompactCover X m) (f : Fin m → Fin n) (h : C.Refines D f) :
    cechCoeffMap C u ≫ cechRefine C D f h G =
    cechRefine C D f h F ≫ cechCoeffMap D u := cechCoeffMap_refine u C D f h
theorem verify_d33_in (q : ℤ) (x : (cechTotal C F).homology q) :
    cechHMap u q ((cechRelations F q).mkQ (coverIn F q C x)) =
      (cechRelations G q).mkQ (coverIn G q C
        (HomologicalComplex.homologyMap (cechCoeffMap C u) q x)) := cechHMap_in u C q x

end ImplicitAtlas
end
