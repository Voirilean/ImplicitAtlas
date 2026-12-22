import ImplicitAtlas.Specs.CoefficientMap

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {F G : KPresheaf X} {n : ℕ} (C : CompactCover X n)

theorem verify_d32_natural (u : KMap F G) (K L : KSet X) (h : L.1 ⊆ K.1) :
    F.res K L h ≫ u.app L = u.app K ≫ G.res K L h := u.naturality K L h
theorem verify_d32_apply (u : KMap F G) (q : ℤ) (x : CechGraded C F q) (p : ℕ)
    (T : {S : Finset (Fin n) // S.card = p + 1}) :
    (cechCoeffMap C u).f q x p T =
      (u.app (C.overlap T.val)).f (q - p) (x p T) := cechCoeffMap_apply C u q x p T

end ImplicitAtlas
end
