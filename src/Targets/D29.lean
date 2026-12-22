import ImplicitAtlas.Specs.CechRefinement

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
  (f : Fin m → Fin n) (h : C.Refines D f) (F : KPresheaf X)

theorem verify_d29_apply (q : ℤ) (x : CechGraded C F q) (p : ℕ)
    (T : {T : Finset (Fin m) // T.card = p + 1}) :
    (cechRefine C D f h F).f q x p T =
      if e : (T.val.image f).card = p+1 then
        refineSign f T.val • (F.res _ _ (C.refinement_subset D f h T.val)).f (q - (p : ℤ))
          (x p ⟨T.val.image f, e⟩)
      else 0 := cechRefine_apply C D f h F q x p T

end ImplicitAtlas
end
