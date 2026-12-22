import ImplicitAtlas.Specs.CechCohomology

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
  (f : Fin m → Fin n) (h : C.Refines D f) (F : KPresheaf X)

theorem verify_d30_sum (q : ℤ) :
    CoverSum F q = (⨁ U : (Σ n : ℕ, CompactCover X n), ↥((cechTotal U.2 F).homology q)) := rfl
theorem verify_d30_in (q : ℤ) :
    coverIn F q C = DirectSum.lof ℚ (CoverIndex X)
      (fun U => ↥((cechTotal U.2 F).homology q)) ⟨n,C⟩ := rfl
theorem verify_d30_rel (q : ℤ) :
    cechRelations F q =
      Submodule.span ℚ {v | ∃ (n m : ℕ) (C : CompactCover X n) (D : CompactCover X m)
        (f : Fin m → Fin n) (h : C.Refines D f) (x : (cechTotal C F).homology q),
        v = coverIn F q C x - coverIn F q D
          (HomologicalComplex.homologyMap (cechRefine C D f h F) q x)} := rfl
theorem verify_d30_quot (q : ℤ) : CechH F q = (CoverSum F q ⧸ cechRelations F q) := rfl
theorem verify_d30_map (q : ℤ) (x : (cechTotal C F).homology q) :
    (cechRelations F q).mkQ (coverIn F q C x) =
    (cechRelations F q).mkQ (coverIn F q D
      (HomologicalComplex.homologyMap (cechRefine C D f h F) q x)) := coverIn_refine C D f h F q x

end ImplicitAtlas
end
