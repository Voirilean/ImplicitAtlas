import ImplicitAtlas.Specs.CechRefinement

/-!
# Čech cohomology of a complex of K-presheaves as a direct limit over finite compact covers

Pardon, arXiv:1309.2370, Remarks A.4.1–A.4.2 (p. 119) and Definition A.4.10 with (A.4.6) (p. 121).

For a complex of K-presheaves `F` on a compact space `X`, `ˇH^q(X; F)` is the direct limit, over
the finite compact covers `X = ⋃ K_i` with the refinement maps, of the cohomology in degree `q` of
the Čech total complexes `cechTotal C F` (A.4.6).  We realise the direct limit as the standard
colimit of the diagram indexed by covers and refinements: the quotient of the direct sum
`CoverSum F q` of the cohomology groups by the submodule `cechRelations F q` spanned by the
relations `x_C - H(refine f)(x)_D`, one for every refinement `f : D → C` of covers and every class
`x` in the cohomology of the coarse cover.  Every refinement function `f` is a morphism, so
different refinements between the same covers are all imposed; by Remark A.4.1 they induce the same
map on cohomology, which is not assumed or used here.  The direct sum includes the empty cover
(`n = 0`, possible only for the empty space), repeated pieces and non-injective refinements.

The cohomology is taken first, then the colimit, so no choice of a unique refinement is needed.
The identifications of Lemma A.4.11 / Proposition A.4.14 with sheaf cohomology and the
properties A.5.4 are not assumed.
-/

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- The index of the diagram: finite compact covers of `X` with any number of pieces. -/
abbrev CoverIndex (X : Type) [TopologicalSpace X] := Σ n : ℕ, CompactCover X n

/-- The direct sum of the cohomology groups of the Čech total complexes over all finite compact
covers. -/
abbrev CoverSum (F : KPresheaf X) (q : ℤ) : Type :=
  ⨁ U : CoverIndex X, ↥((cechTotal U.2 F).homology q)

/-- The inclusion of the summand of the cover `C`. -/
def coverIn (F : KPresheaf X) (q : ℤ) {n : ℕ} (C : CompactCover X n) :
    ↥((cechTotal C F).homology q) →ₗ[ℚ] CoverSum F q :=
  DirectSum.lof ℚ (CoverIndex X) (fun U => ↥((cechTotal U.2 F).homology q)) ⟨n, C⟩

/-- The relations of the colimit: a class on a coarse cover is identified with its image in the
cohomology of any refinement. -/
def cechRelations (F : KPresheaf X) (q : ℤ) : Submodule ℚ (CoverSum F q) :=
  Submodule.span ℚ {v | ∃ (n m : ℕ) (C : CompactCover X n) (D : CompactCover X m)
    (f : Fin m → Fin n) (h : C.Refines D f) (x : (cechTotal C F).homology q),
    v = coverIn F q C x - coverIn F q D
      (HomologicalComplex.homologyMap (cechRefine C D f h F) q x)}

/-- Čech cohomology of `F` in degree `q`, as the direct limit over finite compact covers. -/
abbrev CechH (F : KPresheaf X) (q : ℤ) : Type := CoverSum F q ⧸ cechRelations F q

/-- A class on a cover and its image under any refinement have the same image in `CechH`. -/
theorem coverIn_refine {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
    (f : Fin m → Fin n) (h : C.Refines D f) (F : KPresheaf X) (q : ℤ)
    (x : (cechTotal C F).homology q) :
    (cechRelations F q).mkQ (coverIn F q C x) =
      (cechRelations F q).mkQ (coverIn F q D
        (HomologicalComplex.homologyMap (cechRefine C D f h F) q x)) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨n, m, C, D, f, h, x, rfl⟩

end ImplicitAtlas
end
