import ImplicitAtlas.Specs.CoefficientMap
import ImplicitAtlas.Specs.CechCohomology

/-!
# Descent of coefficient maps to Čech cohomology

Pardon, arXiv:1309.2370, Remarks A.4.1–A.4.2 (p. 119), Definition A.4.10 with (A.4.6) (p. 121) and
the diagram (A.5.3) (p. 125).

Let `u : KMap F G` be a morphism of complexes of K-presheaves (D32).  For every finite compact
cover `C`, `cechCoeffMap C u : cechTotal C F ⟶ cechTotal C G` is the chain map acting by `u` on
each simplex component.  It commutes with every refinement chain map of D29 (the sign and the
restriction `F(C.overlap (f T)) → F(D.overlap T)` do not interact with `u` because `u` is natural
with respect to restriction and linear):
`cechCoeffMap C u ≫ cechRefine C D f h G = cechRefine C D f h F ≫ cechCoeffMap D u`.

Consequently the cohomology maps `H^q(cechCoeffMap C u)` are compatible with the relations of the
direct-limit model `CechH` of D30, and induce a linear map `cechHMap u q : CechH F q → CechH G q`.
The cohomology is taken first, then the colimit, as in D30: `cechHMap` is the map out of the
quotient `CoverSum F q ⧸ cechRelations F q` induced by the sum of the maps
`mk ∘ coverIn_C ∘ H^q(cechCoeffMap C u)` (one for each cover).  The generator formula
`cechHMap_in` holds for every cover, including the empty cover, repeated pieces and non-injective
refinements; no unique refinement is chosen and no independence of the refinement on cohomology
(Remark A.4.1) is used.

Nothing is asserted about when `cechHMap u q` is an isomorphism (A.5.3, Lemma A.4.12,
Proposition A.4.14, Proposition A.5.4 are not presupposed), nor about functoriality in `u`.
-/

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F G : KPresheaf X} (u : KMap F G) {n m : ℕ} (C : CompactCover X n) (D : CompactCover X m)
  (f : Fin m → Fin n) (h : C.Refines D f)

/-- The coefficient map commutes with every refinement chain map. -/
theorem cechCoeffMap_refine :
    cechCoeffMap C u ≫ cechRefine C D f h G = cechRefine C D f h F ≫ cechCoeffMap D u := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  refine funext fun p => funext fun T => ?_
  show (cechRefine C D f h G).f q ((cechCoeffMap C u).f q x) p T =
    (cechCoeffMap D u).f q ((cechRefine C D f h F).f q x) p T
  simp only [cechRefine_apply, cechCoeffMap_apply]
  by_cases e : (T.val.image f).card = p + 1
  · simp only [dif_pos e, map_smul]
    rw [CoeffMapAux.app_res]
  · simp only [dif_neg e, map_zero]

namespace CechCoeffAux

/-- The induced cohomology maps commute with the refinement maps on cohomology. -/
theorem homologyMap_coeff_refine (q : ℤ) (x : (cechTotal C F).homology q) :
    HomologicalComplex.homologyMap (cechRefine C D f h G) q
        (HomologicalComplex.homologyMap (cechCoeffMap C u) q x) =
      HomologicalComplex.homologyMap (cechCoeffMap D u) q
        (HomologicalComplex.homologyMap (cechRefine C D f h F) q x) := by
  have h' := congrArg (fun φ : cechTotal C F ⟶ cechTotal D G =>
      HomologicalComplex.homologyMap φ q x)
    (cechCoeffMap_refine u C D f h)
  simp only [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at h'
  exact h'

end CechCoeffAux

/-- On the direct sum of the cohomology groups of all covers: apply the cohomology map of the
coefficient map on each summand and include it into the target model. -/
def cechCoeffSum (q : ℤ) : CoverSum F q →ₗ[ℚ] CechH G q :=
  DirectSum.toModule ℚ (CoverIndex X) (CechH G q) fun U =>
    ((cechRelations G q).mkQ.comp (coverIn G q U.2)).comp
      (HomologicalComplex.homologyMap (cechCoeffMap U.2 u) q).hom

theorem cechCoeffSum_coverIn (q : ℤ) (x : (cechTotal C F).homology q) :
    cechCoeffSum u q (coverIn F q C x) =
      (cechRelations G q).mkQ (coverIn G q C
        (HomologicalComplex.homologyMap (cechCoeffMap C u) q x)) := by
  simp only [cechCoeffSum, coverIn, DirectSum.toModule_lof]
  rfl

/-- The relations of the model for `F` are sent to zero. -/
theorem cechCoeffSum_relations (q : ℤ) :
    cechRelations F q ≤ LinearMap.ker (cechCoeffSum u q) := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨n, m, C, D, f, h, x, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, cechCoeffSum_coverIn, cechCoeffSum_coverIn,
    sub_eq_zero, coverIn_refine C D f h G q (HomologicalComplex.homologyMap (cechCoeffMap C u) q x),
    CechCoeffAux.homologyMap_coeff_refine]

/-- The map induced on the direct-limit Čech cohomology by a morphism of K-presheaves. -/
def cechHMap (q : ℤ) : CechH F q →ₗ[ℚ] CechH G q :=
  Submodule.liftQ (cechRelations F q) (cechCoeffSum u q) (cechCoeffSum_relations u q)

/-- The generator formula: on the class of `x` from the cover `C`, `cechHMap u q` is the class of
`H^q(cechCoeffMap C u) x` in the same cover. -/
theorem cechHMap_in (q : ℤ) (x : (cechTotal C F).homology q) :
    cechHMap u q ((cechRelations F q).mkQ (coverIn F q C x)) =
      (cechRelations G q).mkQ (coverIn G q C
        (HomologicalComplex.homologyMap (cechCoeffMap C u) q x)) := by
  unfold cechHMap
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  exact cechCoeffSum_coverIn u C q x

end ImplicitAtlas
end
