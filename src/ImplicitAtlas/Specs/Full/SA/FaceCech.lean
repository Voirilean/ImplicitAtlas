import ImplicitAtlas.Specs.Full.SA.FaceTotal
import ImplicitAtlas.Specs.Full.SA.FaceMorphism
import ImplicitAtlas.Impl.Full.SA.FaceCech.TotalMap

/-!
# The face Čech total complex of a system of complexes, and its functoriality
(Pardon, arXiv:1309.2370v6, Appendix A.9, pp. 130–131, (A.9.1)–(A.9.2))

This module assembles, for a fixed linearly ordered label set `I` and an arbitrary commutative
ring `R`, the part of the Čech complex of a rigid cover that does not depend on the cover:

* `FaceSystem R I` (`FaceColumns`): a system `S ↦ F(⋂_{x ∈ S} U_x)` of cochain complexes of
  `R`-modules over the finite subsets `S ⊆ I`, functorial for inclusions (the restriction maps);
* `Column p i` (`FaceColumns`): the product over the `(p+1)`-element subsets `T` of
  `(obj T).X i`, i.e. the product over simplices;
* `horizontal`, `vertical`, `hStep` (`FaceColumns`): the alternating sum of face maps with the sign
  `(-1)^{#{b ∈ T | b < a}}`, the internal differential twisted by `(-1)^p`, and the horizontal
  differential transported along an equality of internal degrees;
* `Cochains q`, `cechD`, `cechD_sq`, `total`, `total_X`, `total_d`, `cechD_lof` (`FaceTotal`):
  the cochains of total degree `q` are the **direct sum** over `p ≥ 0` of `Column p (q - p)`
  (the `⊕_{p≥0}` of (A.9.2), not a product); the total differential is horizontal plus vertical,
  horizontal first, and squares to zero;
* `Hom` with `app`, `naturality`, `column` (`FaceMorphism`): morphisms of face systems on the same
  labels, i.e. cochain maps for each finite subset, natural for inclusions.

What is added here is the induced map of total complexes.  `Hom.total u : A.total ⟶ B.total` acts
on each column summand by `Hom.column` (`total_lof`), commutes with the total differential
because `column` commutes with `horizontal`, `hStep` and `vertical`, and is functorial
(`total_id`, `total_comp`).  This is the refinement and coefficient-change map of (A.9.1)–(A.9.2)
for a fixed set of labels.

Nothing is assumed about `I` or `R` beyond a linear order and commutativity: `I` may be empty,
infinite, or have no relation to a space (no topology); `R` need not be divisible by `2`.  For
finite `I` only the columns `p < |I|` are nonzero.
-/

open CategoryTheory
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.SA.FaceSystem.Hom

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] {A B C : FaceSystem R I}

/-- The induced map of total complexes: the cochain map acting on each column summand by
`Hom.column`.  It commutes with the total differential (`totalMap_cechD`). -/
def total (u : Hom A B) : A.total ⟶ B.total where
  f q := ModuleCat.ofHom (u.totalMap q)
  comm' := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [A.total_d, B.total_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    exact (u.totalMap_cechD i x).symm

/-- On a column summand the induced map is `Hom.column`. -/
theorem total_lof (u : Hom A B) (q : ℤ) (p : ℕ) (x : A.Column p (q - (p : ℤ))) :
    (u.total.f q) (DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p x) =
      DirectSum.lof R ℕ (fun p : ℕ => B.Column p (q - (p : ℤ))) p
        (u.column p (q - (p : ℤ)) x) :=
  u.totalMap_lof q p x

/-- The identity morphism induces the identity of the total complex. -/
theorem total_id (A : FaceSystem R I) : (Hom.id A).total = 𝟙 A.total := by
  apply HomologicalComplex.hom_ext
  intro q
  rw [HomologicalComplex.id_f]
  apply ModuleCat.hom_ext
  exact totalMap_id A q

/-- Composition of morphisms induces composition of the maps of total complexes. -/
theorem total_comp (u : Hom A B) (v : Hom B C) : (u.comp v).total = u.total ≫ v.total := by
  apply HomologicalComplex.hom_ext
  intro q
  rw [HomologicalComplex.comp_f]
  apply ModuleCat.hom_ext
  exact totalMap_comp u v q

end ImplicitAtlas.Full.SA.FaceSystem.Hom

namespace ImplicitAtlas.Full.SA.FaceSystem

variable {R : Type} [CommRing R] {I : Type} (A : FaceSystem R I)

/-- For a finite label set only the columns `p < |I|` can be nonzero: a `(p+1)`-element subset of
`I` exists only if `p + 1 ≤ |I|`, so beyond that the product over simplices is empty.  This
includes the empty label set, where every column is trivial. -/
theorem column_subsingleton_of_card_le [Fintype I] (p : ℕ) (i : ℤ)
    (h : Fintype.card I ≤ p) : Subsingleton (A.Column p i) := by
  have hempty : IsEmpty {T : Finset I // T.card = p + 1} :=
    ⟨fun T => by
      have h1 := Finset.card_le_univ T.val
      have h2 := T.property
      omega⟩
  infer_instance

end ImplicitAtlas.Full.SA.FaceSystem
end
