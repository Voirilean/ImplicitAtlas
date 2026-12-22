import ImplicitAtlas.Specs.Full.SA.FaceTotal
import ImplicitAtlas.Specs.Full.SA.FaceMorphism

/-!
# Morphisms of face systems on the direct-sum cochains

Pardon, arXiv:1309.2370v6, Appendix A.9, pp. 130–131, (A.9.1)–(A.9.2), for a fixed set of labels
(before passing to the limit over rigid covers).  A morphism `u : Hom A B` of face systems acts on
each column `Column p (q - p)` (`Hom.column`); on the direct sum `Cochains q` it acts summand by
summand (`DirectSum.toModule` of `lof ∘ column`).  The four facts proved here are what the total
complex needs: the action on a summand, the commutation with the total differential, the identity
and the composition.

No finiteness, no topology: `R` is an arbitrary commutative ring and `I` an arbitrary linearly
ordered type.
-/

open CategoryTheory
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.SA.FaceSystem.Hom

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] {A B C : FaceSystem R I}

/-- The action of `u` on the cochains of total degree `q`: the sum over `p` of the maps `column`. -/
def totalMap (u : Hom A B) (q : ℤ) : A.Cochains q →ₗ[R] B.Cochains q :=
  DirectSum.toModule R ℕ (B.Cochains q) (fun p =>
    DirectSum.lof R ℕ (fun p : ℕ => B.Column p (q - (p : ℤ))) p ∘ₗ u.column p (q - (p : ℤ)))

omit [LinearOrder I] in
/-- On a column summand `totalMap` acts by `column`. -/
theorem totalMap_lof (u : Hom A B) (q : ℤ) (p : ℕ) (x : A.Column p (q - (p : ℤ))) :
    u.totalMap q (DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p x) =
      DirectSum.lof R ℕ (fun p : ℕ => B.Column p (q - (p : ℤ))) p
        (u.column p (q - (p : ℤ)) x) := by
  simp only [totalMap, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- `totalMap` commutes with the total Čech differential. -/
theorem totalMap_cechD (u : Hom A B) (q : ℤ) (x : A.Cochains q) :
    u.totalMap (q + 1) (A.cechD q x) = B.cechD q (u.totalMap q x) := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_basic p x =>
    rw [← DirectSum.lof_eq_of R]
    simp only [A.cechD_lof, B.cechD_lof, map_add, u.totalMap_lof, u.column_hStep,
      u.column_vertical]
  | H_plus x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

omit [LinearOrder I] in
/-- The identity acts as the identity. -/
theorem totalMap_id (A : FaceSystem R I) (q : ℤ) :
    (Hom.id A).totalMap q = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, totalMap_lof, column_id]
  rfl

omit [LinearOrder I] in
/-- Composition of morphisms is composition of the actions. -/
theorem totalMap_comp (u : Hom A B) (v : Hom B C) (q : ℤ) :
    (u.comp v).totalMap q = v.totalMap q ∘ₗ u.totalMap q := by
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, totalMap_lof, LinearMap.comp_apply, LinearMap.comp_apply,
    totalMap_lof, totalMap_lof, column_comp]

end ImplicitAtlas.Full.SA.FaceSystem.Hom
end
