import Mathlib
import ImplicitAtlas.Specs.Full.SA.FaceTotal
import ImplicitAtlas.Specs.Full.SA.FaceMorphism
import ImplicitAtlas.Specs.Full.SA.PullColumns
import ImplicitAtlas.Impl.Full.SA.PullHorizontal
import ImplicitAtlas.Impl.Full.SA.FaceCech.TotalMap

/-!
# The signed pullback on the direct-sum cochains

Pardon, arXiv:1309.2370v6, Remark A.4.1 and footnote 42 (p. 119); Definitions A.9.2–4
(pp. 130–131), formulas (A.9.1)–(A.9.2).  For an arbitrary map `g : I → J` of linearly ordered
label sets, an arbitrary commutative ring `R` and a `PullDatum g A B`, the signed pullback `column`
acts on each column `Column p (q - p)`; on the direct-sum cochains `Cochains q` it acts summand by
summand (`DirectSum.toModule` of `lof ∘ column`).

This module proves the facts the total complex needs:

* `pullbackMap_lof`: the action on a summand;
* `column_hStep`: `column` commutes with `horizontal` along an equality of internal degrees
  (the transport used in the total differential), from `column_horizontal`;
* `pullbackMap_cechD`: commutation with the total differential, from `column_hStep` and
  `column_vertical`;
* `pullbackMap_natural`: compatibility with morphisms of the coefficient systems (from
  `column_natural`).

No monotonicity, no injectivity of `g`, no finiteness of the label sets and no invertibility of
`2` is used.
-/

open CategoryTheory
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.SA.PullDatum

variable {I J : Type} [LinearOrder I] [LinearOrder J]
    {R : Type} [CommRing R] {g : I → J}
    {A : FaceSystem R I} {B : FaceSystem R J} (D : PullDatum g A B)

/-- Version of `column_horizontal` with degree transport, for a summand of the direct-sum
totalization. -/
theorem column_hStep (p : ℕ) {i j : ℤ} (e : i = j) (x : B.Column p i) :
    D.column (p + 1) j (B.hStep p e x) = A.hStep p e (D.column p i x) := by
  subst j
  exact D.column_horizontal p i x

/-- The action of the signed pullback on the cochains of total degree `q`: the sum over `p` of
the maps `column`. -/
def pullbackMap (q : ℤ) : B.Cochains q →ₗ[R] A.Cochains q :=
  DirectSum.toModule R ℕ (A.Cochains q) (fun p =>
    DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p ∘ₗ D.column p (q - (p : ℤ)))

/-- On a column summand `pullbackMap` acts by `column`. -/
theorem pullbackMap_lof (q : ℤ) (p : ℕ) (x : B.Column p (q - (p : ℤ))) :
    D.pullbackMap q (DirectSum.lof R ℕ (fun p : ℕ => B.Column p (q - (p : ℤ))) p x) =
      DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p
        (D.column p (q - (p : ℤ)) x) := by
  simp only [pullbackMap, DirectSum.toModule_lof, LinearMap.comp_apply]

/-- `pullbackMap` commutes with the total Čech differentials. -/
theorem pullbackMap_cechD (q : ℤ) (x : B.Cochains q) :
    D.pullbackMap (q + 1) (B.cechD q x) = A.cechD q (D.pullbackMap q x) := by
  induction x using DirectSum.induction_on with
  | H_zero => simp
  | H_basic p x =>
    rw [← DirectSum.lof_eq_of R]
    simp only [B.cechD_lof, A.cechD_lof, map_add, D.pullbackMap_lof, D.column_hStep,
      D.column_vertical]
  | H_plus x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Compatibility of `pullbackMap` with morphisms of the coefficient systems. -/
theorem pullbackMap_natural {A' : FaceSystem R I} {B' : FaceSystem R J}
    (D' : PullDatum g A' B') (u : FaceSystem.Hom A A') (u' : FaceSystem.Hom B B')
    (h : ∀ S : Finset I, D.app S ≫ u.app S = u'.app (S.image g) ≫ D'.app S) (q : ℤ) :
    D'.pullbackMap q ∘ₗ u'.totalMap q = u.totalMap q ∘ₗ D.pullbackMap q := by
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    u'.totalMap_lof, D'.pullbackMap_lof, D.pullbackMap_lof, u.totalMap_lof,
    D.column_natural D' u u' h]

end ImplicitAtlas.Full.SA.PullDatum
end
