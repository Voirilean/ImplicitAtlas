import Mathlib
import ImplicitAtlas.Specs.Full.SA.FaceCech
import ImplicitAtlas.Specs.Full.SA.PullOrientation
import ImplicitAtlas.Specs.Full.SA.PullColumns
import ImplicitAtlas.Impl.Full.SA.PullHorizontal
import ImplicitAtlas.Impl.Full.SA.FacePullback.TotalMap

/-!
# The signed pullback of face Čech total complexes along an arbitrary index map
(Pardon, arXiv:1309.2370v6, Remark A.4.1, footnote 42 (p. 119); Definitions A.9.2–4,
pp. 130–131, formulas (A.9.1)–(A.9.2))

The mainline `ImplicitAtlas.refineSign` and `CechRefinement.cechRefine` are stated only for maps
`Fin m → Fin n`.  A rigid cover has an infinite label set, so this module treats arbitrary
linearly ordered label sets `I`, `J` and an arbitrary map `g : I → J`:

* `inversions g S` and `pullSign g S = (-1)^{inversions g S}` (`PullOrientation`): the sign
  comparing the increasing orientation of a finite set `S ⊆ I` with that of its image `g S`;
  this is the sign `refineSign` for `Fin`;
* `PullDatum g A B` (`PullOrientation`): coefficient maps `B(g S) ⟶ A(S)` natural in `S`;
* `PullDatum.column` (`PullColumns`): the signed pullback on a column
  (`(S ↦ pullSign g S • (app S) (x_{g S}))` if `|g S| = p + 1`, and `0` if `g` collapses `S`);
  it commutes with the internal differential (`column_vertical`) and with the
  horizontal differential (`column_horizontal`, `PullHorizontal`, using the sign identity
  `pullSign_face` of `PullFaces`; the collisions of `g` cancel in pairs);
* `PullDatum.pullback` (this module): the induced cochain map `B.total ⟶ A.total` of
  direct-sum total complexes, acting on each summand by `column` (`pullback_lof`), and
  `pullback_natural`: compatibility with morphisms of the coefficient systems.

No monotonicity, no injectivity of `g`, no finiteness of `I`, `J` and no invertibility of `2` is
assumed; `R` is an arbitrary commutative ring.  Nothing is asserted about different pullback data
inducing the same map in cohomology.
-/

open CategoryTheory
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.SA.PullDatum

variable {I J : Type} [LinearOrder I] [LinearOrder J]
    {R : Type} [CommRing R] {g : I → J}
    {A : FaceSystem R I} {B : FaceSystem R J} (D : PullDatum g A B)

/-- The signed pullback of total complexes: the cochain map `B.total ⟶ A.total` acting on each
column summand by `column`.  It commutes with the total differential (`pullbackMap_cechD`). -/
def pullback : B.total ⟶ A.total where
  f q := ModuleCat.ofHom (D.pullbackMap q)
  comm' := by
    intro i j hij
    simp only [ComplexShape.up_Rel] at hij
    subst hij
    rw [B.total_d, A.total_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    exact (D.pullbackMap_cechD i x).symm

/-- On a column summand the pullback is the signed column pullback `column`. -/
theorem pullback_lof (q : ℤ) (p : ℕ) (x : B.Column p (q - (p : ℤ))) :
    (D.pullback.f q) (DirectSum.lof R ℕ (fun p : ℕ => B.Column p (q - (p : ℤ))) p x) =
      DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p
        (D.column p (q - (p : ℤ)) x) :=
  D.pullbackMap_lof q p x

/-- The pullback is natural for morphisms of the coefficient systems compatible with the
pullback data. -/
theorem pullback_natural {A' : FaceSystem R I} {B' : FaceSystem R J}
    (D' : PullDatum g A' B') (u : FaceSystem.Hom A A') (u' : FaceSystem.Hom B B')
    (h : ∀ S : Finset I, D.app S ≫ u.app S = u'.app (S.image g) ≫ D'.app S) :
    u'.total ≫ D'.pullback = D.pullback ≫ u.total := by
  apply HomologicalComplex.hom_ext
  intro q
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  apply ModuleCat.hom_ext
  exact D.pullbackMap_natural D' u u' h q

end ImplicitAtlas.Full.SA.PullDatum
end
