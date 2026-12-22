import ImplicitAtlas.Specs.Full.FA.FModuleModels

/-! # Elementwise computation in the Cartesian monoidal category `PartOrd`

Pardon arXiv:1309.2370v6, pp. 53–54: Definition 7.1.4 (the axioms (i)–(iii) of an F-module
poset) and Definition 7.1.7 ("`S_W` is itself an F-module poset").  The category `PartOrd` of
partially ordered sets carries the Cartesian monoidal structure of `FModuleModels.lean`
(`monoidalOfHasFiniteProducts`).  Morphisms of `PartOrd` are bundled monotone maps; the
associativity, unit and functoriality laws of an F-module with values in `PartOrd` are on-the-nose
equalities of such maps and are proved pointwise.  This file computes, elementwise, the tensor
product of morphisms, the whiskerings, the associator and `eqToHom`, through the identification
`PartOrd.tensorEquiv X Y : ↥(X ⊗ Y) ≃o ↥X × ↥Y`.  No mathematics of the paper is used: only
Mathlib plumbing for the product cone.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section
namespace ImplicitAtlas.Full.FA

universe u

/-- The first projection `X ⊗ Y → X` of the Cartesian product in `PartOrd`, as a monotone map. -/
noncomputable def PartOrd.fst (X Y : PartOrd.{u}) : ↥(X ⊗ Y) →o ↥X :=
  (prod.fst : X ⊗ Y ⟶ X)

/-- The second projection `X ⊗ Y → Y` of the Cartesian product in `PartOrd`, as a monotone map. -/
noncomputable def PartOrd.snd (X Y : PartOrd.{u}) : ↥(X ⊗ Y) →o ↥Y :=
  (prod.snd : X ⊗ Y ⟶ Y)

/-- A morphism of `PartOrd` as a monotone map (morphisms cannot be applied directly). -/
def PartOrd.asOrderHom {X Y : PartOrd.{u}} (f : X ⟶ Y) : ↥X →o ↥Y := f

/-- Equal morphisms of `PartOrd` agree on points. -/
theorem PartOrd.asOrderHom_congr {X Y : PartOrd.{u}} {f g : X ⟶ Y} (h : f = g) (x : ↥X) :
    PartOrd.asOrderHom f x = PartOrd.asOrderHom g x := by
  rw [h]

/-- Composition in `PartOrd` is pointwise composition. -/
theorem PartOrd.asOrderHom_comp {X Y Z : PartOrd.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : ↥X) :
    PartOrd.asOrderHom (f ≫ g) x = PartOrd.asOrderHom g (PartOrd.asOrderHom f x) := rfl

/-- The identity of `PartOrd` is the identity map. -/
theorem PartOrd.asOrderHom_id (X : PartOrd.{u}) (x : ↥X) :
    PartOrd.asOrderHom (𝟙 X) x = x := rfl

/-- `tensorEquiv` sends a point of `X ⊗ Y` to the pair of its two projections. -/
theorem PartOrd.tensorEquiv_apply (X Y : PartOrd.{u}) (x : ↥(X ⊗ Y)) :
    PartOrd.tensorEquiv X Y x = (PartOrd.fst X Y x, PartOrd.snd X Y x) := by
  have h1 := IsLimit.conePointUniqueUpToIso_hom_comp (prodIsProd X Y)
    (PartOrd.prodFanIsLimit X Y) ⟨WalkingPair.left⟩
  have h2 := IsLimit.conePointUniqueUpToIso_hom_comp (prodIsProd X Y)
    (PartOrd.prodFanIsLimit X Y) ⟨WalkingPair.right⟩
  refine Prod.ext ?_ ?_
  · exact congrArg (fun k : ↥(X ⊗ Y) →o ↥X => k x) h1
  · exact congrArg (fun k : ↥(X ⊗ Y) →o ↥Y => k x) h2

/-- The tensor product of two morphisms acts componentwise. -/
theorem PartOrd.tensorHom_apply {X X' Y Y' : PartOrd.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (x : ↥(X ⊗ Y)) :
    PartOrd.tensorEquiv X' Y' (PartOrd.asOrderHom (f ⊗ g) x) =
      (PartOrd.asOrderHom f (PartOrd.tensorEquiv X Y x).1,
        PartOrd.asOrderHom g (PartOrd.tensorEquiv X Y x).2) := by
  rw [PartOrd.tensorEquiv_apply, PartOrd.tensorEquiv_apply]
  refine Prod.ext ?_ ?_
  · exact PartOrd.asOrderHom_congr (X := X ⊗ Y) (Y := X') (f := (f ⊗ g) ≫ prod.fst)
      (g := prod.fst ≫ f) (prod.map_fst f g) x
  · exact PartOrd.asOrderHom_congr (X := X ⊗ Y) (Y := Y') (f := (f ⊗ g) ≫ prod.snd)
      (g := prod.snd ≫ g) (prod.map_snd f g) x

/-- Right whiskering acts on the first component only. -/
theorem PartOrd.whiskerRight_apply {X X' : PartOrd.{u}} (f : X ⟶ X') (Z : PartOrd.{u})
    (x : ↥(X ⊗ Z)) :
    PartOrd.tensorEquiv X' Z (PartOrd.asOrderHom (f ▷ Z) x) =
      (PartOrd.asOrderHom f (PartOrd.tensorEquiv X Z x).1, (PartOrd.tensorEquiv X Z x).2) :=
  PartOrd.tensorHom_apply f (𝟙 Z) x

/-- Left whiskering acts on the second component only. -/
theorem PartOrd.whiskerLeft_apply (X : PartOrd.{u}) {Y Y' : PartOrd.{u}} (g : Y ⟶ Y')
    (x : ↥(X ⊗ Y)) :
    PartOrd.tensorEquiv X Y' (PartOrd.asOrderHom (X ◁ g) x) =
      ((PartOrd.tensorEquiv X Y x).1, PartOrd.asOrderHom g (PartOrd.tensorEquiv X Y x).2) :=
  PartOrd.tensorHom_apply (𝟙 X) g x

/-- First component of the associator `(X ⊗ Y) ⊗ Z → X ⊗ (Y ⊗ Z)`. -/
theorem PartOrd.associator_fst (X Y Z : PartOrd.{u}) (x : ↥((X ⊗ Y) ⊗ Z)) :
    PartOrd.fst X (Y ⊗ Z) (PartOrd.asOrderHom (α_ X Y Z).hom x) =
      PartOrd.fst X Y (PartOrd.fst (X ⊗ Y) Z x) := by
  have e : (α_ X Y Z).hom ≫ (prod.fst : X ⊗ (Y ⊗ Z) ⟶ X) =
      (prod.fst : (X ⊗ Y) ⊗ Z ⟶ X ⊗ Y) ≫ (prod.fst : X ⊗ Y ⟶ X) := by
    change (Limits.prod.associator X Y Z).hom ≫ prod.fst = _
    simp
  exact PartOrd.asOrderHom_congr e x

/-- Middle component of the associator. -/
theorem PartOrd.associator_snd_fst (X Y Z : PartOrd.{u}) (x : ↥((X ⊗ Y) ⊗ Z)) :
    PartOrd.fst Y Z (PartOrd.snd X (Y ⊗ Z) (PartOrd.asOrderHom (α_ X Y Z).hom x)) =
      PartOrd.snd X Y (PartOrd.fst (X ⊗ Y) Z x) := by
  have e : (α_ X Y Z).hom ≫ (prod.snd : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ Z) ≫ (prod.fst : Y ⊗ Z ⟶ Y) =
      (prod.fst : (X ⊗ Y) ⊗ Z ⟶ X ⊗ Y) ≫ (prod.snd : X ⊗ Y ⟶ Y) := by
    change (Limits.prod.associator X Y Z).hom ≫ prod.snd ≫ prod.fst = _
    simp
  exact PartOrd.asOrderHom_congr e x

/-- Last component of the associator. -/
theorem PartOrd.associator_snd_snd (X Y Z : PartOrd.{u}) (x : ↥((X ⊗ Y) ⊗ Z)) :
    PartOrd.snd Y Z (PartOrd.snd X (Y ⊗ Z) (PartOrd.asOrderHom (α_ X Y Z).hom x)) =
      PartOrd.snd (X ⊗ Y) Z x := by
  have e : (α_ X Y Z).hom ≫ (prod.snd : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ Z) ≫ (prod.snd : Y ⊗ Z ⟶ Z) =
      (prod.snd : (X ⊗ Y) ⊗ Z ⟶ Z) := by
    change (Limits.prod.associator X Y Z).hom ≫ prod.snd ≫ prod.snd = _
    simp
  exact PartOrd.asOrderHom_congr e x

/-- The associator, written through `tensorEquiv` on the inner factor. -/
theorem PartOrd.associator_apply (X Y Z : PartOrd.{u}) (x : ↥((X ⊗ Y) ⊗ Z)) :
    PartOrd.tensorEquiv Y Z (PartOrd.snd X (Y ⊗ Z) (PartOrd.asOrderHom (α_ X Y Z).hom x)) =
      (PartOrd.snd X Y (PartOrd.fst (X ⊗ Y) Z x), PartOrd.snd (X ⊗ Y) Z x) := by
  rw [PartOrd.tensorEquiv_apply, PartOrd.associator_snd_fst, PartOrd.associator_snd_snd]

/-- In `PartOrd`, `eqToHom h` is transport along `h` (`cast`). -/
theorem PartOrd.eqToHom_apply {X Y : PartOrd.{u}} (h : X = Y) (x : ↥X) :
    PartOrd.asOrderHom (eqToHom h) x = cast (congrArg (fun Q : PartOrd.{u} => ↥Q) h) x := by
  subst h
  rfl

end ImplicitAtlas.Full.FA
end
