import Mathlib
import ImplicitAtlas.Impl.Full.FA.PartOrdCartesian.Basic

open CategoryTheory MonoidalCategory Limits
open ImplicitAtlas.Full.FA in
example (X Y : PartOrd.{u}) (x : ↥(X ⊗ Y)) :
    PartOrd.tensorEquiv X Y x = (PartOrd.fst X Y x, PartOrd.snd X Y x) :=
  PartOrd.tensorEquiv_apply X Y x

open ImplicitAtlas.Full.FA in
example {X X' Y Y' : PartOrd.{u}} (f : X ⟶ X') (g : Y ⟶ Y') (x : ↥(X ⊗ Y)) :
    PartOrd.tensorEquiv X' Y' (PartOrd.asOrderHom (f ⊗ g) x) =
      (PartOrd.asOrderHom f (PartOrd.tensorEquiv X Y x).1,
        PartOrd.asOrderHom g (PartOrd.tensorEquiv X Y x).2) :=
  PartOrd.tensorHom_apply f g x

open ImplicitAtlas.Full.FA in
example {X X' : PartOrd.{u}} (f : X ⟶ X') (Z : PartOrd.{u}) (x : ↥(X ⊗ Z)) :
    PartOrd.tensorEquiv X' Z (PartOrd.asOrderHom (f ▷ Z) x) =
      (PartOrd.asOrderHom f (PartOrd.tensorEquiv X Z x).1, (PartOrd.tensorEquiv X Z x).2) :=
  PartOrd.whiskerRight_apply f Z x

open ImplicitAtlas.Full.FA in
example (X : PartOrd.{u}) {Y Y' : PartOrd.{u}} (g : Y ⟶ Y') (x : ↥(X ⊗ Y)) :
    PartOrd.tensorEquiv X Y' (PartOrd.asOrderHom (X ◁ g) x) =
      ((PartOrd.tensorEquiv X Y x).1, PartOrd.asOrderHom g (PartOrd.tensorEquiv X Y x).2) :=
  PartOrd.whiskerLeft_apply X g x

open ImplicitAtlas.Full.FA in
example (X Y Z : PartOrd.{u}) (x : ↥((X ⊗ Y) ⊗ Z)) :
    PartOrd.fst X (Y ⊗ Z) (PartOrd.asOrderHom (α_ X Y Z).hom x) =
      PartOrd.fst X Y (PartOrd.fst (X ⊗ Y) Z x) :=
  PartOrd.associator_fst X Y Z x

open ImplicitAtlas.Full.FA in
example (X Y Z : PartOrd.{u}) (x : ↥((X ⊗ Y) ⊗ Z)) :
    PartOrd.fst Y Z (PartOrd.snd X (Y ⊗ Z) (PartOrd.asOrderHom (α_ X Y Z).hom x)) =
      PartOrd.snd X Y (PartOrd.fst (X ⊗ Y) Z x) :=
  PartOrd.associator_snd_fst X Y Z x

open ImplicitAtlas.Full.FA in
example (X Y Z : PartOrd.{u}) (x : ↥((X ⊗ Y) ⊗ Z)) :
    PartOrd.snd Y Z (PartOrd.snd X (Y ⊗ Z) (PartOrd.asOrderHom (α_ X Y Z).hom x)) =
      PartOrd.snd (X ⊗ Y) Z x :=
  PartOrd.associator_snd_snd X Y Z x

open ImplicitAtlas.Full.FA in
example (X Y Z : PartOrd.{u}) (x : ↥((X ⊗ Y) ⊗ Z)) :
    PartOrd.tensorEquiv Y Z (PartOrd.snd X (Y ⊗ Z) (PartOrd.asOrderHom (α_ X Y Z).hom x)) =
      (PartOrd.snd X Y (PartOrd.fst (X ⊗ Y) Z x), PartOrd.snd (X ⊗ Y) Z x) :=
  PartOrd.associator_apply X Y Z x

open ImplicitAtlas.Full.FA in
example {X Y : PartOrd.{u}} (h : X = Y) (x : ↥X) :
    PartOrd.asOrderHom (eqToHom h) x = cast (congrArg (fun Q : PartOrd.{u} => ↥Q) h) x :=
  PartOrd.eqToHom_apply h x
