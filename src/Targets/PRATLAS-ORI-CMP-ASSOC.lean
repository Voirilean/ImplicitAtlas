import ImplicitAtlas.Impl.Full.HA.PointCrossAssoc.Basic

open CategoryTheory
open scoped TensorProduct
open ImplicitAtlas.Full.HA

theorem verify_PRATLAS_ORI_CMP_ASSOC :
    ∀ (R : Type) [CommRing R] (h : RelativeShuffleLeibniz R) {X Y Z : Type}
      [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (x : X) (y : Y) (z : Z)
      (p q r : ℕ) (a : pointH R x p) (b : pointH R y q) (c : pointH R z r)
      (α : C((X × Y) × Z, X × (Y × Z))) (_ : ∀ w, α w = (w.1.1, (w.1.2, w.2)))
      (hα : Set.MapsTo α {((x, y), z)}ᶜ {(x, (y, z))}ᶜ),
      pointMap R ((x, y), z) (x, (y, z)) (p + q + r) α hα
          (pointCross R h (x, y) z (p + q) r
            (pointCross R h x y p q (a ⊗ₜ[R] b) ⊗ₜ[R] c)) =
        relCast R (congrArg (pointH R (x, (y, z))) (Nat.add_assoc p q r).symm)
          (pointCross R h x (y, z) p (q + r) (a ⊗ₜ[R] pointCross R h y z q r (b ⊗ₜ[R] c))) :=
  ImplicitAtlas.Full.HA.Impl.PointCrossAssoc.pointCross_assoc
