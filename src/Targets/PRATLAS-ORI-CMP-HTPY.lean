import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic

open CategoryTheory
open scoped TensorProduct
open ImplicitAtlas.Full.HA

theorem verify_PRATLAS_ORI_CMP_HTPY :
    (∀ (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (x : X) (y : Y) (n : ℕ) (H : C(X × unitInterval, Y)) (f g : C(X, Y))
      (_ : ∀ z, f z = H (z, 0)) (_ : ∀ z, g z = H (z, 1))
      (_ : ∀ z t, z ≠ x → H (z, t) ≠ y)
      (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {x}ᶜ {y}ᶜ),
      pointMap R x y n f hf = pointMap R x y n g hg) ∧
    (∀ (R : Type) [CommRing R] (h : RelativeShuffleLeibniz R) {X V : Type}
      [TopologicalSpace X] [TopologicalSpace V] [Subsingleton V] (v : V),
      ∃ ε : pointH R v 0, ∀ (x : X) (n : ℕ) (a : pointH R x n) (i : C(X, X × V))
        (_ : ∀ z, i z = (z, v)) (hi : Set.MapsTo i {x}ᶜ {(x, v)}ᶜ),
        pointCross R h x v n 0 (a ⊗ₜ[R] ε) = pointMap R x (x, v) n i hi a) :=
  ⟨ImplicitAtlas.Full.HA.Impl.PointHomotopy.pointMap_eq_of_homotopy,
    ImplicitAtlas.Full.HA.Impl.PointHomotopy.exists_pointCross_unit⟩
