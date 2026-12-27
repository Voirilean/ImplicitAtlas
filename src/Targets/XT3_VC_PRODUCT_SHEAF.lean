import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Sheaf.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory
open scoped TensorProduct

theorem verify_XT3_VC_PRODUCT_SHEAF :
    ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
      [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
      (T : RelativeExteriorProduct A B P hA hB hP),
    RelativeExteriorProductSheafStatement A B P hA hB hP T :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Sheaf.proved
