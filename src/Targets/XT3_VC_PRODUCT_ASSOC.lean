import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Assoc.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory
open scoped TensorProduct

theorem verify_XT3_VC_PRODUCT_ASSOC :
    ∀ {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
      [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
      (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
      (hC : GA.UnitsAt C.lab R) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
      (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
      (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
      (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f)))
      (hP : GA.UnitsAt P.lab R) (hS : GA.UnitsAt S.lab R) (hQ : GA.UnitsAt Q.lab R)
      (hQ' : GA.UnitsAt Q'.lab R)
      (T₁ : RelativeExteriorProduct A B P hA hB hP)
      (T₂ : RelativeExteriorProduct P C Q hP hC hQ)
      (T₃ : RelativeExteriorProduct B C S hB hC hS)
      (T₄ : RelativeExteriorProduct A S Q' hA hS hQ'),
    ∃ w : ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z))),
        Homeomorph.prodAssoc X Y Z '' KL.val = KR.val → (
          (virtualRel Q' R hQ').obj KR ⟶ (virtualRel Q R hQ).obj KL),
      RelativeExteriorProductAssocStatement A B C P S Q Q' hA hB hC hP hS hQ hQ' T₁ T₂ T₃ T₄ w :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Assoc.proved
