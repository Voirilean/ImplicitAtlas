import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_PRODUCT :
  (∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
    [Fintype ι] [Fintype κ] (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (R : Type) [CommRing R]
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R),
    ∃ P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e), ∃ hP : GA.UnitsAt P.lab R,
    ProductAtlasData A B P ∧ ProductDeformStatement A B P ∧
    ∃ T : RelativeExteriorProduct A B P hA hB hP,
    RelativeExteriorProductInducedStatement A B P hA hB hP T ∧
    RelativeExteriorProductSheafStatement A B P hA hB hP T) ∧
  (∀ {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
    [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
    (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
    (hC : GA.UnitsAt C.lab R) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
    (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
    (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f))),
    ProductAtlasData A B P → ProductAtlasData B C S → ProductAtlasData P C Q →
    ProductAtlasData A S Q' →
    ∀ (hP : GA.UnitsAt P.lab R) (hS : GA.UnitsAt S.lab R) (hQ : GA.UnitsAt Q.lab R)
    (hQ' : GA.UnitsAt Q'.lab R),
    ∃ (T₁ : RelativeExteriorProduct A B P hA hB hP)
    (T₂ : RelativeExteriorProduct P C Q hP hC hQ)
    (T₃ : RelativeExteriorProduct B C S hB hC hS)
    (T₄ : RelativeExteriorProduct A S Q' hA hS hQ')
    (w : ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z))),
    Homeomorph.prodAssoc X Y Z '' KL.val = KR.val → (
    (virtualRel Q' R hQ').obj KR ⟶ (virtualRel Q R hQ).obj KL)),
    RelativeExteriorProductAssocStatement A B C P S Q Q' hA hB hC hP hS hQ hQ' T₁ T₂ T₃ T₄ w) :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.proved
