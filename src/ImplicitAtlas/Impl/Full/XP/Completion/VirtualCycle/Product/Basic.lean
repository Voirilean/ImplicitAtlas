import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Partial.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Induced.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Boundary.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Sheaf.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Assoc.Basic

/-!
# Exterior products of implicit atlases (Pardon, Definitions 6.3.1 and 6.3.2)

This file assembles the six constructions in the neighbouring directories into the statement of the
relative exterior product: existence of a product atlas with compatible orientation-free data, the
induced maps on virtual cochains, their sheaf form, and associativity.
-/

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product

/-- Every product atlas carries a relative exterior product: the chart level maps give partial
products, which induce the maps on virtual cochains and their absolute and boundary analogues. -/
theorem relativeExteriorProduct_nonempty
    {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι]
    [Fintype κ] {d e : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (hP : GA.UnitsAt P.lab R)
    (hdata : ProductAtlasData A B P) :
    Nonempty (RelativeExteriorProduct A B P hA hB hP) := by
  obtain ⟨hlab, hbd, chart, hc⟩ := hdata
  obtain ⟨pp, htr, hres, hform⟩ := Partial.proved A B R hA hB P chart hbd hc hP
  obtain ⟨rel, hind, hrelres⟩ := Induced.proved A B R hA hB P hP hlab pp htr hres
  obtain ⟨abs, bd, habsres, hbdres, hincl, hboundary⟩ :=
    Boundary.proved A B R hA hB P chart hbd hc hP pp htr hres hform rel hind hrelres
  exact ⟨{
    chart := chart
    isProduct := hc
    rel := rel
    abs := abs
    bd := bd
    rel_restrict := hrelres
    abs_restrict := habsres
    bd_restrict := hbdres
    incl := hincl
    boundary := hboundary
    partialProduct := pp
    partialProduct_transfer := htr
    partialProduct_formula := hform
    rel_induced := hind }⟩

/-- Conjuncts 12 and 13 of the virtual cycle statement: relative exterior products of implicit
atlases exist and are associative. -/
theorem proved :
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
    RelativeExteriorProductAssocStatement A B C P S Q Q' hA hB hC hP hS hQ hQ' T₁ T₂ T₃ T₄ w) := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ _ _ _ _ ι κ _ _ d e _ _ A B R _ hA hB
    obtain ⟨hex, hsplit⟩ := Deform.proved A B
    obtain ⟨P, hP, hdata⟩ := hex R hA hB
    have hdeform : ProductDeformStatement A B P := by
      obtain ⟨_, hbd, chart, hc⟩ := hdata
      obtain ⟨_, _, hom, _, hsupp, hbdry, hmap, hact⟩ := hsplit P chart hbd hc
      exact ⟨hom, hsupp, hbdry, hmap, hact⟩
    obtain ⟨T⟩ := relativeExteriorProduct_nonempty A B R hA hB P hP hdata
    exact ⟨P, hP, hdata, hdeform, T, T.rel_induced, Sheaf.proved A B R hA hB P hP T⟩
  · intro X Y Z _ _ _ _ _ _ _ _ _ ι κ μ _ _ _ _ _ _ d e f A B C R _ hA hB hC P S Q Q'
      dP dS dQ dQ' hP hS hQ hQ'
    obtain ⟨T₁⟩ := relativeExteriorProduct_nonempty A B R hA hB P hP dP
    obtain ⟨T₂⟩ := relativeExteriorProduct_nonempty P C R hP hC Q hQ dQ
    obtain ⟨T₃⟩ := relativeExteriorProduct_nonempty B C R hB hC S hS dS
    obtain ⟨T₄⟩ := relativeExteriorProduct_nonempty A S R hA hS Q' hQ' dQ'
    obtain ⟨w, hw⟩ := Assoc.proved A B C R hA hB hC P S Q Q' hP hS hQ hQ' T₁ T₂ T₃ T₄
    exact ⟨T₁, T₂, T₃, T₄, w, hw⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product
