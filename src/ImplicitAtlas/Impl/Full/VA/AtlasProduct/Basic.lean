import Mathlib
import ImplicitAtlas.Specs.Full.VA.AtlasProduct

/-!
# Definitional lemmas for Pardon Def. 6.3.1–2 (card VA08)

The three definitions locked by the target of VA08 are transparent; this module records
their unfolding lemmas and the basic set-membership reformulations.
-/

noncomputable section
namespace ImplicitAtlas.Full.VA

section Product

variable {S T X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Pardon Def. 6.3.1: the boundary of a product is the union of the two faces. -/
theorem productBoundary_eq (B : Set S) (C : Set T) :
    productBoundary B C = {p : S × T | p.1 ∈ B ∨ p.2 ∈ C} := rfl

/-- Pardon Def. 6.3.1: the support of a product of compactly supported data is the product set. -/
theorem productSupport_val_eq (K : KSet X) (L : KSet Y) :
    (productSupport K L).val = K.val ×ˢ L.val := rfl

/-- Pardon Def. 6.3.1: the regular locus of a product chart is the product of the regular loci. -/
theorem productRegular_eq {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (I : Finset ι) (J : Finset κ) :
    productRegular A B I J = A.charts.reg I ×ˢ B.charts.reg J := rfl

@[simp] theorem mem_productRegular {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e} {I : Finset ι} {J : Finset κ}
    {z : A.charts.space I × B.charts.space J} :
    z ∈ productRegular A B I J ↔ z.1 ∈ A.charts.reg I ∧ z.2 ∈ B.charts.reg J :=
  Iff.rfl

@[simp] theorem mem_productSupport_val {K : KSet X} {L : KSet Y} {z : X × Y} :
    z ∈ (productSupport K L).val ↔ z.1 ∈ K.val ∧ z.2 ∈ L.val :=
  Iff.rfl

end Product

end ImplicitAtlas.Full.VA
end
