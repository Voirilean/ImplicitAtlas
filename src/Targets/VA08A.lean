import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore

/-! # Card VA08A target: Pardon Def. 6.3.1–2 (product atlas, Koszul orientation lines, relative exterior product). -/

noncomputable section
namespace ImplicitAtlas.Full.VA

example {S T : Type} (B : Set S) (C : Set T) : productBoundary B C = {p | p.1 ∈ B ∨ p.2 ∈ C} := rfl

example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (K : KSet X) (L : KSet Y) :
    (productSupport K L).val = K.val ×ˢ L.val := rfl

example {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
    (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (I : Finset ι) (J : Finset κ) :
    productRegular A B I J = A.charts.reg I ×ˢ B.charts.reg J := rfl

example {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {d e : ℤ}
    (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (R : Type)
    [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R) :
    Prop := RelativeExteriorProductStatement A B P hA hB hP

end ImplicitAtlas.Full.VA
end