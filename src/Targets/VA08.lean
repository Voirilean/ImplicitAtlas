import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Specs.Full.VA.AtlasProduct

noncomputable section
namespace ImplicitAtlas.Full.VA

example {S T : Type} (B : Set S) (C : Set T) :
    productBoundary B C = {p | p.1 ∈ B ∨ p.2 ∈ C} := rfl
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (K : KSet X) (L : KSet Y) : (productSupport K L).val = K.val ×ˢ L.val := rfl
example {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
    (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (I : Finset ι) (J : Finset κ) :
    productRegular A B I J = A.charts.reg I ×ˢ B.charts.reg J := rfl

end ImplicitAtlas.Full.VA
end
