import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import VirtualFundamentalClass.Specs.NeighborhoodLimit
import ImplicitAtlas.Specs.Full.SA.SteenrodChains
import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {B : Type} [TopologicalSpace B]
example (d : ℕ) (S : Set B) (z : SteenrodH ℚ ↥S (d : ℤ)) (v : VFC.LocalClass d S) :
    IsWindowShadow d S z v ↔
      ∀ (W : VFC.Windows S) (K : Set B) (h : FinitePolyhedron ↥K) (i : S ⊆ K) (j : K ⊆ W.val),
        v.val W = VFC.push d (VFC.incl j)
          (polyhedralImage ↥K h d (steenrodPush ℚ (d : ℤ) (VFC.incl i) z)) := Iff.rfl

end ImplicitAtlas.Full.SA
end
