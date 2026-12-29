import ImplicitAtlas.Specs.Full.FA.AugBoundaryProdSplit
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.Closed
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.Point
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Main

noncomputable section

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Reduction of `ProdResidueStatement` from the two child contracts and the merged
residue detection theorem `residuePoint` (XT3_FLOER_AUG_BDRY_STRATUM). -/
theorem proved : ProdResidueStatement := by
  intro c T A B d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs
  refine ImplicitAtlas.Full.FA.AugBoundaryStratum.residuePoint c T hT
    (⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), hs⟩ :
      {a : c.F.X.Strata T // a ≠ c.top T hT}) ?_ (κ₀ - SystemLift.eps T d.k.val • f) ?_ ?_
  · show (prodStratum c.F.X d (c.top A hA) (c.top B hB)).codim = 1
    rw [codim_prodStratum, c.codim_top A hA, c.codim_top B hB]
  · exact closed_proved c d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs
  · exact point_proved c d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs

end ImplicitAtlas.Full.FA.AugBoundaryProd
end
