import ImplicitAtlas.Specs.Full.FA.AugCornerStepChainComparisonParts
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerChainRepresentative.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerChainComparison.Independence

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section
namespace Probe

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000

/-- The locked `SliceFaceComparisonStatement` implies the already-invalidated
`DistinguishedFaceRepresentativeStatement`, using the completed `UpperSliceRepresentativeStatement`
(Pardon §4.3) to supply an evaluated upper representative. -/
theorem cmp_implies_face_rep
    (hcmp : SliceFaceComparisonStatement) :
    DistinguishedFaceRepresentativeStatement := by
  intro c t s0 s1 u hlt hcodim hs1 hs0 p hx_lt u1 u0 σ hσ W1 W0 hdecomp
    I y0 p0 p1 hM0 a0 W0' hW0' hW0π w v ζ0 hζ0 _hExists
  obtain ⟨ζ1, hζ1⟩ :=
    ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerChainRepresentative.proved
      c t s0 s1 u hlt hs1 hs0 p hx_lt u1 W1 I y0 p1 w v
  refine ⟨ζ1, hζ1, ?_⟩
  exact hcmp c t s0 s1 u hlt hcodim hs1 hs0 p hx_lt u1 u0 σ hσ W1 W0 hdecomp
    I y0 p0 p1 hM0 a0 W0' hW0' hW0π w v ζ0 hζ0 ζ1 hζ1

end Probe
