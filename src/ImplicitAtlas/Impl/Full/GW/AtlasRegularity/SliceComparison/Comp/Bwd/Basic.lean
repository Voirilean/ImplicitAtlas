import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages
import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Basic

/-!
# Reduction of `XT3_GW_REG_SLICE_COMP_BWD` (`SliceHomeoBwd`)

Combines the local `C¹` elliptic stability lemma (`PerturbedC1Close`) with the
two disjoint index-set cases (`Nonempty ↥B` via `thickenedTopology` and
`IsEmpty ↥B` via `PresentsGromov`).
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoStages ImplicitAtlas.Full.GW.SliceHomeoBwdStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Basic

theorem proved : SliceHomeoBwd := by
  intro E X _ _ _ _ M atlas J β D g n hD hHol Idx _ data hChart c hc τ hτ hT2
    A B hAB hs a hx hreg S hAss hReg hCenter
  have hEll : PerturbedC1Close :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Basic.proved
  by_cases hB : Nonempty ↥B
  · exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Basic.proved
      hEll M atlas J β D g n hD hHol Idx data hChart c hc τ hτ hT2
      A B hAB hs a hx hreg S hAss hReg hB hCenter
  · exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Basic.proved
      hEll M atlas J β D g n hD hHol Idx data hChart c hc τ hτ hT2
      A B hAB hs a hx hreg S hAss hReg (not_nonempty_iff.mp hB) hCenter

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Basic
end
