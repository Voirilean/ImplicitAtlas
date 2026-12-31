import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Basic

/-!
# Reduction of `XT3_GW_REG_SLICE` (`SliceComparison`)

Reduces Pardon B.1.9 (`SliceComparison`) to four independent flat obligations:
1. `StabilizerExists` (`XT3_GW_REG_SLICE_STAB`): minimal transverse stabilizing divisor;
2. `SliceBuild` (`XT3_GW_REG_SLICE_BUILD`): curve patch, relabellings, and assembled perturbation;
3. `SliceRegular` (`XT3_GW_REG_SLICE_REG`): moving intersections and `Slice.RegularWith`;
4. `SliceHomeo` (`XT3_GW_REG_SLICE_COMP`): local homeomorphism `Slice.Comparison`.
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SliceComparisonStages

theorem proved : SliceComparison := by
  intro E X _ _ _ _ M atlas J β D g n hD hatlas Idx _ data hChart c hc τ hτ hT2 A B hAB hs x hx hregA
  let a : StableThickened J β (FinFam data B) := x.out
  have ha : a.classOf = x := Quotient.out_eq x
  have hx' : a.classOf ∈ zeroLocus data β A B := ha.symm ▸ hx
  have hregA' : forget hs a.classOf hx' ∈ locus J β (FinFam data A) := by
    have heq : forget hs a.classOf hx' = forget hs x hx := by
      simp only [ha]
    rwa [heq]
  obtain ⟨stab⟩ := Stab.Basic.proved M atlas J β D g n hD hatlas Idx data B a
  obtain ⟨S, hAsm⟩ := Build.Basic.proved M atlas J β D g n hD hatlas Idx data B a stab
  have hReg := Reg.Basic.proved M atlas J β D g n hD hatlas Idx data hChart A B hAB hs a hx' hregA' S hAsm
  have hComp := Comp.Basic.proved M atlas J β D g n hD hatlas Idx data hChart c hc τ hτ hT2 A B hAB hs a hx' hregA' S hAsm hReg
  refine ⟨a, ha, S, hAsm, hReg, ?_⟩
  rwa [ha] at hComp

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Basic
