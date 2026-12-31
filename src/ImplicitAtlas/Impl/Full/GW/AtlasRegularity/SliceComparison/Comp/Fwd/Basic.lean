import ImplicitAtlas.Specs.Full.GW.SliceFwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Cont
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Basic

/-!
# Flat reduction of `XT3_GW_REG_SLICE_COMP_FWD` (`SliceHomeoFwd`)

Combines the two independent sub-obligations:
1. `SliceFwdIncidence` (`XT3_GW_REG_SLICE_COMP_FWD_INC`): exact transverse incidence near
   `S.center` for nonempty index families `B.Nonempty`;
2. `SliceFwdEmpty` (`XT3_GW_REG_SLICE_COMP_FWD_EMPTY`): the empty index family `B = ∅`.

For `B.Nonempty`, `Build.lean` constructs `StableThickened` on the open neighborhood where
`χ = 1`, each relabelling lies in `(S.lift i).domain`, and exact transverse incidence holds;
`Cont.lean` establishes `ContinuousOn fwd U` in `thickenedTopology gm`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Basic

open ImplicitAtlas.Full
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoStages
open ImplicitAtlas.Full.GW.SliceFwdStages
open DM Filter Set

theorem proved : SliceHomeoFwd := by
  intro E X _ _ _ _ M atlas J β D g n hD hatlas Idx _ data hCO c hc τ hτ hT2 A B hAB hs a hx hregA
    S hAss hReg h
  by_cases hB : B.Nonempty
  · haveI : Nonempty ↥B := hB.to_subtype
    letI := τ B
    obtain ⟨gm, hgm⟩ := (hτ B).1 inferInstance
    obtain ⟨U₁, hU₁_open, hcU₁, hU₁⟩ :=
      Inc.Basic.proved M atlas J β D g n hD hatlas Idx data hCO c hc τ hτ hT2 A B hAB hs a hx
        hregA S hAss hReg hB h
    obtain ⟨χ, hχ_near, _, hlam⟩ := hAss
    obtain ⟨Wχ, hWχ_sub, hWχ_open, hcWχ⟩ := mem_nhds_iff.mp hχ_near
    let proj_cfg : S.Solutions → S.P.B × (Fin (∑ i : ↥B, (FinFam data B i).r) → S.P.T) :=
      fun t => (t.val.base, fun j => (t.val.pts j).val)
    have hproj_cont : Continuous proj_cfg :=
      ((AN.GWTuple.continuous_base S.input).comp continuous_subtype_val).prod_mk
        ((AN.GWTuple.continuous_pts S.input).comp continuous_subtype_val)
    let U₂ : Set S.Solutions := proj_cfg ⁻¹' Wχ
    have hU₂_open : IsOpen U₂ := hWχ_open.preimage hproj_cont
    have hcU₂ : (⟨S.center, h⟩ : S.Solutions) ∈ U₂ := hcWχ
    let proj_i (i : ↥B) : S.Solutions → S.P.B × (Fin (FinFam data B i).r → S.P.T) :=
      fun t => (t.val.base, fun j => (t.val.pts (S.index ⟨i, j⟩)).val)
    have hproj_i_cont (i : ↥B) : Continuous (proj_i i) :=
      ((AN.GWTuple.continuous_base S.input).comp continuous_subtype_val).prod_mk
        (continuous_pi fun j =>
          (continuous_apply (S.index ⟨i, j⟩)).comp
            ((AN.GWTuple.continuous_pts S.input).comp continuous_subtype_val))
    let U₃ : Set S.Solutions := ⋂ i : ↥B, proj_i i ⁻¹' (S.lift i).domain
    have hU₃_open : IsOpen U₃ :=
      isOpen_iInter_of_finite fun i => (S.lift i).isOpen.preimage (hproj_i_cont i)
    have hcU₃ : (⟨S.center, h⟩ : S.Solutions) ∈ U₃ := by
      refine Set.mem_iInter.mpr fun i => ?_
      change (S.s, fun j => (S.center.pts (S.index ⟨i, j⟩)).val) ∈ (S.lift i).domain
      have hpts : (fun j => (S.center.pts (S.index ⟨i, j⟩)).val) =
          listPoints S.P S.s (fun j => S.iso.hom ((S.enumerate i).symm j).val) := by
        funext j
        dsimp only [Slice.center, listPoints]
        have hidx : S.index.symm (S.index ⟨i, j⟩) = ⟨i, j⟩ := S.index.symm_apply_apply _
        rw [hidx]
      rw [hpts]
      exact (S.central i).1
    let U : Set S.Solutions := U₁ ∩ (U₂ ∩ U₃)
    have hU_open : IsOpen U := hU₁_open.inter (hU₂_open.inter hU₃_open)
    have hcU : (⟨S.center, h⟩ : S.Solutions) ∈ U := ⟨hcU₁, hcU₂, hcU₃⟩
    open Classical in
    let fwd : S.Solutions → ThickenedMapSpace J β (FinFam data B) := fun t =>
      if ht : t ∈ U then
        (buildThickened S hlam t (hWχ_sub ht.2.1)
          (fun i => Set.mem_iInter.mp ht.2.2 i)
          (fun i => (hU₁ t ht.1 i).1)
          (fun i => (hU₁ t ht.1 i).2.1)
          (fun i => (hU₁ t ht.1 i).2.2)).classOf
      else a.classOf
    have hsame : ∀ t ∈ U, S.Same t (fwd t) := by
      intro t ht
      change S.Same t (if ht' : t ∈ U then _ else a.classOf)
      rw [dif_pos ht]
      exact buildThickened_same S hlam t (hWχ_sub ht.2.1)
        (fun i => Set.mem_iInter.mp ht.2.2 i)
        (fun i => (hU₁ t ht.1 i).1)
        (fun i => (hU₁ t ht.1 i).2.1)
        (fun i => (hU₁ t ht.1 i).2.2)
    have hcenter : fwd ⟨S.center, h⟩ = a.classOf := by
      change (if ht' : (⟨S.center, h⟩ : S.Solutions) ∈ U then _ else a.classOf) = a.classOf
      rw [dif_pos hcU]
      exact buildThickened_center S hlam h (hWχ_sub hcU.2.1)
        (fun i => Set.mem_iInter.mp hcU.2.2 i)
        (fun i => (hU₁ _ hcU.1 i).1)
        (fun i => (hU₁ _ hcU.1 i).2.1)
        (fun i => (hU₁ _ hcU.1 i).2.2)
    have hcont : ContinuousOn fwd U := by
      change @ContinuousOn _ _ _ (τ B) fwd U
      rw [hgm]
      exact continuousOn_fwd_of_same S gm hU_open fwd hsame
    exact ⟨U, hU_open, hcU, fwd, hcont, hcenter, hsame⟩
  · have hB_empty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    exact Empty.Basic.proved M atlas J β D g n hD hatlas Idx data hCO c hc τ hτ hT2 A B hAB hs
      a hx hregA S hAss hReg hB_empty h

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Basic
