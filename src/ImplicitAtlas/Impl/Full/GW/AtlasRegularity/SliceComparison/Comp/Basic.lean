import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages
import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Center.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Basic

/-!
# Proof-Carrying Reduction for `XT3_GW_REG_SLICE_COMP`

Assembles the local homeomorphism `S.Comparison (τ B) a.classOf` from four independent stages:
1. `SliceHomeoCenter`: `S.center.IsModuliPoint S.input` and center matching;
2. `SliceHomeoFwd`: continuous forward map `fwd` on an open neighborhood `U` of the center;
3. `SliceHomeoBwd`: continuous local inverse `bwd` on an open neighborhood `V` of `a.classOf`;
4. `SliceHomeoInj`: local left-injectivity and global right-uniqueness of `S.Same`.
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Basic

private lemma isOpen_inter_preimage_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] {f : α → β} {s : Set α} {t : Set β}
    (hf : ContinuousOn f s) (hs : IsOpen s) (ht : IsOpen t) : IsOpen (s ∩ f ⁻¹' t) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hcont : ContinuousAt f x := (hf x hx.1).continuousAt (hs.mem_nhds hx.1)
  exact Filter.inter_mem (hs.mem_nhds hx.1) (hcont.preimage_mem_nhds (ht.mem_nhds hx.2))

theorem proved : ImplicitAtlas.Full.GW.SliceComparisonStages.SliceHomeo := by
  intro E X _ _ _ _ M atlas J β D g n hD hatlas Idx _ data
    hChart c hc τ hTop hT2 A B hAB hs a hx hregA S hAssem hReg
  letI := τ B
  have hCenter :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Center.Basic.proved
      M atlas J β D g n hD hatlas Idx data hChart c hc τ hTop hT2 A B hAB hs a hx hregA S hAssem hReg
  have hFwd :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Basic.proved
      M atlas J β D g n hD hatlas Idx data hChart c hc τ hTop hT2 A B hAB hs a hx hregA S hAssem hReg
  have hBwd :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Basic.proved
      M atlas J β D g n hD hatlas Idx data hChart c hc τ hTop hT2 A B hAB hs a hx hregA S hAssem hReg
  have hInj :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Basic.proved
      M atlas J β D g n hD hatlas Idx data hChart c hc τ hTop hT2 A B hAB hs a hx hregA S hAssem hReg
  obtain ⟨h, _⟩ := hCenter
  obtain ⟨U, hU_open, hz₀U, fwd, hfwd_cont, hfwd_0, hfwd_same⟩ := hFwd h
  obtain ⟨V, hV_open, hx₀V, bwd, hbwd_cont, hbwd_0, hbwd_same⟩ := hBwd h
  obtain ⟨⟨W, hW_open, hz₀W, hleft⟩, hright⟩ := hInj h
  let z₀ : S.Solutions := ⟨S.center, h⟩
  let U₁ : Set S.Solutions := U ∩ W
  have hU₁_open : IsOpen U₁ := hU_open.inter hW_open
  have hz₀U₁ : z₀ ∈ U₁ := ⟨hz₀U, hz₀W⟩
  let V₀ : Set (ThickenedMapSpace J β (FinFam data B)) := V ∩ bwd ⁻¹' U₁
  have hV₀_open : IsOpen V₀ := isOpen_inter_preimage_of_continuousOn hbwd_cont hV_open hU₁_open
  have hx₀V₀ : a.classOf ∈ V₀ := ⟨hx₀V, by simpa [z₀, hbwd_0] using hz₀U₁⟩
  let U₀ : Set S.Solutions := U₁ ∩ fwd ⁻¹' V₀
  have hU₀_open : IsOpen U₀ :=
    isOpen_inter_preimage_of_continuousOn (hfwd_cont.mono Set.inter_subset_left) hU₁_open hV₀_open
  have hz₀U₀ : z₀ ∈ U₀ := ⟨hz₀U₁, by simpa [z₀, hfwd_0] using hx₀V₀⟩
  have hfwd_bwd : ∀ y ∈ V₀, fwd (bwd y) = y := by
    intro y hy
    exact hright (bwd y) (fwd (bwd y)) y (hfwd_same (bwd y) hy.2.1) (hbwd_same y hy.1)
  have hbwd_fwd : ∀ z ∈ U₀, bwd (fwd z) = z := by
    intro z hz
    exact hleft (bwd (fwd z)) hz.2.2.2 z hz.1.2 (fwd z)
      (hbwd_same (fwd z) hz.2.1) (hfwd_same z hz.1.1)
  refine ⟨h, U₀, V₀, hU₀_open, hV₀_open, hz₀U₀, ?_, ?_, ?_⟩
  · refine
      { toFun := fun z => ⟨fwd z.val, z.property.2⟩
        invFun := fun y => ⟨bwd y.val, ⟨y.property.2, by
          show fwd (bwd y.val) ∈ V₀
          rw [hfwd_bwd y.val y.property]
          exact y.property⟩⟩
        left_inv := fun z => Subtype.ext (hbwd_fwd z.val z.property)
        right_inv := fun y => Subtype.ext (hfwd_bwd y.val y.property)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact hfwd_cont.comp_continuous continuous_subtype_val (fun z => z.property.1.1)
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact hbwd_cont.comp_continuous continuous_subtype_val (fun y => y.property.1) }
  · exact hfwd_0
  · intro z
    exact hfwd_same z.val z.property.1.1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Basic
