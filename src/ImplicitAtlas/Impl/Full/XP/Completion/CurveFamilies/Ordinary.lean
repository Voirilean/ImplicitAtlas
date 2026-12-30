import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Density
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Induction

/-! Adding a last point. In testing the limits at old marked points and
nodes it suffices to take smooth source curves with a distinct extra mark.
The target needs only separation and a cover, not compactness. -/
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n : ℕ}

def ordinary (P : CurvePatch g n) : Set P.T :=
  {t | ∃ b : P.B, ∃ x : (P.obj b).val.curve.C, (P.realise b x).val = t ∧
    (P.obj b).val.curve.nodes = ∅ ∧ x ∉ range (P.obj b).val.mark}

theorem dense_ordinary (hg : stableRange g n) (P : CurvePatch g n)
    (hp : WT.HolomorphicPatch P) : Dense (ordinary P) := by
  apply dense_iff_inter_open.mpr
  intro U hu hU
  obtain ⟨b,⟨t,ht,he⟩,hb⟩ := dense_iff_inter_open.mp (dense_smooth (P.toData hp) hg) _
    (patch_open P U hu) (hU.image _)
  let Γ := (P.obj b).val.curve
  let f : Γ.N → P.T := fun z => (P.realise b (Γ.ν z)).val
  have hc : Continuous f := continuous_subtype_val.comp
    ((P.realise b).continuous.comp Γ.isQuotientMap.continuous)
  have hne : (f ⁻¹' U).Nonempty := by
    obtain ⟨z,hz⟩ := Γ.ν_surjective ((P.realise b).symm ⟨t,he⟩)
    refine ⟨z, ?_⟩
    change (P.realise b (Γ.ν z)).val ∈ U
    rw [hz,Homeomorph.apply_symm_apply]
    exact ht
  have hd := dense_compl_finite (ChoiceForget.Dense.markPreimage_finite (P.obj b).val)
  obtain ⟨z,hz,hm⟩ := dense_iff_inter_open.mp hd _ (hu.preimage hc) hne
  exact ⟨f z,hz,b,Γ.ν z,rfl,hb,hm⟩

theorem coarse_closed_neighbourhood (hg : stableRange g n)
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    letI := WT.dmTopology g n
    ∀ x : StableClasses g n, ∀ V ∈ 𝓝 x, ∃ W ∈ 𝓝 x, IsClosed W ∧ W ⊆ V := by
  letI := WT.dmTopology g n
  haveI := Separation.coarse_t2 hg hc
  intro x V hv
  obtain ⟨P,hp,b,rfl⟩ := hc x
  letI := P.geom.base_hausdorff
  haveI := ChartedSpace.locallyCompactSpace (BaseModel g n) P.B
  obtain ⟨K,hK,hKb⟩ := exists_compact_mem_nhds b
  have ht := continuous_dmTopology_base g n P hp.1
  have hV : P.base ⁻¹' V ∈ 𝓝 b := ht.continuousAt hv
  obtain ⟨W, hw, hc', hs⟩ := exists_mem_nhds_isClosed_subset hV
  exact ⟨P.base '' (K ∩ W), (versalBase_isOpenMap g n P hp).image_mem_nhds (inter_mem hKb hw),
    ((hK.inter_right hc').image ht).isClosed, image_subset_iff.mpr (fun _ h => hs h.2)⟩

theorem continuous_of_within_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hc : ∀ y : Y, ∀ V ∈ 𝓝 y, ∃ W ∈ 𝓝 y, IsClosed W ∧ W ⊆ V)
    {S : Set X} (hd : Dense S) {f : X → Y} (h : ∀ x, ContinuousWithinAt f S x) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x V hV
  obtain ⟨W,hW,hw,hWV⟩ := hc _ V hV
  have hf : f ⁻¹' W ∈ 𝓝[S] x := h x hW
  obtain ⟨U,hu,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hf
  obtain ⟨A,hA,ha,hxA⟩ := mem_nhds_iff.mp hu
  change f ⁻¹' V ∈ 𝓝 x
  refine mem_of_superset (ha.mem_nhds hxA) ?_
  intro y hy
  apply hWV
  by_contra he
  have h' : f ⁻¹' Wᶜ ∈ 𝓝[S] y := h y (hw.isOpen_compl.mem_nhds he)
  haveI : (𝓝[S] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd y)
  have h'' : f ⁻¹' W ∈ 𝓝[S] y :=
    mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (ha.mem_nhds hy))
      self_mem_nhdsWithin) (fun z hz => hU ⟨hA hz.1,hz.2⟩)
  obtain ⟨z,hz,hz'⟩ := Filter.nonempty_of_mem (inter_mem h' h'')
  exact hz hz'

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
