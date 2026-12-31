import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Stability
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Continuity

/-!
# Proof of `XT3_GW_REG_SLICE_COMP_FWD_EMPTY` (`SliceFwdStages.SliceFwdEmpty`)

Combines the open stability neighborhood (`exists_open_stable`), the empty-family slice
solution construction (`buildEmpty`, `buildEmpty_same`, `buildEmpty_center`), and Gromov
continuity (`continuousOn_empty_fwd`) to prove `ImplicitAtlas.Full.GW.SliceFwdStages.SliceFwdEmpty`.
-/

noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Basic

theorem proved : ImplicitAtlas.Full.GW.SliceFwdStages.SliceFwdEmpty := by
  classical
  intro E X _ _ _ _ M atlas J β D g n hD hatlas Idx _ data _ _ _ τ hτ _ A B _ _ a _ _ S hAss _ hB h
  haveI hempty : IsEmpty ↥B := ⟨fun x => by rw [hB] at x; exact Finset.not_mem_empty x.1 x.2⟩
  have hP_hol : WT.HolomorphicPatch S.P := by
    obtain ⟨x, hx⟩ := S.fromAtlas
    rw [hx]
    exact hatlas g (n + S.stab.ℓ) S.stab.range_ok x
  obtain ⟨U, hU_open, hU_mem, hstab⟩ := exists_open_stable S hAss hP_hol h
  let fwd : S.Solutions → ThickenedMapSpace J β (FinFam data B) := fun z =>
    if hz : z ∈ U then (buildEmpty S hAss z (hstab z hz)).classOf else a.classOf
  have hfwd_eq : ∀ z (hz : z ∈ U), fwd z = (buildEmpty S hAss z (hstab z hz)).classOf :=
    fun z hz => dif_pos hz
  refine ⟨U, hU_open, hU_mem, fwd, ?_, ?_, ?_⟩
  · exact continuousOn_empty_fwd S hD hAss hP_hol ((hτ B).2 hempty) hU_open hstab fwd hfwd_eq
  · rw [hfwd_eq ⟨S.center, h⟩ hU_mem]
    exact buildEmpty_center S hAss h (hstab ⟨S.center, h⟩ hU_mem)
  · intro z hz
    rw [hfwd_eq z hz]
    exact buildEmpty_same S hAss z (hstab z hz)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Basic
