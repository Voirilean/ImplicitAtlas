import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeNeck
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoordinatePunctures

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)


open Punctures Metric

theorem smooth_iff (b : C.B) :
    (C.obj b).val.curve.nodes = ∅ ↔ ∀ j, C.σ b j ≠ 0 := by
  refine ⟨fun h j => nonzero C j b h,fun h => Set.Subset.antisymm ?_ (empty_subset _)⟩
  rintro x ⟨u,v,hne,hu,hv⟩
  have he : C.ν b u = C.ν b v := congrArg Subtype.val (hu.trans hv.symm)
  rcases C.ν_eq b he with he'|⟨j,_,hj,_⟩
  · exact False.elim (hne he')
  exact False.elim (h j hj)

theorem collar (U : Set C.B) (hu : U ∈ 𝓝 C.b0) :
    ∃ V ∈ 𝓝 C.b0, V ⊆ U ∧ IsPreconnected (V ∩ {b | (C.obj b).val.curve.nodes = ∅}) := by
  have hv : (Subtype.val '' U) ∈ 𝓝 (C.ΛB 0) :=
    C.B.isOpen.isOpenMap_subtype_val.image_mem_nhds hu
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (C.ΛB.continuous.continuousAt hv)
  let V : Set C.B := {b | C.ΛB.symm b.val ∈ ball 0 r}
  have hV : V ∈ 𝓝 C.b0 := by
    have hh := (C.ΛB.symm.continuous.comp continuous_subtype_val).continuousAt
      (x := C.b0)
    apply hh
    change ball (0 : Coord C.m C.δ) r ∈ 𝓝 (C.ΛB.symm (C.ΛB 0))
    rw [C.ΛB.symm_apply_apply]
    exact ball_mem_nhds _ hr
  have hVU : V ⊆ U := by
    intro b hb
    obtain ⟨c,hc,he⟩ := hsub hb
    change c.val = C.ΛB (C.ΛB.symm b.val) at he
    rw [C.ΛB.apply_symm_apply] at he
    exact (Subtype.ext he : c = b) ▸ hc
  refine ⟨V,hV,hVU,?_⟩
  let Z := {y : Coord C.m C.δ | y ∈ ball 0 r ∧ ∀ i, y.2 i ≠ 0}
  have hh : Subtype.val '' (V ∩ {b | (C.obj b).val.curve.nodes = ∅}) = C.ΛB '' Z := by
    ext y
    constructor
    · rintro ⟨b,⟨hb,hs⟩,rfl⟩
      exact ⟨_,⟨hb,(smooth_iff C b).mp hs⟩,C.ΛB.apply_symm_apply _⟩
    rintro ⟨w,⟨hw,hs⟩,rfl⟩
    obtain ⟨b,_,he⟩ := hsub hw
    have hwb : C.ΛB.symm b.val = w := C.ΛB.symm_apply_eq.mpr he
    refine ⟨b,⟨?_,(smooth_iff C b).mpr ?_⟩,he⟩
    · change C.ΛB.symm b.val ∈ ball 0 r
      rw [hwb]
      exact hw
    change ∀ j, (C.ΛB.symm b.val).2 j ≠ 0
    rw [hwb]
    exact hs
  have hconn : IsPreconnected (Subtype.val '' (V ∩ {b | (C.obj b).val.curve.nodes = ∅})) := by
    rw [hh]
    exact (Punctures.connected hr).image _ C.ΛB.continuous.continuousOn
  have hp := hconn.preimage_of_isOpenMap Subtype.val_injective
    C.B.isOpen.isOpenMap_subtype_val (Set.image_subset_range _ _)
  have hsub' : Function.Injective (Subtype.val : C.B → BaseModel g n) := Subtype.val_injective
  rw [← Set.preimage_image_eq (V ∩ {b | (C.obj b).val.curve.nodes = ∅}) hsub']
  exact hp


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

