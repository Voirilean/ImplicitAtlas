import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeSplit

/-! Lift the product formula to an actual local map into the enlarged base. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)

variable (hρ : C.ρ < 1)

def raw (p : C.T) : BaseModel g (n+1) :=
  (grown C e hρ).ΛB ((C.t (C.proj p)).val,split C e p)

theorem raw_zero : raw C e hρ (origin C e).val = (grown C e hρ).b0.val := by
  rw [raw,show C.proj (origin C e).val = C.b0 from (origin C e).property,C.t_b0,split_zero]
  rfl

theorem raw_cont : ContinuousAt (raw C e hρ) (origin C e).val := by
  have hc : Continuous (fun p : C.T => (C.t (C.proj p)).val) :=
    continuous_subtype_val.comp (C.contMDiff_t.continuous.comp C.hol_proj.continuous)
  exact (grown C e hρ).ΛB.continuous.continuousAt.comp
    (hc.continuousAt.prod (split_cont C e))

open Classical in
def enlarged (p : C.T) : (grown C e hρ).B :=
  if hp : raw C e hρ p ∈ (grown C e hρ).B then ⟨raw C e hρ p,hp⟩ else (grown C e hρ).b0

theorem raw_in : raw C e hρ (origin C e).val ∈ (grown C e hρ).B :=
  (raw_zero C e hρ).symm ▸ (grown C e hρ).b0.property

theorem enlarged_zero : enlarged C e hρ (origin C e).val = (grown C e hρ).b0 := by
  rw [enlarged,dif_pos (raw_in C e hρ)]
  exact Subtype.ext (raw_zero C e hρ)

theorem enlarged_near :
    ∀ᶠ p in 𝓝 (origin C e).val, (enlarged C e hρ p).val = raw C e hρ p := by
  filter_upwards [(raw_cont C e hρ) ((grown C e hρ).B.isOpen.mem_nhds (raw_in C e hρ))] with p hp
  rw [enlarged,dif_pos (show raw C e hρ p ∈ (grown C e hρ).B from hp)]

theorem enlarged_cont : ContinuousAt (enlarged C e hρ) (origin C e).val :=
  Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    ((raw_cont C e hρ).congr ((enlarged_near C e hρ).mono (fun _ h => h.symm)))

theorem enlarged_coords :
    ∀ᶠ p in 𝓝 (origin C e).val,
      ((grown C e hρ).t (enlarged C e hρ p)).val = (C.t (C.proj p)).val ∧
      (grown C e hρ).σ (enlarged C e hρ p) = split C e p := by
  filter_upwards [enlarged_near C e hρ] with p hp
  let D := grown C e hρ
  have he : D.ΛB.symm (enlarged C e hρ p).val = ((C.t (C.proj p)).val,split C e p) := by
    rw [hp]
    exact D.ΛB.symm_apply_apply _
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

