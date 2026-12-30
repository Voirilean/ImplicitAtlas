import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeCentre
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AnalyticBase

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
variable {g n : ℕ} {Γ : StableMarked g n} (C : Cfg g n Γ) (e : Fin C.δ)


theorem limit (h : stableRange g n) (hρ : C.ρ < 1)
    (l : Filter C.T) (hl : l ≤ 𝓝 (origin C e).val)
    (hs : ∀ᶠ p in l, (C.obj (C.proj p)).val.curve.nodes = ∅) :
    letI := WT.dmTopology g (n+1)
    Tendsto ((forgetLast h).symm ∘ point C) l
      (𝓝 ((forgetLast h).symm (point C (origin C e).val))) := by
  letI := WT.dmTopology g (n+1)
  let D := grown C e hρ
  have hc := (analytic_base D.hgn D.data).continuousAt.comp (enlarged_cont C e hρ)
  have he : (forgetLast h).symm (point C (origin C e).val) =
      DMcoarsePoint _ (D.obj (enlarged C e hρ (origin C e).val)) := by
    rw [enlarged_zero]
    exact (forgetLast h).symm_apply_eq.mpr (forget_centre C e h hρ).symm
  rw [he]
  apply (hc.tendsto.mono_left hl).congr'
  filter_upwards [hl ((C.open_b e).mem_nhds (origin_in C e)),hl (enlarged_coords C e hρ),hs]
    with p hp hw hp'
  exact ((forgetLast h).symm_apply_eq.mpr
    (forget_grown C e h hρ p hp hp' _ hw.1 hw.2).symm).symm


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

