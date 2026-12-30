import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeSmooth
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Orbits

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


theorem point_val (b : C.B) (x : C.F.fibre b) :
    point C x.val = Quotient.mk _ (⟨C.obj b,x⟩ : UniversalCurve (markedRelation g n)) := by
  rcases x with ⟨p,hp⟩
  change C.proj p = b at hp
  subst b
  rfl

theorem point_central :
    point C (origin C e).val =
      Quotient.mk _ (⟨Γ,C.node e⟩ : UniversalCurve (markedRelation g n)) := by
  rw [point_val]
  exact Quotient.sound ⟨C.iso0.hom,⟨C.iso0,rfl⟩,C.iso0.hom_mark,origin_node C e⟩

theorem forget_centre (h : stableRange g n) (hρ : C.ρ < 1) :
    forgetLast h (DMcoarsePoint _ ((grown C e hρ).obj (grown C e hρ).b0)) =
      point C (origin C e).val := by
  have he := (DMcoarsePoint_eq _ ((grown C e hρ).obj (grown C e hρ).b0)
    ((link C e).object C.hgn)).mpr (markedIso_iff_nonemptyIso.mpr (grown_centre C e hρ))
  rw [he,forgetLast_apply h _ ((link C e).stabilization C.hgn),point_central]
  have hh : (link C e).proj ((link C e).marks (Fin.last n)) = C.node e := by
    rw [(link C e).marks_last]
    rfl
  exact congrArg (fun t => (Quotient.mk _
    (⟨Γ,t⟩ : UniversalCurve (markedRelation g n)) : PointedClasses g n)) hh


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

