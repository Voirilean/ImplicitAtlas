import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeImage
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeForget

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


def point (p : C.T) : PointedClasses g n := Quotient.mk _
  (⟨C.obj (C.proj p), (⟨p,rfl⟩ : C.F.fibre (C.proj p))⟩ : UniversalCurve (markedRelation g n))

theorem forget_grown (h : stableRange g n) (hρ : C.ρ < 1)
    (p : C.T) (hp : p ∈ patch C e) (hs : (C.obj (C.proj p)).val.curve.nodes = ∅)
    (w : (grown C e hρ).B)
    (hu : ((grown C e hρ).t w).val = (C.t (C.proj p)).val)
    (hw : (grown C e hρ).σ w = split C e p) :
    forgetLast h (DMcoarsePoint _ ((grown C e hρ).obj w)) = point C p := by
  let D := grown C e hρ
  have hσ := fun i => nonzero C i _ hs
  have hτ : ∀ j, D.σ w j ≠ 0 := by rw [show D.σ w = _ from hw];exact split_nonzero C e p hp hs
  have he : C.σ (C.proj p) e = D.σ w e.castSucc * D.σ w (Fin.last C.δ) := by
    rw [show D.σ w = _ from hw,split_edge,split_last,product C e hp]
  have ho : ∀ i : Fin C.δ, i ≠ e → D.σ w i.castSucc = C.σ (C.proj p) i := by
    rw [show D.σ w = _ from hw]
    exact split_old C e p
  obtain ⟨Φ,hm,hx⟩ := match_marked C e (C.proj p) (D.t w) (D.Q w) hσ hτ hρ
    (D.hσ w) hu he ho
  refine forget_induced C D (C.proj p) w hσ hτ Φ h hm ⟨p,rfl⟩ ?_
  have ha : D.σ w e.castSucc = fst C e p := by rw [show D.σ w = _ from hw,split_edge]
  exact (congrArg (C.ν (C.proj p)) hx).trans
    ((congrArg (fun z => C.ν (C.proj p) ((C.Q (C.proj p)).h ⟨e,hσ e⟩ z)) ha).trans
      (image_neck C e p hp (hσ e)))


end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

