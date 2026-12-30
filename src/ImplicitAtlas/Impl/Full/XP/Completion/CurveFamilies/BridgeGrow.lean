import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeMarks
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Extract

/-! A concrete family with the added bridge. The deformation points and all
old radii are unchanged. There is exactly one additional smoothing coordinate. -/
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

def newPlumb : Plumb (plus C.S) (ends C e) C.ρ :=
  Classical.choice (exists_plumb (plus C.S) (ends C e) C.ρ C.H.pos
    (discs C e hρ).cap (discs C e hρ).disj)

def grown : Cfg g (n+1) ((link C e).object C.hgn) where
  m := C.m
  δ := C.δ + 1
  S := plus C.S
  br := ends C e
  node := nodes C e
  ρ := C.ρ
  H := discs C e hρ
  G := newPlumb C e hρ
  q := marked C
  hgn := by have h := C.hgn;unfold stableRange at h ⊢;omega
  dim := by
    have h := C.hgn
    have he := C.dim
    unfold stableRange at h
    omega
  ne := ⟨Sum.inr s2⟩
  node_inj := nodes_inj C e
  br_inj := ends_inj C e
  br_ν := pair C e
  branch := cover C e
  q_ν := mark_eq C e
  q_O := mark_out C
  q_disc := mark_free C e hρ

theorem grown_centre :
    Nonempty (MarkedCurve.Iso ((grown C e hρ).data.obj (grown C e hρ).b0).val
      ((link C e).object C.hgn).val) :=
  ⟨(grown C e hρ).iso0⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

