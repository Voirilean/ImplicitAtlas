import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Path.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Local.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Global.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Deriv.Basic

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp


theorem floerTubeOfFrame :
    ∀ (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
      (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)),
    SmoothFrame T p n frame → Nonempty (FloerTube p) := by
  intro T p n frame hframe
  obtain ⟨A⟩ := tubePathOfFrame T p n frame hframe
  obtain ⟨B⟩ := tubeInverseOfLocal T p n frame A (tubeLocalOfPath T p n frame A)
  exact ⟨{
    n := n
    frame := frame
    smoothFrame := hframe
    dom := fun _ => Metric.ball 0 B.radius
    image := B.image
    exp := A.exp
    log := B.log
    openDom := Metric.isOpen_ball.preimage continuous_snd
    openImage := B.openImage
    zero := fun _ => Metric.mem_ball_self B.radius_pos
    center := A.center
    exp_log := B.exp_log
    log_exp := B.log_exp
    smoothExp := B.smoothExp
    smoothLog := B.smoothLog
    derivative := tubeLogDerivative T p n frame A B }⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp

