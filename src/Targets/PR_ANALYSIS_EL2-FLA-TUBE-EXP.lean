import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLA_TUBE_EXP :
    ∀ (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
      (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)),
      (letI := T.σ.manifold
       ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
         (fun z : ℝ × (Fin n → ℝ) =>
           (⟨p.loop (z.1 : FloerTime), frame (z.1 : FloerTime) z.2⟩ : TangentBundle T.I T.M))) →
      Nonempty (FloerTube p) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.floerTubeOfFrame
