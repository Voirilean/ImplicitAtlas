import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Seam.Basic

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
theorem verify_PR_ANALYSIS_EL2_FLA_TUBE_FRAME_SEAM :
  ∀ (T : FloerTarget) (γ : FloerTime → T.M) (n : ℕ)
      (A : OrientedLoopAtlas T γ n) (F : OrientedIntervalFrame A),
      ∃ frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ t),
        letI := T.σ.manifold
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
          (fun z : ℝ × (Fin n → ℝ) =>
            (⟨γ (z.1 : FloerTime), frame (z.1 : FloerTime) z.2⟩ : TangentBundle T.I T.M)) := closeOrientedIntervalFrame
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
end
