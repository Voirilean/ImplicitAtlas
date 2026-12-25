import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Seam.Basic

/-! Pardon, arXiv:1309.2370, C.1.6 and C.4.1: a smooth periodic frame of the tangent bundle of a
symplectic target along a smooth loop. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped Manifold ContDiff Topology

theorem floerLoopFrame : ∀ (T : FloerTarget) (γ : FloerTime → T.M),
    ContMDiff 𝓘(ℝ, ℝ) T.I ∞ (fun t : ℝ => γ (t : FloerTime)) →
    ∃ (n : ℕ) (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (γ t)),
      letI := T.σ.manifold
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
        (fun z : ℝ × (Fin n → ℝ) =>
          (⟨γ (z.1 : FloerTime), frame (z.1 : FloerTime) z.2⟩ : TangentBundle T.I T.M)) := by
  intro T γ hγ
  obtain ⟨n, ⟨A⟩⟩ := orientedLocalFrames T γ hγ
  obtain ⟨F⟩ := orientedIntervalFrame T γ n A
  exact ⟨n, closeOrientedIntervalFrame T γ n A F⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
end
