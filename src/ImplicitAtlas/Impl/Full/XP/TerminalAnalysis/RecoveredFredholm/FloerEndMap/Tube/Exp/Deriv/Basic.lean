import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Global.Basic

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp



/-- The vertical derivative of the actual global log is the inverse of the
supplied frame. Differentiate the verified inverse law on the open ball. -/
theorem tubeLogDerivative :
    ∀ (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
      (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)),
    ∀ (A : TubePath T p n frame) (B : TubeInverse A), ∀ t v,
      mfderiv T.I 𝓘(ℝ, Fin n → ℝ) (B.log t) (p.loop t) (frame t v) = v := by
  intro T p n frame A B t v
  letI := T.σ.manifold
  have ht : ∃ r : ℝ, (r : FloerTime) = t := QuotientAddGroup.mk_surjective t
  obtain ⟨r,rfl⟩ := ht
  have h0 : (0 : Fin n → ℝ) ∈ Metric.ball 0 B.radius := Metric.mem_ball_self B.radius_pos
  have hcen : p.loop (r : FloerTime) ∈ B.image (r : FloerTime) := by
    have h := (B.log_exp (r : FloerTime) 0 h0).1
    rwa [A.center] at h
  have hjoint : ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun z : ℝ × T.M => B.log (z.1 : FloerTime) z.2) (r,p.loop (r : FloerTime)) :=
    B.smoothLog.contMDiffAt (B.openImage.mem_nhds hcen)
  have hlog : ContMDiffAt T.I 𝓘(ℝ, Fin n → ℝ) ∞ (B.log (r : FloerTime))
      (p.loop (r : FloerTime)) :=
    hjoint.comp _ (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hinv : (B.log (r : FloerTime) ∘ A.exp (r : FloerTime)) =ᶠ[𝓝 (0 : Fin n → ℝ)] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) B.radius_pos] with z hz
    exact (B.log_exp (r : FloerTime) z hz).2
  have hlog' : MDifferentiableAt T.I 𝓘(ℝ, Fin n → ℝ) (B.log (r : FloerTime))
      (A.exp (r : FloerTime) 0) := by
    rw [A.center]
    exact hlog.mdifferentiableAt (by norm_num)
  have hder := mfderiv_comp (0 : Fin n → ℝ) hlog' (A.vertical (r : FloerTime)).mdifferentiableAt
  rw [hinv.mfderiv_eq, mfderiv_id, A.center, (A.vertical (r : FloerTime)).mfderiv] at hder
  exact (DFunLike.congr_fun hder v).symm

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp
