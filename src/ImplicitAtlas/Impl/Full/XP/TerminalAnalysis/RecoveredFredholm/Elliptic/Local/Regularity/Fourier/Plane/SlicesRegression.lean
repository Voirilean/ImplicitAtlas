import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Slices

noncomputable section
open MeasureTheory Filter Set Real
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

def badV (x : PlaneCoord) : ℝ := Real.exp (-(x 0)^2) + x 1

theorem badV_smooth (m : ℕ) : ContDiff ℝ m badV := by
  unfold badV
  have h0 : ContDiff ℝ m (fun x : PlaneCoord => x 0) := by
    change ContDiff ℝ m (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ)
    exact ContinuousLinearMap.contDiff _
  have h1 : ContDiff ℝ m (fun x : PlaneCoord => x 1) := by
    change ContDiff ℝ m (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)
    exact ContinuousLinearMap.contDiff _
  exact ((h0.pow 2).neg.exp).add h1

def badSlice (b : ℝ) : ℂ := fourier1D (fun a => (badV (planePt a b) : ℂ)) 0

theorem badSlice_value (b : ℝ) :
    badSlice b = ∫ a : ℝ, ((Real.exp (-a^2) + b : ℝ) : ℂ) := by
  simp [badSlice, fourier1D, badV, planePt_apply_zero, planePt_apply_one]

private theorem gauss_int : Integrable (fun a : ℝ => Real.exp (-a^2)) volume := by
  simpa using (integrable_exp_neg_mul_sq (b := 1) (by norm_num))

theorem badSlice_nonzero_at_zero : badSlice 0 ≠ 0 := by
  rw [badSlice_value]
  simp only [add_zero]
  let J : ℝ := ∫ a : ℝ, Real.exp (-a^2)
  have he : (∫ a : ℝ, (Real.exp (-a^2) : ℂ)) = (J : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm gauss_int
  rw [he, Complex.ofReal_ne_zero]
  have hJ : J = Real.sqrt Real.pi := by
    unfold J
    simpa using integral_gaussian 1
  rw [hJ]
  exact (Real.sqrt_pos.2 Real.pi_pos).ne'

theorem badSlice_zero_away {b : ℝ} (hb : b ≠ 0) : badSlice b = 0 := by
  rw [badSlice_value]
  apply integral_undef
  intro ha
  have h := ha.sub gauss_int.ofReal
  have hc : Integrable (fun _ : ℝ => (b : ℂ)) volume := h.congr (Eventually.of_forall fun a => by
    change ((Real.exp (-a^2)+b : ℝ) : ℂ) - (Real.exp (-a^2) : ℂ) = (b : ℂ)
    push_cast
    ring)
  rcases integrable_const_iff.mp hc with h0 | hf
  · exact hb (Complex.ofReal_eq_zero.mp h0)
  · letI := hf
    exact (measure_lt_top volume (univ : Set ℝ)).ne Real.volume_univ

/-- The exact previous smoothness clause is false even at order zero. -/
theorem old_slice_contDiff_false :
    ¬ (∀ {v : PlaneCoord → ℝ}, (∀ m : ℕ, ContDiff ℝ m v) → ∀ (m : ℕ) (c : ℝ),
      ContDiff ℝ m (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c)) := by
  intro h
  have hc : Continuous badSlice := (h badV_smooth 0 0).continuous
  have ht := hc.continuousAt (x := 0) |>.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hz : Tendsto (badSlice ∘ fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (nhds 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (badSlice_zero_away (by positivity : 1 / ((n : ℝ)+1) ≠ 0)).symm)
  exact badSlice_nonzero_at_zero (tendsto_nhds_unique ht hz)

/-- A nonzero smooth bump meets the repaired premise and all three slice conclusions. -/
theorem nonzero_bump_slices (c : ℝ) : ∃ v : PlaneCoord → ℝ, v 0 = 1 ∧
    HasCompactSupport v ∧ (∀ m : ℕ, ContDiff ℝ m v) ∧
    (∀ m : ℕ, ContDiff ℝ m (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c)) ∧
    HasCompactSupport (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c) ∧
    Measurable (fun p : ℝ × ℝ => fourier1D (fun a => (v (planePt a p.2) : ℂ)) p.1) := by
  let B : ContDiffBump (0 : PlaneCoord) := ⟨1, 2, by norm_num, by norm_num⟩
  have hv : ∀ m : ℕ, ContDiff ℝ m (B : PlaneCoord → ℝ) := fun m => B.contDiff
  exact ⟨B, B.one_of_mem_closedBall (by simp [B]), B.hasCompactSupport, hv,
    (fun m => slice_contDiff hv B.hasCompactSupport m c), slice_compact_support B.hasCompactSupport c,
    slice_measurable (hv 0).continuous B.hasCompactSupport⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
