import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic

/-! Pardon C.11.1: quantitative continuous representatives of periodic weakly differentiable
L² functions on one period. All derivative and representative statements use the actual
weak derivative and measure in the specification. -/
noncomputable section
open MeasureTheory Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ENNReal RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Cauchy--Schwarz on a subinterval of one period, via the finite-measure L²--L¹ estimate. -/
private lemma subinterval_l1 (w : OrbitL2 V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (∫ r in Set.Ioc s t, ‖w r‖) ≤ Real.sqrt (t-s) * ‖w‖ := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc s t)
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc hs ht
  have hν : ν ≤ orbitMeasure := Measure.restrict_mono hsub le_rfl
  have hm : ν Set.univ = ENNReal.ofReal (t-s) := by
    simp [ν, Real.volume_Ioc]
  have hMeas : AEStronglyMeasurable (w : ℝ → V) ν := (Lp.aestronglyMeasurable w).mono_measure hν
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hMeas
  have h' : eLpNorm (w : ℝ → V) 1 ν ≤ eLpNorm (w : ℝ → V) 2 ν * ν Set.univ ^ (1/2 : ℝ) := by
    norm_num at h ⊢
    exact h
  have h2 : eLpNorm (w : ℝ → V) 2 ν ≤ eLpNorm (w : ℝ → V) 2 orbitMeasure :=
    eLpNorm_mono_measure _ hν
  have hle : eLpNorm (w : ℝ → V) 1 ν ≤
      eLpNorm (w : ℝ → V) 2 orbitMeasure * ENNReal.ofReal (t-s) ^ (1/2 : ℝ) := by
    rw [← hm]
    exact h'.trans (mul_le_mul_right' h2 _)
  have hpow : ENNReal.ofReal (t-s) ^ (1/2 : ℝ) = ENNReal.ofReal (Real.sqrt (t-s)) := by
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hst)]
    norm_num
  rw [hpow] at hle
  have hne : eLpNorm (w : ℝ → V) 2 orbitMeasure * ENNReal.ofReal (Real.sqrt (t-s)) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top w) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← Lp.norm_def] at hreal
  change (∫ r, ‖w r‖ ∂ν) ≤ _
  rw [integral_norm_eq_lintegral_enorm hMeas, ← eLpNorm_one_eq_lintegral_enorm]
  simpa only [mul_comm] using hreal

private lemma prim_diff_le (w : OrbitL2 V) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ‖Angular.prim w t - Angular.prim w s‖ ≤ Real.sqrt (t-s) * ‖w‖ := by
  have hi := Angular.integrable_indicator_orbit w
  have e : Angular.prim w t - Angular.prim w s =
      ∫ r in s..t, (Set.Ioc (0 : ℝ) 1).indicator (w : ℝ → V) r := by
    unfold Angular.prim
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (a:=0) (b:=s))
        (hi.intervalIntegrable (a:=s) (b:=t)), add_sub_cancel_left]
  rw [e, intervalIntegral.integral_of_le hst]
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc hs ht
  have hEq : (∫ r in Set.Ioc s t, (Set.Ioc (0 : ℝ) 1).indicator (w : ℝ → V) r) =
      ∫ r in Set.Ioc s t, w r :=
    setIntegral_congr_fun measurableSet_Ioc (fun r hr => Set.indicator_of_mem (hsub hr) _)
  rw [hEq]
  exact (norm_integral_le_integral_norm _).trans (subinterval_l1 w hs hst ht)

private lemma norm_prim_le (w : OrbitL2 V) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖Angular.prim w t‖ ≤ ‖w‖ := by
  have h := prim_diff_le w (s:=0) (t:=t) le_rfl ht.1 ht.2
  rw [Angular.prim_zero, sub_zero, sub_zero] at h
  have hsqrt : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
  exact h.trans (by simpa using mul_le_mul_of_nonneg_right hsqrt (norm_nonneg w))

private lemma norm_const_le (u w : OrbitL2 V) (c : V)
    (hc : (u : ℝ → V) =ᵐ[orbitMeasure] fun t => c + Angular.prim w t) :
    ‖c‖ ≤ ‖u‖ + ‖w‖ := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hP : Integrable (Angular.prim w) orbitMeasure :=
    (Angular.memL2_of_continuous (Angular.continuous_prim w)).integrable one_le_two
  have hU := Angular.integrable_orbit u
  have hConst : (∫ t, u t - Angular.prim w t ∂orbitMeasure) = c := by
    have he : (fun t => u t - Angular.prim w t) =ᵐ[orbitMeasure] fun _ => c := by
      filter_upwards [hc] with t ht
      rw [ht, add_sub_cancel_right]
    rw [integral_congr_ae he]
    simp
  have hPrimInt : (∫ t, ‖Angular.prim w t‖ ∂orbitMeasure) ≤ ‖w‖ := by
    have h := integral_mono_ae hP.norm (integrable_const ‖w‖) (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with t ht
      exact norm_prim_le w t (Set.Ioc_subset_Icc_self ht))
    simpa using h
  calc
    ‖c‖ = ‖∫ t, u t - Angular.prim w t ∂orbitMeasure‖ := by rw [hConst]
    _ ≤ ∫ t, ‖u t - Angular.prim w t‖ ∂orbitMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ‖u t‖ + ‖Angular.prim w t‖ ∂orbitMeasure :=
      integral_mono_ae (hU.sub hP).norm (hU.norm.add hP.norm)
        (Eventually.of_forall fun t => norm_sub_le _ _)
    _ = (∫ t, ‖u t‖ ∂orbitMeasure) + ∫ t, ‖Angular.prim w t‖ ∂orbitMeasure :=
      integral_add hU.norm hP.norm
    _ ≤ ‖u‖ + ‖w‖ := add_le_add (Angular.integral_norm_le_norm u) hPrimInt

/-- The same actual representative is continuous, closes periodically on [0,1], and has
both the uniform bound and the one-half Hölder bound. -/
theorem orbitRepresentativeEstimates {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (u w : OrbitL2 V) (hw : IsOrbitDerivative u w) :
    ∃ f : ℝ → V, Continuous f ∧ (u : ℝ → V) =ᵐ[orbitMeasure] f ∧ f 0 = f 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ ‖u‖ + 2 * ‖w‖) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖f s - f t‖ ≤ Real.sqrt |s - t| * ‖w‖ := by
  obtain ⟨c,hc⟩ := Angular.exists_const_add_prim hw
  let f : ℝ → V := fun t => c + Angular.prim w t
  refine ⟨f, continuous_const.add (Angular.continuous_prim w), hc, ?_, ?_, ?_⟩
  · show c + Angular.prim w 0 = c + Angular.prim w 1
    rw [Angular.prim_zero, Angular.prim_one, Angular.integral_eq_zero_of_isOrbitDerivative hw]
  · intro t ht
    change ‖c + Angular.prim w t‖ ≤ ‖u‖ + 2 * ‖w‖
    calc
      ‖c + Angular.prim w t‖ ≤ ‖c‖ + ‖Angular.prim w t‖ := norm_add_le _ _
      _ ≤ (‖u‖ + ‖w‖) + ‖w‖ := add_le_add (norm_const_le u w c hc) (norm_prim_le w t ht)
      _ = ‖u‖ + 2 * ‖w‖ := by ring
  · intro s hs t ht
    rcases le_total s t with hst | hts
    · have hsub : f s - f t = -(Angular.prim w t - Angular.prim w s) := by
        dsimp [f]
        abel
      rw [hsub, norm_neg, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      exact prim_diff_le w hs.1 hst ht.2
    · have hsub : f s - f t = Angular.prim w s - Angular.prim w t := by
        dsimp [f]
        abel
      rw [hsub, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact prim_diff_le w ht.1 hts hs.2

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
