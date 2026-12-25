import Mathlib
import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Defs

noncomputable section
open MeasureTheory Filter Set Real
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

theorem planePt_apply_zero (a b : ℝ) : planePt a b 0 = a := by
  simp [planePt, planeDir, EuclideanSpace.single_apply]

theorem planePt_apply_one (a b : ℝ) : planePt a b 1 = b := by
  simp [planePt, planeDir, EuclideanSpace.single_apply]

private theorem continuous_planePt : Continuous (fun q : ℝ × ℝ => planePt q.1 q.2) := by
  unfold planePt
  fun_prop

private theorem compact_coord_bound {v : PlaneCoord → ℝ} (hs : HasCompactSupport v)
    (d : Fin 2) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, v x ≠ 0 → |x d| ≤ R := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp
    (hs.image (EuclideanSpace.proj d).continuous).isBounded
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have hmem : x ∈ closure (Function.support v) := subset_closure hx
  have hxR := Metric.mem_closedBall.mp (hR ⟨x, hmem, rfl⟩)
  rw [Real.dist_eq, sub_zero] at hxR
  exact hxR.trans (le_max_left _ _)

private theorem compact_global_bound {v : PlaneCoord → ℝ} (hc : Continuous v)
    (hs : HasCompactSupport v) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖v x‖ ≤ C := by
  obtain ⟨C, hC⟩ := IsCompact.bddAbove_image hs hc.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : v x = 0
  · simp [hx]
  · exact (hC ⟨x, subset_closure hx, rfl⟩).trans (le_max_left _ _)

private theorem scalar_slice_support {v : PlaneCoord → ℝ} (hs : HasCompactSupport v)
    (b : ℝ) : HasCompactSupport (fun a => v (planePt a b)) := by
  obtain ⟨R, _, hR⟩ := compact_coord_bound hs 0
  refine (isCompact_Icc : IsCompact (Icc (-R) R)).of_isClosed_subset isClosed_closure ?_
  apply closure_minimal _ isClosed_Icc
  intro a ha
  have h := hR _ ha
  rw [planePt_apply_zero, abs_le] at h
  exact h

private theorem scalar_slice_integrable {v : PlaneCoord → ℝ} (hc : Continuous v)
    (hs : HasCompactSupport v) (b : ℝ) :
    Integrable (fun a => (v (planePt a b) : ℂ)) volume := by
  have h : Continuous (fun a : ℝ => v (planePt a b)) :=
    hc.comp (continuous_planePt.comp (continuous_id.prod_mk continuous_const))
  exact (h.integrable_of_hasCompactSupport (scalar_slice_support hs b)).ofReal

private theorem transverse_smooth {v : PlaneCoord → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v) :
    ∀ m : ℕ, ContDiff ℝ m (fun x => fderiv ℝ v x (planeDir 1)) := by
  intro m
  exact ((hv (m+1)).fderiv_right (by exact_mod_cast le_rfl : (m : WithTop ℕ∞) + 1 ≤ (↑(m+1)))).clm_apply contDiff_const

private theorem transverse_support {v : PlaneCoord → ℝ} (hs : HasCompactSupport v) :
    HasCompactSupport (fun x => fderiv ℝ v x (planeDir 1)) :=
  (hs.fderiv ℝ).mono (fun x hx hzero => hx (by simp [show fderiv ℝ v x = 0 from hzero]))

private theorem kernel_slice_hasDerivAt {v : PlaneCoord → ℝ}
    (hv : Differentiable ℝ v) (a b c : ℝ) :
    HasDerivAt
      (fun t => Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((a*c : ℝ) : ℂ)) *
        (v (planePt a t) : ℂ))
      (Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((a*c : ℝ) : ℂ)) *
        (fderiv ℝ v (planePt a b) (planeDir 1) : ℂ)) b := by
  have hp : HasDerivAt (fun t => planePt a t) (planeDir 1) b := by
    simpa [planePt, id] using ((hasDerivAt_id b).smul_const (planeDir 1)).const_add (a • planeDir 0)
  have h := (hv (planePt a b)).hasFDerivAt.comp_hasDerivAt b hp
  exact ((Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt b h).const_mul _

private theorem slice_hasDerivAt {v : PlaneCoord → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) (c b : ℝ) :
    HasDerivAt (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c)
      (fourier1D (fun a => (fderiv ℝ v (planePt a b) (planeDir 1) : ℂ)) c) b := by
  let w : PlaneCoord → ℝ := fun x => fderiv ℝ v x (planeDir 1)
  have hw : Continuous w := (transverse_smooth hv 0).continuous
  have hws : HasCompactSupport w := transverse_support hs
  obtain ⟨R, hR0, hR⟩ := compact_coord_bound hws 0
  obtain ⟨C, hC0, hC⟩ := compact_global_bound hw hws
  let bound : ℝ → ℝ := (Icc (-R) R).indicator (fun _ => C)
  have hbi : Integrable bound volume :=
    (integrable_indicator_iff isClosed_Icc.measurableSet).2
      (integrableOn_const.2 (Or.inr (IsCompact.measure_lt_top isCompact_Icc)))
  let F : ℝ → ℝ → ℂ := fun b a =>
    Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((a*c : ℝ) : ℂ)) * (v (planePt a b) : ℂ)
  let F' : ℝ → ℝ → ℂ := fun b a =>
    Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((a*c : ℝ) : ℂ)) * (w (planePt a b) : ℂ)
  have hvcont := (hv 0).continuous
  have hmeas : ∀ t, AEStronglyMeasurable (F t) volume :=
    fun t => ((continuous_fourier1DKernel_left c).mul
      (Complex.continuous_ofReal.comp (hvcont.comp
        (continuous_planePt.comp (continuous_id.prod_mk continuous_const))))).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' b) volume :=
    ((continuous_fourier1DKernel_left c).mul
      (Complex.continuous_ofReal.comp (hw.comp
        (continuous_planePt.comp (continuous_id.prod_mk continuous_const))))).aestronglyMeasurable
  have hbound : ∀ a t, ‖F' t a‖ ≤ bound a := by
    intro a t
    rw [show ‖F' t a‖ = ‖w (planePt a t)‖ by
      unfold F'
      rw [norm_mul, norm_fourier1DKernel, one_mul, Complex.norm_real]]
    by_cases ha : a ∈ Icc (-R) R
    · simpa [bound, ha] using hC (planePt a t)
    · have hz : w (planePt a t) = 0 := by
        by_contra hn
        have hh := hR _ hn
        rw [planePt_apply_zero, abs_le] at hh
        exact ha hh
      simp [bound,ha,hz]
  have hd : ∀ a t, HasDerivAt (fun b => F b a) (F' t a) t := fun a t =>
    kernel_slice_hasDerivAt ((hv 1).differentiable (by norm_num)) a t c
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (bound := bound) (ε := 1) (by norm_num)
    (Eventually.of_forall hmeas)
    (integrable_fourier1D_integrand (scalar_slice_integrable hvcont hs b) c)
    hmeas' (Eventually.of_forall (fun a t _ => hbound a t)) hbi
    (Eventually.of_forall (fun a t _ => hd a t))).2

/-- A smooth compactly supported plane function has smooth partial Fourier slices. -/
theorem slice_contDiff {v : PlaneCoord → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) (m : ℕ) (c : ℝ) :
    ContDiff ℝ m (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c) := by
  induction m generalizing v with
  | zero =>
    have hd : Differentiable ℝ (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c) :=
      fun b => (slice_hasDerivAt hv hs c b).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun b => (slice_hasDerivAt hv hs c b).differentiableAt, by simp, ?_⟩
    have hd : deriv (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c) =
        fun b => fourier1D (fun a => (fderiv ℝ v (planePt a b) (planeDir 1) : ℂ)) c :=
      funext fun b => (slice_hasDerivAt hv hs c b).deriv
    rw [hd]
    exact ih (transverse_smooth hv) (transverse_support hs)

theorem slice_compact_support {v : PlaneCoord → ℝ} (hv : HasCompactSupport v) (c : ℝ) :
    HasCompactSupport (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) c) := by
  obtain ⟨R, _, hR⟩ := compact_coord_bound hv 1
  refine (isCompact_Icc : IsCompact (Icc (-R) R)).of_isClosed_subset isClosed_closure ?_
  apply closure_minimal _ isClosed_Icc
  intro b hb
  by_contra h
  have hz : ∀ a, v (planePt a b) = 0 := by
    intro a
    by_contra hn
    have hh := hR _ hn
    rw [planePt_apply_one, abs_le] at hh
    exact h hh
  exact hb (by simp [fourier1D,hz])

theorem slice_measurable {v : PlaneCoord → ℝ} (hv : Continuous v) (hs : HasCompactSupport v) :
    Measurable (fun p : ℝ × ℝ => fourier1D (fun a => (v (planePt a p.2) : ℂ)) p.1) := by
  let F : (ℝ × ℝ) → ℝ → ℂ := fun p a =>
    Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((a*p.1 : ℝ) : ℂ)) * (v (planePt a p.2) : ℂ)
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    unfold planePt
    fun_prop
  exact (hF.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
