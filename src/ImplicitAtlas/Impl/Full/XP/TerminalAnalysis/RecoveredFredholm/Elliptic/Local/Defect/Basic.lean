import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness

/-!
# Pardon B.5.9: the defect bound and its `W^{1,1}` vanishing

The adjoint pairing defect of a continuous solution is a first-order functional
`∫_U (P φ - Σ_d Q_d ∂_d φ)` with continuous coefficients, hence bounded by the `W^{1,1}`
norm of the test function.  In dimension two a point-supported functional with such a bound
vanishes: linear-scale cutoffs have `W^{1,1}` norm `O(r)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local

open MeasureTheory Set Metric ImplicitAtlas.Full.EL

variable {ι : Type*} [Fintype ι]

theorem tsupport_dir_subset (φ : PlaneCoord → ℝ) (v : PlaneCoord) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
  refine support_fderiv_subset ℝ fun h => hx ?_
  show fderiv ℝ φ x v = 0
  rw [h]; rfl

/-- The derivative of a real function along a coordinate direction. -/
def dd (φ : PlaneCoord → ℝ) (d : Fin 2) (x : PlaneCoord) : ℝ := fderiv ℝ φ x (planeDir d)

theorem isTest_dd {U : Set PlaneCoord} {φ : PlaneCoord → ℝ} (h : IsChartTestFunction U φ)
    (d : Fin 2) : IsChartTestFunction U (dd φ d) := by
  refine ⟨fun m => ?_, h.2.1.fderiv_apply ℝ (planeDir d),
    (tsupport_dir_subset φ (planeDir d)).trans h.2.2⟩
  have h1 : ContDiff ℝ m (fderiv ℝ φ) := (h.1 (m + 1)).fderiv_right (by norm_cast)
  exact h1.clm_apply contDiff_const

theorem dd_eq_zero {φ : PlaneCoord → ℝ} {x : PlaneCoord} (hx : x ∉ tsupport φ) (d : Fin 2) :
    dd φ d x = 0 :=
  image_eq_zero_of_nmem_tsupport (f := dd φ d) fun h =>
    hx (tsupport_dir_subset φ (planeDir d) h)

section Coefficients

variable (D : ChartFirstOrder ι) (u η : PlaneCoord → ι → ℝ) (b : ι)

/-- Zeroth-order coefficient of the defect functional. -/
def coefP (x : PlaneCoord) : ℝ :=
  (∑ a, u x a * (D.B x b a - ∑ d : Fin 2, dd (fun y => D.A y d b a) d x)) - η x b

/-- First-order coefficients of the defect functional. -/
def coefQ (d : Fin 2) (x : PlaneCoord) : ℝ := ∑ a, u x a * D.A x d b a

/-- The integrand of the defect functional. -/
def integrand (ψ : PlaneCoord → ℝ) (x : PlaneCoord) : ℝ :=
  coefP D u η b x * ψ x - ∑ d : Fin 2, coefQ D u b d x * dd ψ d x

variable {D u η} {U : Set PlaneCoord}

theorem coefP_continuousOn (hU : IsOpen U) (hs : D.SmoothEllipticOn U)
    (hu : ContinuousOn u U) (hη : ContinuousOn η U) : ContinuousOn (coefP D u η b) U := by
  unfold coefP
  refine (continuousOn_finset_sum _ fun a _ => ?_).sub ((continuous_apply b).comp_continuousOn hη)
  refine ((continuous_apply a).comp_continuousOn hu).mul ?_
  refine ((hs.2.1 b a) 0).continuousOn.sub (continuousOn_finset_sum _ fun d _ => ?_)
  have h := ((hs.1 d b a) 2).continuousOn_fderiv_of_isOpen hU (by norm_num)
  exact h.clm_apply continuousOn_const

theorem coefQ_continuousOn (hs : D.SmoothEllipticOn U) (hu : ContinuousOn u U) (d : Fin 2) :
    ContinuousOn (coefQ D u b d) U := by
  unfold coefQ
  exact continuousOn_finset_sum _ fun a _ =>
    ((continuous_apply a).comp_continuousOn hu).mul ((hs.1 d b a) 0).continuousOn

theorem adjointTest_apply (hU : IsOpen U) (hs : D.SmoothEllipticOn U) {ψ : PlaneCoord → ℝ}
    (hψ : ∀ m : ℕ, ContDiff ℝ m ψ) {x : PlaneCoord} (hx : x ∈ U) (a : ι) :
    D.adjointTest b ψ x a = D.B x b a * ψ x -
      ∑ d : Fin 2, (D.A x d b a * dd ψ d x + ψ x * dd (fun y => D.A y d b a) d x) := by
  classical
  unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : DifferentiableAt ℝ (fun y => D.A y d b a) x :=
    (((hs.1 d b a) 1).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ ψ x := ((hψ 1).differentiable (by norm_num)).differentiableAt
  rw [fderiv_mul h1 h2]
  rfl

theorem integrand_integrable (hU : IsOpen U) (hs : D.SmoothEllipticOn U)
    (hu : ContinuousOn u U) (hη : ContinuousOn η U) {ψ : PlaneCoord → ℝ}
    (hψ : IsChartTestFunction U ψ) : IntegrableOn (integrand D u η b ψ) U volume := by
  unfold integrand
  refine Integrable.sub ?_ (integrable_finset_sum _ fun d _ => ?_)
  · exact hψ.integrableOn_mul hU
      ((coefP_continuousOn b hU hs hu hη).locallyIntegrableOn hU.measurableSet)
  · exact (isTest_dd hψ d).integrableOn_mul hU
      ((coefQ_continuousOn b hs hu d).locallyIntegrableOn hU.measurableSet)

theorem defect_eq (hU : IsOpen U) (hs : D.SmoothEllipticOn U) (hu : ContinuousOn u U)
    (hη : ContinuousOn η U) {ψ : PlaneCoord → ℝ} (hψ : IsChartTestFunction U ψ) :
    D.defect U u η b ψ = ∫ x in U, integrand D u η b ψ x := by
  have i1 := integrand_integrable b hU hs hu hη hψ
  have i2 : IntegrableOn (fun x => η x b * ψ x) U volume :=
    hψ.integrableOn_mul hU
      (((continuous_apply b).comp_continuousOn hη).locallyIntegrableOn hU.measurableSet)
  have e : ∫ x in U, ∑ a, u x a * D.adjointTest b ψ x a =
      ∫ x in U, (integrand D u η b ψ x + η x b * ψ x) := by
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    simp only [adjointTest_apply b hU hs hψ.1 hx]
    simp only [integrand, coefP, coefQ, Fin.sum_univ_two]
    have key : ∀ p q r : ℝ, p - r + (q) = p + q - r := fun p q r => by ring
    rw [sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [key, sub_add_cancel, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  unfold ChartFirstOrder.defect nodeDefectPairing
  rw [e, integral_add i1 i2]
  ring

end Coefficients

theorem chartDefectEstimate : ChartDefectEstimate := by
  intro ι _ D U hU hs u η hu hη _ _ V hV hVU
  have hK : IsCompact (closure V) := hVU.1
  have hbd : ∀ b : ι, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closure V,
      |coefP D u η b x| ≤ M ∧ ∀ d, |coefQ D u b d x| ≤ M := by
    intro b
    obtain ⟨c0, h0⟩ := hK.exists_bound_of_continuousOn
      ((coefP_continuousOn b hU hs hu hη).mono hVU.2)
    obtain ⟨c1, h1⟩ := hK.exists_bound_of_continuousOn
      ((coefQ_continuousOn b hs hu 0).mono hVU.2)
    obtain ⟨c2, h2⟩ := hK.exists_bound_of_continuousOn
      ((coefQ_continuousOn b hs hu 1).mono hVU.2)
    refine ⟨|c0| + |c1| + |c2|, by positivity, fun x hx => ⟨?_, fun d => ?_⟩⟩
    · have := (h0 x hx).trans (le_abs_self c0)
      rw [Real.norm_eq_abs] at this
      linarith [abs_nonneg c1, abs_nonneg c2]
    · fin_cases d
      · have := (h1 x hx).trans (le_abs_self c1)
        rw [Real.norm_eq_abs] at this
        show |coefQ D u b 0 x| ≤ _
        linarith [abs_nonneg c0, abs_nonneg c2]
      · have := (h2 x hx).trans (le_abs_self c2)
        rw [Real.norm_eq_abs] at this
        show |coefQ D u b 1 x| ≤ _
        linarith [abs_nonneg c0, abs_nonneg c1]
  choose M hM0 hM using hbd
  refine ⟨∑ b, M b, Finset.sum_nonneg fun b _ => hM0 b, fun b φ hφ => ?_⟩
  have hsub : tsupport φ ⊆ closure V := hφ.2.2.trans subset_closure
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hsub.trans hVU.2⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ b, M b := ⟨_, rfl⟩
  rw [← hC]
  have hC0 : 0 ≤ C := hC ▸ Finset.sum_nonneg fun b _ => hM0 b
  have hMC : M b ≤ C := hC ▸ Finset.single_le_sum (fun b _ => hM0 b) (Finset.mem_univ b)
  have iabs : ∀ ψ : PlaneCoord → ℝ, IsChartTestFunction U ψ →
      IntegrableOn (fun x => |ψ x|) U volume := fun ψ hψ =>
    (((hψ.1 0).continuous.integrable_of_hasCompactSupport hψ.2.1).norm).integrableOn
  have i0 := iabs φ hφU
  have i1 : ∀ d, IntegrableOn (fun x => |dd φ d x|) U volume := fun d => iabs _ (isTest_dd hφU d)
  have iR : IntegrableOn (fun x => C * |φ x| + ∑ d : Fin 2, C * |dd φ d x|) U volume :=
    (i0.const_mul C).add (integrable_finset_sum _ fun d _ => (i1 d).const_mul C)
  have key : ∀ x ∈ U, ‖integrand D u η b φ x‖ ≤ C * |φ x| + ∑ d : Fin 2, C * |dd φ d x| := by
    intro x _
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ tsupport φ
    · have hb := hM b x (hsub hx)
      unfold integrand
      refine (abs_sub _ _).trans (add_le_add ?_ ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun d _ => ?_)))
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hb.1.trans hMC) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hb.2 d).trans hMC) (abs_nonneg _)
    · have h0 : φ x = 0 := image_eq_zero_of_nmem_tsupport hx
      unfold integrand
      simp [h0, dd_eq_zero hx]
  rw [defect_eq b hU hs hu hη hφU, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le iR
    (ae_restrict_of_forall_mem hU.measurableSet key)).trans (le_of_eq ?_)
  rw [integral_add (i0.const_mul C) (integrable_finset_sum _ fun d _ => (i1 d).const_mul C),
    integral_finset_sum _ fun d _ => (i1 d).const_mul C, integral_mul_left]
  simp only [integral_mul_left]
  rw [← Finset.mul_sum, ← mul_add]
  rfl

/-- The unit bump used for all cutoffs. -/
private def unitBump : ContDiffBump (0 : PlaneCoord) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def cutoffAt (p : PlaneCoord) (r : ℝ) (x : PlaneCoord) : ℝ := unitBump (r⁻¹ • (x - p))

private theorem cutoffAt_contDiff (p : PlaneCoord) (r : ℝ) (m : ℕ) :
    ContDiff ℝ m (cutoffAt p r) :=
  unitBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)

private theorem cutoffAt_one {p x : PlaneCoord} {r : ℝ} (hr : 0 < r) (hx : dist x p ≤ r / 2) :
    cutoffAt p r x = 1 := by
  refine unitBump.one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm]
  show r⁻¹ * dist x p ≤ 1 / 2
  rw [inv_mul_le_iff₀ hr]
  linarith

private theorem cutoffAt_zero {p x : PlaneCoord} {r : ℝ} (hr : 0 < r) (hx : r ≤ dist x p) :
    cutoffAt p r x = 0 := by
  refine unitBump.zero_of_le_dist ?_
  show (1 : ℝ) ≤ _
  rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← dist_eq_norm,
    le_inv_mul_iff₀ hr]
  linarith

private theorem cutoffAt_tsupport {p : PlaneCoord} {r : ℝ} (hr : 0 < r) :
    tsupport (cutoffAt p r) ⊆ closedBall p r := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_ball
  rw [mem_closedBall]
  by_contra h
  exact hx (cutoffAt_zero hr (le_of_not_ge h))

private theorem cutoffAt_dd {p x : PlaneCoord} {r : ℝ} (hr : 0 < r) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (unitBump : PlaneCoord → ℝ) y‖ ≤ M) (d : Fin 2) :
    |dd (cutoffAt p r) d x| ≤ M / r := by
  have hb : DifferentiableAt ℝ (unitBump : PlaneCoord → ℝ) (r⁻¹ • (x - p)) :=
    ((unitBump.contDiff (n := 1)).differentiable (by norm_num)).differentiableAt
  have h : HasFDerivAt (cutoffAt p r)
      ((fderiv ℝ (unitBump : PlaneCoord → ℝ) (r⁻¹ • (x - p))).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ PlaneCoord)) x :=
    hb.hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const p).const_smul r⁻¹)
  have hd : ‖planeDir d‖ = 1 := by simp [planeDir]
  unfold dd
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr,
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr.le)
  have h1 := (fderiv ℝ (unitBump : PlaneCoord → ℝ) (r⁻¹ • (x - p))).le_opNorm (planeDir d)
  rw [hd, mul_one, Real.norm_eq_abs] at h1
  exact h1.trans (hM _)

private theorem setIntegral_abs_le {U : Set PlaneCoord} {f : PlaneCoord → ℝ} {p : PlaneCoord}
    {r M : ℝ} (hr : 0 ≤ r) (hf : Continuous f) (hfc : HasCompactSupport f)
    (hz : ∀ x, x ∉ closedBall p r → f x = 0) (hM : ∀ x, |f x| ≤ M) :
    ∫ x in U, |f x| ≤ M * (r ^ 2 * (volume (ball (0 : PlaneCoord) 1)).toReal) := by
  have hint : Integrable (fun x => |f x|) volume :=
    (hf.integrable_of_hasCompactSupport hfc).norm
  have h1 : ∫ x in U, |f x| ≤ ∫ x, |f x| :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => abs_nonneg _)
  have h2 : ∫ x in closedBall p r, |f x| = ∫ x, |f x| :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hz x hx, abs_zero]
  have h3 : ∫ x in closedBall p r, |f x| ≤ ∫ _x in closedBall p r, M :=
    setIntegral_mono_on hint.integrableOn
      (integrableOn_const.2 (Or.inr measure_closedBall_lt_top)) measurableSet_closedBall
      fun x _ => hM x
  rw [setIntegral_const, smul_eq_mul] at h3
  have h4 : (volume (closedBall p r)).toReal =
      r ^ 2 * (volume (ball (0 : PlaneCoord) 1)).toReal := by
    rw [Measure.addHaar_closedBall volume p hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr 2)]
  rw [h4] at h3
  exact h1.trans (h2 ▸ h3.trans (le_of_eq (mul_comm _ _)))

theorem chartDefectVanishing : ChartDefectVanishing := by
  intro ι _ D U hU hs u η N hu hη hsupp hbound b φ hφ
  obtain ⟨hNfin, hNU, hN⟩ := hsupp
  obtain ⟨s, hsN⟩ : ∃ s : Finset PlaneCoord, ∀ p, p ∈ s ↔ p ∈ N :=
    ⟨hNfin.toFinset, fun p => hNfin.mem_toFinset⟩
  -- a common radius: the closed balls lie in `U` and the points are well separated
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), (∀ p ∈ s, closedBall p r ⊆ U) ∧
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q → 2 * r < dist p q) := by
    refine Filter.Eventually.and ?_ ?_
    · refine (Finset.eventually_all s).2 fun p hp => ?_
      obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1
        (hU.mem_nhds (hNU ((hsN p).1 hp)))
      filter_upwards [Ioo_mem_nhdsWithin_Ioi' hε] with r hr
      exact (closedBall_subset_closedBall hr.2.le).trans h
    · refine (Finset.eventually_all s).2 fun p _ => (Finset.eventually_all s).2 fun q _ => ?_
      by_cases h : p = q
      · exact Filter.Eventually.of_forall fun _ hn => absurd h hn
      · have hd : 0 < dist p q / 2 := half_pos (dist_pos.2 h)
        filter_upwards [Ioo_mem_nhdsWithin_Ioi' hd] with r hr _
        linarith [hr.2]
  obtain ⟨r0, ⟨hball, hsep⟩, hr0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr0' : (0 : ℝ) < r0 := hr0
  obtain ⟨V, hV⟩ : ∃ V : Set PlaneCoord, V = ⋃ p ∈ s, ball p r0 := ⟨_, rfl⟩
  have hVo : IsOpen V := hV ▸ isOpen_biUnion fun p _ => isOpen_ball
  have hcl : closure V ⊆ ⋃ p ∈ s, closedBall p r0 := by
    refine closure_minimal (hV ▸ iUnion₂_mono fun p _ => ball_subset_closedBall) ?_
    exact Set.Finite.isClosed_biUnion s.finite_toSet fun p _ => Metric.isClosed_ball
  have hVU : IsChartRelCompact V U :=
    ⟨(s.isCompact_biUnion fun p _ => isCompact_closedBall p r0).of_isClosed_subset
      isClosed_closure hcl, hcl.trans (iUnion₂_subset hball)⟩
  obtain ⟨C, hC0, hC⟩ := hbound V hVo hVU
  -- bounds for the test function and the unit bump
  obtain ⟨M0, hM0⟩ := hφ.2.1.exists_bound_of_continuous (hφ.1 0).continuous
  have hdd : ∀ d, ∃ M, ∀ x, ‖dd φ d x‖ ≤ M := fun d =>
    (isTest_dd hφ d).2.1.exists_bound_of_continuous ((isTest_dd hφ d).1 0).continuous
  choose M1f hM1f using hdd
  obtain ⟨Mb, hMb⟩ := (unitBump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    ((unitBump.contDiff (n := 1)).continuous_fderiv (by norm_num))
  have hM00 : 0 ≤ M0 := (norm_nonneg _).trans (hM0 0)
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = |M1f 0| + |M1f 1| := ⟨_, rfl⟩
  have hM10 : 0 ≤ M1 := hM1 ▸ by positivity
  have hM1b : ∀ d x, |dd φ d x| ≤ M1 := by
    intro d x
    have h := (hM1f d x).trans (le_abs_self _)
    rw [Real.norm_eq_abs] at h
    fin_cases d
    · exact h.trans (hM1 ▸ le_add_of_nonneg_right (abs_nonneg _))
    · exact h.trans (hM1 ▸ le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨ω, hω⟩ : ∃ ω, ω = (volume (ball (0 : PlaneCoord) 1)).toReal := ⟨_, rfl⟩
  have hω0 : 0 ≤ ω := hω ▸ ENNReal.toReal_nonneg
  obtain ⟨A, hA⟩ : ∃ A, A = (s.card : ℝ) * (C * (ω * (M0 + 2 * M1 + 2 * M0 * Mb))) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ by positivity
  -- the estimate at scale `r`
  have main : ∀ r : ℝ, 0 < r → r < r0 → r ≤ 1 → |D.defect U u η b φ| ≤ A * r := by
    intro r hr hrr hr1
    obtain ⟨ψ, hψ⟩ : ∃ ψ : PlaneCoord → PlaneCoord → ℝ,
        ψ = fun p x => φ x * cutoffAt p r x := ⟨_, rfl⟩
    obtain ⟨ψ0, hψ0⟩ : ∃ ψ0 : PlaneCoord → ℝ,
        ψ0 = fun x => φ x * (1 - ∑ p ∈ s, cutoffAt p r x) := ⟨_, rfl⟩
    have hsm : ∀ p m, ContDiff ℝ (m : ℕ) (ψ p) := fun p m => by
      rw [hψ]; exact (hφ.1 m).mul (cutoffAt_contDiff p r m)
    have hcs : ∀ p, HasCompactSupport (ψ p) := fun p => by
      rw [hψ]; exact hφ.2.1.mul_right
    have hts : ∀ p, tsupport (ψ p) ⊆ closedBall p r := fun p => by
      rw [hψ]
      exact (tsupport_mul_subset_right (f := φ) (g := cutoffAt p r)).trans (cutoffAt_tsupport hr)
    have hψV : ∀ p ∈ s, IsChartTestFunction V (ψ p) := fun p hp => by
      refine ⟨hsm p, hcs p, (hts p).trans ?_⟩
      rw [hV]
      exact (closedBall_subset_ball hrr).trans (subset_biUnion_of_mem (u := fun q => ball q r0) hp)
    have hψU : ∀ p ∈ s, IsChartTestFunction U (ψ p) := fun p hp =>
      ⟨hsm p, hcs p, (hψV p hp).2.2.trans (subset_closure.trans hVU.2)⟩
    have h0s : ∀ m : ℕ, ContDiff ℝ m ψ0 := fun m => by
      rw [hψ0]
      exact (hφ.1 m).mul (contDiff_const.sub (ContDiff.sum fun p _ => cutoffAt_contDiff p r m))
    have h0c : HasCompactSupport ψ0 := by rw [hψ0]; exact hφ.2.1.mul_right
    have h0t : tsupport ψ0 ⊆ U \ N := by
      intro x hx
      have hxφ : x ∈ tsupport φ := by
        rw [hψ0] at hx
        exact tsupport_mul_subset_left (f := φ) hx
      refine ⟨hφ.2.2 hxφ, fun hxN => ?_⟩
      have hxs := (hsN x).2 hxN
      refine (not_mem_tsupport_iff_eventuallyEq.2 ?_) hx
      filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
      have hyx : dist y x < r / 2 := hy
      have h1 : ∑ p ∈ s, cutoffAt p r y = 1 := by
        rw [Finset.sum_eq_single_of_mem x hxs fun q hq hne => ?_]
        · exact cutoffAt_one hr hyx.le
        · refine cutoffAt_zero hr ?_
          have h2 := hsep x hxs q hq hne.symm
          have h3 := dist_triangle x y q
          rw [dist_comm x y] at h3
          linarith
      rw [hψ0]
      simp [h1]
    have h0U : IsChartTestFunction U ψ0 := ⟨h0s, h0c, h0t.trans diff_subset⟩
    have h0 : D.defect U u η b ψ0 = 0 := hN b ψ0 ⟨h0s, h0c, h0t⟩
    have hsplit : φ = fun x => ψ0 x + ∑ p ∈ s, ψ p x := by
      funext x
      rw [hψ0, hψ]
      dsimp only
      rw [← Finset.mul_sum]
      ring
    have hlin : D.defect U u η b φ = ∑ p ∈ s, D.defect U u η b (ψ p) := by
      have hint : ∀ p ∈ s, Integrable (integrand D u η b (ψ p)) (volume.restrict U) :=
        fun p hp => integrand_integrable b hU hs hu hη (hψU p hp)
      have hpt : ∀ x, integrand D u η b φ x =
          integrand D u η b ψ0 x + ∑ p ∈ s, integrand D u η b (ψ p) x := by
        intro x
        have hd : ∀ d, dd φ d x = dd ψ0 d x + ∑ p ∈ s, dd (ψ p) d x := by
          intro d
          have hd0 : DifferentiableAt ℝ ψ0 x :=
            ((h0s 1).differentiable (by norm_num)).differentiableAt
          have hdp : ∀ p ∈ s, DifferentiableAt ℝ (ψ p) x := fun p _ =>
            ((hsm p 1).differentiable (by norm_num)).differentiableAt
          unfold dd
          conv_lhs => rw [hsplit]
          rw [fderiv_add hd0 (DifferentiableAt.sum hdp), fderiv_sum hdp,
            ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
        have hv : φ x = ψ0 x + ∑ p ∈ s, ψ p x := congrFun hsplit x
        unfold integrand
        simp only [hd, hv, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
        rw [Finset.sum_comm (s := Finset.univ) (t := s)]
        ring
      have i0 := integrand_integrable b hU hs hu hη h0U
      rw [defect_eq b hU hs hu hη hφ, setIntegral_congr_fun hU.measurableSet fun x _ => hpt x,
        integral_add i0 (integrable_finset_sum _ hint), integral_finset_sum _ hint,
        ← defect_eq b hU hs hu hη h0U, h0, zero_add]
      exact Finset.sum_congr rfl fun p hp => (defect_eq b hU hs hu hη (hψU p hp)).symm
    have hW : ∀ p ∈ s, chartTestW11 U (ψ p) ≤ ω * (M0 + 2 * M1 + 2 * M0 * Mb) * r := by
      intro p hp
      have hz : ∀ x, x ∉ closedBall p r → x ∉ tsupport (ψ p) := fun x hx h => hx (hts p h)
      have a0 : ∫ x in U, |ψ p x| ≤ M0 * (r ^ 2 * ω) := by
        rw [hω]
        refine setIntegral_abs_le hr.le (hsm p 0).continuous (hcs p)
          (fun x hx => image_eq_zero_of_nmem_tsupport (hz x hx)) fun x => ?_
        rw [hψ]
        dsimp only
        rw [abs_mul]
        have h1 : |cutoffAt p r x| ≤ 1 := by
          rw [cutoffAt, abs_of_nonneg unitBump.nonneg]
          exact unitBump.le_one
        have h2 := hM0 x
        rw [Real.norm_eq_abs] at h2
        calc |φ x| * |cutoffAt p r x| ≤ M0 * 1 := mul_le_mul h2 h1 (abs_nonneg _) hM00
          _ = M0 := mul_one _
      have a1 : ∀ d, ∫ x in U, |dd (ψ p) d x| ≤ (M1 + M0 * (Mb / r)) * (r ^ 2 * ω) := by
        intro d
        have hψd : IsChartTestFunction univ (ψ p) := ⟨hsm p, hcs p, subset_univ _⟩
        rw [hω]
        refine setIntegral_abs_le hr.le ((isTest_dd hψd d).1 0).continuous (isTest_dd hψd d).2.1
          (fun x hx => dd_eq_zero (hz x hx) d) fun x => ?_
        have hdφ : DifferentiableAt ℝ φ x :=
          ((hφ.1 1).differentiable (by norm_num)).differentiableAt
        have hdχ : DifferentiableAt ℝ (cutoffAt p r) x :=
          ((cutoffAt_contDiff p r 1).differentiable (by norm_num)).differentiableAt
        have e : dd (ψ p) d x = φ x * dd (cutoffAt p r) d x + cutoffAt p r x * dd φ d x := by
          rw [hψ]
          unfold dd
          dsimp only
          rw [fderiv_mul hdφ hdχ]
          rfl
        have h1 : |cutoffAt p r x| ≤ 1 := by
          rw [cutoffAt, abs_of_nonneg unitBump.nonneg]
          exact unitBump.le_one
        have h2 := hM0 x
        rw [Real.norm_eq_abs] at h2
        rw [e]
        refine (abs_add _ _).trans ?_
        rw [abs_mul, abs_mul, add_comm M1]
        refine add_le_add (mul_le_mul h2 (cutoffAt_dd hr hMb d) (abs_nonneg _) hM00) ?_
        calc |cutoffAt p r x| * |dd φ d x| ≤ 1 * M1 :=
              mul_le_mul h1 (hM1b d x) (abs_nonneg _) zero_le_one
          _ = M1 := one_mul _
      have hsum : chartTestW11 U (ψ p) ≤
          M0 * (r ^ 2 * ω) + ∑ _d : Fin 2, (M1 + M0 * (Mb / r)) * (r ^ 2 * ω) :=
        add_le_add a0 (Finset.sum_le_sum fun d _ => a1 d)
      refine hsum.trans ?_
      rw [Fin.sum_univ_two]
      have e : M0 * (r ^ 2 * ω) + ((M1 + M0 * (Mb / r)) * (r ^ 2 * ω) +
          (M1 + M0 * (Mb / r)) * (r ^ 2 * ω)) =
          (M0 + 2 * M1) * ω * (r * r) + 2 * M0 * Mb * ω * r := by
        field_simp
        ring
      have h1 : (M0 + 2 * M1) * ω * (r * r) ≤ (M0 + 2 * M1) * ω * r :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.le hr1) (by positivity)
      rw [e]
      refine (add_le_add_right h1 _).trans (le_of_eq ?_)
      ring
    rw [hlin]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p ∈ s, |D.defect U u η b (ψ p)| ≤
        C * (ω * (M0 + 2 * M1 + 2 * M0 * Mb) * r) := fun p hp =>
      (hC b (ψ p) (hψV p hp)).trans (mul_le_mul_of_nonneg_left (hW p hp) hC0)
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hA]
    ring
  by_contra hne
  have hδ : 0 < |D.defect U u η b φ| := abs_pos.2 hne
  obtain ⟨r, hr⟩ : ∃ r, r = min (min (r0 / 2) 1) (|D.defect U u η b φ| / (2 * (A + 1))) :=
    ⟨_, rfl⟩
  have hrpos : 0 < r := hr ▸ lt_min (lt_min (half_pos hr0') one_pos) (div_pos hδ (by positivity))
  have h1 : r < r0 := by
    have : r ≤ r0 / 2 := hr ▸ (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have h2 : r ≤ 1 := hr ▸ (min_le_left _ _).trans (min_le_right _ _)
  have h3 : r ≤ |D.defect U u η b φ| / (2 * (A + 1)) := hr ▸ min_le_right _ _
  have h4 := main r hrpos h1 h2
  rw [le_div_iff₀ (by positivity)] at h3
  nlinarith

theorem chartDefectAnalysis : ChartDefectEstimate ∧ ChartDefectVanishing :=
  ⟨chartDefectEstimate, chartDefectVanishing⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
