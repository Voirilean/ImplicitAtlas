import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.MollifyPath
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.SmoothHomotopy
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform.CutoffLoopHelpers

/-!
# 3D mollification kernel and `W^{k,2}` continuity helpers for `SmoothLoop`
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
  (smoothWordWeak)
open scoped Manifold ContDiff ENNReal unitInterval

variable {T : FloerTarget}

/-! ### Smooth 1D and 3D mollifier kernels -/

def bump1D (t : ℝ) : ℝ :=
  Real.smoothTransition (1 + 2 * t) * Real.smoothTransition (1 - 2 * t)

theorem bump1D_contDiff : ContDiff ℝ ∞ bump1D :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem bump1D_nonneg (t : ℝ) : 0 ≤ bump1D t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem bump1D_zero_of_abs_ge {t : ℝ} (ht : 1 / 2 ≤ |t|) : bump1D t = 0 := by
  unfold bump1D
  rcases le_abs.1 ht with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 1 - 2 * t ≤ 0), mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 1 + 2 * t ≤ 0), zero_mul]

theorem bump1D_tsupport_subset : tsupport bump1D ⊆ closedBall (0 : ℝ) (1 / 2) := by
  refine closure_minimal (fun t ht => ?_) isClosed_ball
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  by_contra hlt
  exact ht (bump1D_zero_of_abs_ge (le_of_not_le hlt))

theorem bump1D_compactSupport : HasCompactSupport bump1D :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1 / 2))
    (subset_tsupport bump1D |>.trans bump1D_tsupport_subset)

theorem bump1D_zero : bump1D 0 = 1 := by
  unfold bump1D
  rw [mul_zero, add_zero, sub_zero, Real.smoothTransition.one_of_one_le le_rfl, mul_one]

theorem bump1D_integral_pos : 0 < ∫ t : ℝ, bump1D t ∂volume := by
  have hint : Integrable bump1D volume :=
    bump1D_contDiff.continuous.integrable_of_hasCompactSupport bump1D_compactSupport
  have hne : (0 : ℝ) < bump1D 0 := by rw [bump1D_zero]; exact zero_lt_one
  exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero bump1D_contDiff.continuous hint
    bump1D_nonneg (by rw [bump1D_zero]; exact one_ne_zero)

def moll1D (η t : ℝ) : ℝ :=
  (η * ∫ u : ℝ, bump1D u ∂volume)⁻¹ * bump1D (t / η)

theorem moll1D_contDiff (η : ℝ) : ContDiff ℝ ∞ (moll1D η) :=
  contDiff_const.mul (bump1D_contDiff.comp (contDiff_id.div_const η))

theorem moll1D_nonneg {η : ℝ} (hη : 0 < η) (t : ℝ) : 0 ≤ moll1D η t :=
  mul_nonneg (inv_nonneg.2 (mul_nonneg hη.le bump1D_integral_pos.le)) (bump1D_nonneg _)

theorem moll1D_eq_zero {η t : ℝ} (hη : 0 < η) (ht : η / 2 ≤ |t|) : moll1D η t = 0 := by
  unfold moll1D
  have h1 : 1 / 2 ≤ |t / η| := by
    rw [abs_div, abs_of_pos hη, le_div_iff₀ hη]
    linarith
  rw [bump1D_zero_of_abs_ge h1, mul_zero]

theorem moll1D_tsupport_subset {η : ℝ} (hη : 0 < η) :
    tsupport (moll1D η) ⊆ closedBall (0 : ℝ) (η / 2) := by
  refine closure_minimal (fun t ht => ?_) isClosed_ball
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
  by_contra hlt
  exact ht (moll1D_eq_zero hη (le_of_not_le hlt))

theorem moll1D_compactSupport {η : ℝ} (hη : 0 < η) : HasCompactSupport (moll1D η) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (η / 2))
    (subset_tsupport (moll1D η) |>.trans (moll1D_tsupport_subset hη))

theorem moll1D_integral {η : ℝ} (hη : 0 < η) : ∫ t : ℝ, moll1D η t ∂volume = 1 := by
  unfold moll1D
  rw [integral_mul_left, Measure.integral_comp_div bump1D η, abs_of_pos hη, smul_eq_mul]
  have hI : (∫ u : ℝ, bump1D u ∂volume) ≠ 0 := bump1D_integral_pos.ne'
  field_simp [hη.ne', hI]

def ker3D (η : ℝ) (p : ℝ × PlaneCoord) : ℝ := moll1D η p.1 * mollKer η p.2

theorem ker3D_contDiff (η : ℝ) : ContDiff ℝ ∞ (ker3D η) :=
  ((moll1D_contDiff η).comp contDiff_fst).mul
    ((contDiff_infty.2 fun m => mollKer_contDiff η m).comp contDiff_snd)

theorem ker3D_nonneg {η : ℝ} (hη : 0 < η) (p : ℝ × PlaneCoord) : 0 ≤ ker3D η p :=
  mul_nonneg (moll1D_nonneg hη p.1) (mollKer_nonneg η p.2)

theorem ker3D_tsupport_subset {η : ℝ} (hη : 0 < η) :
    tsupport (ker3D η) ⊆ closedBall (0 : ℝ) (η / 2) ×ˢ closedBall (0 : PlaneCoord) (η * molRadius) := by
  refine closure_minimal (fun p hp => ?_) (isClosed_ball.prod isClosed_ball)
  have h1 : p.1 ∈ Function.support (moll1D η) := fun h0 => hp (by simp [ker3D, h0])
  have h2 : p.2 ∈ Function.support (mollKer η) := fun h0 => hp (by simp [ker3D, h0])
  refine ⟨moll1D_tsupport_subset hη (subset_tsupport _ h1), ?_⟩
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  exact mollKer_eq_zero hη (lt_of_not_ge hlt) (subset_tsupport _ h2)

theorem ker3D_compactSupport {η : ℝ} (hη : 0 < η) : HasCompactSupport (ker3D η) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall 0 (η / 2)).prod (isCompact_closedBall 0 (η * molRadius)))
    (subset_tsupport (ker3D η) |>.trans (ker3D_tsupport_subset hη))

theorem ker3D_integral {η : ℝ} (hη : 0 < η) :
    ∫ p : ℝ × PlaneCoord, ker3D η p ∂volume = 1 := by
  change ∫ p : ℝ × PlaneCoord, moll1D η p.1 * mollKer η p.2 ∂(volume.prod volume) = 1
  rw [MeasureTheory.integral_prod_mul (f := moll1D η) (g := mollKer η),
    moll1D_integral hη, mollKer_integral hη, mul_one]

def conv3D (η : ℝ) (f : ℝ × PlaneCoord → ℝ) (p : ℝ × PlaneCoord) : ℝ :=
  MeasureTheory.convolution f (ker3D η) (ContinuousLinearMap.mul ℝ ℝ) volume p

theorem conv3D_contDiff {η : ℝ} (hη : 0 < η) {f : ℝ × PlaneCoord → ℝ} (hf : Continuous f) :
    ContDiff ℝ ∞ (conv3D η f) :=
  (ker3D_compactSupport hη).contDiff_convolution_right
    (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) hf.locallyIntegrable (ker3D_contDiff η)

theorem conv3D_periodic {η : ℝ} {f : ℝ × PlaneCoord → ℝ}
    (hf : ∀ s y, f (s, y + planeDir 0) = f (s, y)) (s : ℝ) (y : PlaneCoord) :
    conv3D η f (s, y + planeDir 0) = conv3D η f (s, y) := by
  unfold conv3D MeasureTheory.convolution
  simp only [ContinuousLinearMap.mul_apply']
  let e : (ℝ × PlaneCoord) ≃ᵐ (ℝ × PlaneCoord) :=
    (MeasurableEquiv.addRight (0 : ℝ)).prodCongr (MeasurableEquiv.addRight (planeDir 0))
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_add_right volume (0 : ℝ)).prod (measurePreserving_add_right volume (planeDir 0))
  rw [← hmp.integral_comp' (g := fun q : ℝ × PlaneCoord => f q * ker3D η ((s, y + planeDir 0) - q))]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have heq : e q = (q.1, q.2 + planeDir 0) := by
    change (q.1 + 0, q.2 + planeDir 0) = (q.1, q.2 + planeDir 0); simp
  have hsub : (s, y + planeDir 0) - (q.1, q.2 + planeDir 0) = (s, y) - q := by
    ext <;> simp [sub_eq_add_neg]; abel
  dsimp only
  rw [heq, hsub, hf q.1 q.2]

theorem conv3D_dist_le {η : ℝ} (hη : 0 < η) {f : ℝ × PlaneCoord → ℝ} (hf : Continuous f)
    {p : ℝ × PlaneCoord} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hclose : ∀ q : ℝ × PlaneCoord, |p.1 - q.1| ≤ η / 2 → ‖p.2 - q.2‖ ≤ η * molRadius → |f q - f p| ≤ δ) :
    |conv3D η f p - f p| ≤ δ := by
  have hint_ker : Integrable (fun q : ℝ × PlaneCoord => ker3D η (p - q)) volume :=
    ((ker3D_contDiff η).continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      ((ker3D_compactSupport hη).comp_homeomorph (Homeomorph.subLeft p))
  have hint_f : Integrable (fun q : ℝ × PlaneCoord => f q * ker3D η (p - q)) volume := by
    refine Continuous.integrable_of_hasCompactSupport
      (hf.mul ((ker3D_contDiff η).continuous.comp (continuous_const.sub continuous_id))) ?_
    exact ((ker3D_compactSupport hη).comp_homeomorph (Homeomorph.subLeft p)).mul_left
  have hint1 : ∫ q : ℝ × PlaneCoord, ker3D η (p - q) ∂volume = 1 := by
    change ∫ q : ℝ × PlaneCoord, moll1D η (p.1 - q.1) * mollKer η (p.2 - q.2) ∂(volume.prod volume) = 1
    rw [MeasureTheory.integral_prod_mul (f := fun t => moll1D η (p.1 - t)) (g := fun y => mollKer η (p.2 - y)),
      integral_sub_left_eq_self (moll1D η) volume p.1,
      integral_sub_left_eq_self (mollKer η) volume p.2,
      moll1D_integral hη, mollKer_integral hη, mul_one]
  have heq : conv3D η f p - f p = ∫ q : ℝ × PlaneCoord, (f q - f p) * ker3D η (p - q) ∂volume := by
    have hconv : conv3D η f p = ∫ q : ℝ × PlaneCoord, f q * ker3D η (p - q) ∂volume := by
      unfold conv3D MeasureTheory.convolution
      simp only [ContinuousLinearMap.mul_apply']
    rw [hconv]
    calc (∫ q, f q * ker3D η (p - q) ∂volume) - f p
        = (∫ q, f q * ker3D η (p - q) ∂volume) - f p * ∫ q, ker3D η (p - q) ∂volume := by
          rw [hint1, mul_one]
      _ = (∫ q, f q * ker3D η (p - q) ∂volume) - ∫ q, f p * ker3D η (p - q) ∂volume := by
          rw [integral_mul_left]
      _ = ∫ q, (f q - f p) * ker3D η (p - q) ∂volume := by
          rw [← integral_sub hint_f (hint_ker.const_mul (f p))]
          refine integral_congr_ae (Eventually.of_forall fun q => by ring)
  rw [heq]
  calc |∫ q, (f q - f p) * ker3D η (p - q) ∂volume|
      ≤ ∫ q, |(f q - f p) * ker3D η (p - q)| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ q, δ * ker3D η (p - q) ∂volume := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (hint_ker.const_mul δ) (Eventually.of_forall fun q => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (ker3D_nonneg hη _)]
        by_cases hmem : p - q ∈ tsupport (ker3D η)
        · have hsub := ker3D_tsupport_subset hη hmem
          have h1 : |p.1 - q.1| ≤ η / 2 := by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hsub.1
          have h2 : ‖p.2 - q.2‖ ≤ η * molRadius := by simpa [mem_closedBall_zero_iff] using hsub.2
          exact mul_le_mul_of_nonneg_right (hclose q h1 h2) (ker3D_nonneg hη _)
        · have h0 : ker3D η (p - q) = 0 := image_eq_zero_of_nmem_tsupport hmem
          simp [h0]
    _ = δ * ∫ q, ker3D η (p - q) ∂volume := integral_mul_left _ _
    _ = δ := by rw [hint1, mul_one]

/-! ### Smooth bumps in `s` and `y 1` -/

def sBump (s : ℝ) : ℝ :=
  Real.smoothTransition (12 * (s - 1 / 12)) * Real.smoothTransition (12 * (11 / 12 - s))

theorem sBump_contDiff : ContDiff ℝ ∞ sBump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem sBump_nonneg (s : ℝ) : 0 ≤ sBump s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem sBump_le_one (s : ℝ) : sBump s ≤ 1 := by
  unfold sBump
  have h1 := Real.smoothTransition.le_one (12 * (s - 1 / 12))
  have h2 := Real.smoothTransition.le_one (12 * (11 / 12 - s))
  nlinarith [Real.smoothTransition.nonneg (12 * (s - 1 / 12)), Real.smoothTransition.nonneg (12 * (11 / 12 - s))]

theorem sBump_eq_zero_of_le {s : ℝ} (hs : s ≤ 1 / 12) : sBump s = 0 := by
  unfold sBump; rw [Real.smoothTransition.zero_of_nonpos (by linarith : 12 * (s - 1 / 12) ≤ 0), zero_mul]

theorem sBump_eq_zero_of_ge {s : ℝ} (hs : 11 / 12 ≤ s) : sBump s = 0 := by
  unfold sBump; rw [Real.smoothTransition.zero_of_nonpos (by linarith : 12 * (11 / 12 - s) ≤ 0), mul_zero]

theorem sBump_eq_one {s : ℝ} (h1 : 1 / 6 ≤ s) (h2 : s ≤ 5 / 6) : sBump s = 1 := by
  unfold sBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

def coreBump2 (S r : ℝ) : ℝ :=
  Real.smoothTransition (S + 2 - r) * Real.smoothTransition (S + 2 + r)

theorem coreBump2_contDiff (S : ℝ) : ContDiff ℝ ∞ (coreBump2 S) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

theorem coreBump2_nonneg (S r : ℝ) : 0 ≤ coreBump2 S r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem coreBump2_le_one (S r : ℝ) : coreBump2 S r ≤ 1 := by
  unfold coreBump2
  have h1 := Real.smoothTransition.le_one (S + 2 - r)
  have h2 := Real.smoothTransition.le_one (S + 2 + r)
  nlinarith [Real.smoothTransition.nonneg (S + 2 - r), Real.smoothTransition.nonneg (S + 2 + r)]

theorem coreBump2_eq_one {S r : ℝ} (hr : |r| ≤ S + 1) : coreBump2 S r = 1 := by
  have ⟨h1, h2⟩ := abs_le.1 hr
  unfold coreBump2
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem coreBump2_eq_zero {S r : ℝ} (hr : S + 2 ≤ |r|) : coreBump2 S r = 0 := by
  unfold coreBump2
  rcases le_abs.1 hr with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : S + 2 + r ≤ 0), mul_zero]

/-! ### `W^{k,2}` continuity of smooth families and embedded loop coordinates -/

/-- If `H : A × PlaneCoord → ℝ` is jointly `C^∞` on `A × PlaneCoord` (with `A` a normed space),
then on any bounded open set `U`, `chartSobolevENorm U k 2 (H (a, ·) - H (a₀, ·)) → 0` as `a → a₀`. -/
theorem smooth_family_enorm_tendsto {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (H : A × PlaneCoord → ℝ) (hH : ContDiff ℝ ∞ H) (k : ℕ)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U)) (a₀ : A)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, chartSobolevENorm U k 2 (fun y => H (a, y) - H (a₀, y)) < ENNReal.ofReal ε := by
  have hvol_lt : volume U < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) hUc.measure_lt_top
  set V_r : ℝ := (volume U).toReal + 1
  have hVr_pos : 0 < V_r := by dsimp [V_r]; linarith [ENNReal.toReal_nonneg (a := volume U)]
  set M_k : ℝ := ((chartMultiIndices k).card : ℝ) + 1
  have hMk_pos : 0 < M_k := by dsimp [M_k]; positivity
  set δ_unif : ℝ := ε / (M_k * Real.sqrt V_r)
  have hδu_pos : 0 < δ_unif := by positivity
  -- Each `chartWordDeriv (chartDirectionWord ab) (fun y => H (a, y)) y` is jointly continuous in `(a, y)`:
  have hword_cont : ∀ w : List PlaneCoord,
      ContDiff ℝ ∞ (fun p : A × PlaneCoord => chartWordDeriv w (fun y => H (p.1, y)) p.2) := by
    intro w
    induction w with
    | nil => exact hH
    | cons v w ih =>
      have heq : (fun p : A × PlaneCoord => chartWordDeriv (v :: w) (fun y => H (p.1, y)) p.2) =
          fun p => fderiv ℝ (fun q : A × PlaneCoord => chartWordDeriv w (fun y => H (q.1, y)) q.2) p (0, v) := by
        funext ⟨a, y⟩
        change fderiv ℝ (fun y' => chartWordDeriv w (fun z => H (a, z)) y') y v = _
        have h1 : HasFDerivAt (fun q : A × PlaneCoord => chartWordDeriv w (fun z => H (q.1, z)) q.2)
            (fderiv ℝ (fun q : A × PlaneCoord => chartWordDeriv w (fun z => H (q.1, z)) q.2) (a, y)) (a, y) :=
          (ih.differentiable (by simp) (a, y)).hasFDerivAt
        have h2 : HasFDerivAt (fun y' : PlaneCoord => (a, y')) (ContinuousLinearMap.inr ℝ A PlaneCoord) y :=
          (hasFDerivAt_const a y).prod (hasFDerivAt_id y)
        have hcomp : (fun y' : PlaneCoord => chartWordDeriv w (fun z => H (a, z)) y') =
            (fun q : A × PlaneCoord => chartWordDeriv w (fun z => H (q.1, z)) q.2) ∘ Prod.mk a := rfl
        rw [hcomp, (h1.comp y h2).fderiv]; rfl
      rw [heq]
      exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hall_ab : ∀ ab ∈ chartMultiIndices k,
      ∀ᶠ a in 𝓝 a₀, ∀ y ∈ closure U,
        |chartWordDeriv (chartDirectionWord ab) (fun z => H (a, z)) y -
          chartWordDeriv (chartDirectionWord ab) (fun z => H (a₀, z)) y| < δ_unif := by
    intro ab _
    have hc := (hword_cont (chartDirectionWord ab)).continuous
    refine hUc.eventually_forall_of_forall_eventually fun y _ => ?_
    have hca : ContinuousAt (fun p : A × PlaneCoord =>
        |chartWordDeriv (chartDirectionWord ab) (fun z => H (p.1, z)) p.2 -
          chartWordDeriv (chartDirectionWord ab) (fun z => H (a₀, z)) p.2|) (a₀, y) :=
      (hc.continuousAt.sub (hc.continuousAt.comp (continuousAt_const.prod continuousAt_snd))).abs
    exact hca.eventually (Iio_mem_nhds (by simpa using hδu_pos))
  have hall : ∀ᶠ a in 𝓝 a₀, ∀ ab ∈ chartMultiIndices k, ∀ y ∈ closure U,
      |chartWordDeriv (chartDirectionWord ab) (fun z => H (a, z)) y -
        chartWordDeriv (chartDirectionWord ab) (fun z => H (a₀, z)) y| < δ_unif :=
    (Filter.eventually_all_finset (chartMultiIndices k)).2 hall_ab
  refine hall.mono fun a ha => ?_
  have hdiff_sm : ContDiff ℝ ∞ (fun y : PlaneCoord => H (a, y) - H (a₀, y)) :=
    (hH.comp (contDiff_const.prod contDiff_id)).sub (hH.comp (contDiff_const.prod contDiff_id))
  have hword_sub : ∀ w : List PlaneCoord, ∀ y : PlaneCoord,
      chartWordDeriv w (fun z => H (a, z) - H (a₀, z)) y =
        chartWordDeriv w (fun z => H (a, z)) y - chartWordDeriv w (fun z => H (a₀, z)) y := by
    intro w
    induction w with
    | nil => intro y; rfl
    | cons v w ih =>
      intro y
      have heq : chartWordDeriv w (fun z => H (a, z) - H (a₀, z)) =
          fun z => chartWordDeriv w (fun x => H (a, x)) z - chartWordDeriv w (fun x => H (a₀, x)) z :=
        funext ih
      change fderiv ℝ (chartWordDeriv w (fun z => H (a, z) - H (a₀, z))) y v = _
      rw [heq]
      have hd1 : DifferentiableAt ℝ (chartWordDeriv w (fun z => H (a, z))) y :=
        (((hword_cont w).comp (contDiff_const.prod contDiff_id)).differentiable (by simp)) y
      have hd2 : DifferentiableAt ℝ (chartWordDeriv w (fun z => H (a₀, z))) y :=
        (((hword_cont w).comp (contDiff_const.prod contDiff_id)).differentiable (by simp)) y
      rw [fderiv_sub hd1 hd2]; rfl
  have hjet : HasChartWeakJet U k 2 (fun y => H (a, y) - H (a₀, y))
      (fun ab y => chartWordDeriv (chartDirectionWord ab) (fun z => H (a, z) - H (a₀, z)) y) := by
    intro ab hab
    have hwk := (smoothWordWeak hU hdiff_sm (chartDirectionWord ab)).2
    have hcont_ab : Continuous (chartWordDeriv (chartDirectionWord ab) (fun z => H (a, z) - H (a₀, z))) := by
      have heq : chartWordDeriv (chartDirectionWord ab) (fun z => H (a, z) - H (a₀, z)) =
          fun y => chartWordDeriv (chartDirectionWord ab) (fun z => H (a, z)) y -
            chartWordDeriv (chartDirectionWord ab) (fun z => H (a₀, z)) y := funext (hword_sub _)
      rw [heq]
      exact ((hword_cont _).continuous.comp (continuous_const.prod_mk continuous_id)).sub
        ((hword_cont _).continuous.comp (continuous_const.prod_mk continuous_id))
    refine ⟨hwk, ?_⟩
    -- Build `Memℒp` from boundedness on `closure U`:
    haveI : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
    refine Memℒp.of_bound hcont_ab.aestronglyMeasurable δ_unif ?_
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    rw [Real.norm_eq_abs, hword_sub]
    exact (ha ab hab y (subset_closure hy)).le
  -- Bound `chartSobolevENorm` via `enorm_le_sum_eLpNorm`:
  refine lt_of_le_of_lt (FloerModels.enorm_le_sum_eLpNorm hjet) ?_
  have hterm : ∀ ab ∈ chartMultiIndices k,
      eLpNorm (chartWordDeriv (chartDirectionWord ab) (fun z => H (a, z) - H (a₀, z))) 2 (volume.restrict U) ≤
        ENNReal.ofReal (δ_unif * Real.sqrt V_r) := by
    intro ab hab
    have h1 : eLpNorm (chartWordDeriv (chartDirectionWord ab) (fun z => H (a, z) - H (a₀, z))) 2 (volume.restrict U) ≤
        (volume.restrict U Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal δ_unif := by
      refine eLpNorm_le_of_ae_bound (C := δ_unif) ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
      rw [Real.norm_eq_abs, hword_sub]
      exact (ha ab hab y (subset_closure hy)).le
    refine h1.trans ?_
    rw [Measure.restrict_apply_univ, mul_comm, show ((2 : ℝ≥0∞).toReal)⁻¹ = 1 / (2 : ℝ) by norm_num]
    have hvol_le : volume U ≤ ENNReal.ofReal V_r := by
      rw [← ENNReal.ofReal_toReal hvol_lt.ne]
      exact ENNReal.ofReal_le_ofReal (by dsimp [V_r]; linarith)
    calc ENNReal.ofReal δ_unif * (volume U) ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal δ_unif * (ENNReal.ofReal V_r) ^ (1 / (2 : ℝ)) :=
          mul_le_mul_left' (ENNReal.rpow_le_rpow hvol_le (by norm_num)) _
      _ = ENNReal.ofReal (δ_unif * Real.sqrt V_r) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hVr_pos.le (by norm_num), ← Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_mul hδu_pos.le]
  calc ∑ ab ∈ chartMultiIndices k, eLpNorm _ 2 (volume.restrict U)
      ≤ ∑ _ab ∈ chartMultiIndices k, ENNReal.ofReal (δ_unif * Real.sqrt V_r) := Finset.sum_le_sum hterm
    _ = ((chartMultiIndices k).card : ℝ≥0∞) * ENNReal.ofReal (δ_unif * Real.sqrt V_r) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * (δ_unif * Real.sqrt V_r)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
        have hlt : ((chartMultiIndices k).card : ℝ) < M_k := by dsimp [M_k]; linarith
        have hprod : M_k * (δ_unif * Real.sqrt V_r) = ε := by
          dsimp [δ_unif]; field_simp [hMk_pos.ne', (Real.sqrt_pos.2 hVr_pos).ne']; ring
        nlinarith [mul_pos hδu_pos (Real.sqrt_pos.2 hVr_pos)]

private lemma isCompact_closure_ball_sm (x : PlaneCoord) (r : ℝ) :
    IsCompact (closure (ball x r)) :=
  (isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall

/-- Local `W^{k,2}` regularity and continuity of `s ↦ e ((γ s).map.outward true ·) i` on any
bounded open set `U` for a continuous Floer stage loop `γ` and smooth embedding `e`. -/
theorem emb_loop_sob_and_tendsto {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (γ : unitInterval → FloerStage T p q k δ R)
    (hγ : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ)
    (N : ℕ) (e : T.M → EuclideanSpace ℝ (Fin N))
    (he_sm : letI := T.σ.manifold; ContMDiff T.I (𝓡 N) ∞ e)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U)) :
    (∀ (s : unitInterval) (i : Fin N),
      IsChartSobolev U k 2 (fun y => e ((γ s).map.outward true y) i)) ∧
    (∀ (s₀ : unitInterval) (ε : ℝ), 0 < ε →
      ∀ᶠ s : unitInterval in 𝓝 s₀, ∀ i : Fin N,
        chartSobolevENorm U k 2
          (fun y => e ((γ s).map.outward true y) i - e ((γ s₀).map.outward true y) i) <
          ENNReal.ofReal ε) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hk4 : 4 ≤ k := by have := (γ 0).small.1; omega
  set d : ℕ := Module.finrank ℝ T.E
  let eE : T.E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun])
  -- Helper: for any `s₀`, cover `closure U` by balls on which `γ s` stays in a single chart `x_y`:
  have hloc : ∀ (s₀ : unitInterval) (y₀ : PlaneCoord), y₀ ∈ closure U →
      ∃ B : Set PlaneCoord, IsOpen B ∧ y₀ ∈ B ∧
        (∀ i : Fin N, IsChartSobolev B k 2 (fun y => e ((γ s₀).map.outward true y) i)) ∧
        (∀ α : ℝ, 0 < α → ∀ᶠ s : unitInterval in 𝓝 s₀, ∀ i : Fin N,
          chartSobolevENorm B k 2
            (fun y => e ((γ s).map.outward true y) i - e ((γ s₀).map.outward true y) i) <
            ENNReal.ofReal α) := by
    intro s₀ y₀ _
    set x := (γ s₀).map.outward true y₀
    have hpre_open : IsOpen ((fun z : unitInterval × PlaneCoord => (γ z.1).map.outward true z.2) ⁻¹'
        (extChartAt T.I x).source) :=
      (isOpen_extChartAt_source x).preimage (continuous_loop_outward γ hγ true)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hpre_open (s₀, y₀) (mem_extChartAt_source x)
    set U₀ := ball y₀ (ρ / 2); set B₀ := ball y₀ (ρ / 4)
    have hBU : IsChartRelCompact B₀ U₀ :=
      ⟨isCompact_closure_ball_sm y₀ (ρ / 4), fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
    set K_s : Set unitInterval := closedBall s₀ (ρ / 2)
    have hK_patch : ∀ s ∈ K_s, (γ s).map.inPatch x U₀ := fun s hs y hy => by
      rw [closure_ball y₀ (by positivity)] at hy
      have hmem : (s, y) ∈ ball (s₀, y₀) ρ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt ((mem_closedBall.1 hs).trans_lt (half_lt_self hρ))
          ((mem_closedBall.1 hy).trans_lt (half_lt_self hρ))
      exact hball hmem
    let W_Φ : Set (ℝ × (Fin d → ℝ)) := univ ×ˢ (eE.symm ⁻¹' (extChartAt T.I x).target)
    have hW_Φ : IsOpen W_Φ :=
      isOpen_univ.prod ((isOpen_extChartAt_target x).preimage eE.symm.continuous)
    let Φ : ℝ × (Fin d → ℝ) → Fin N → ℝ := fun p i =>
      e ((extChartAt T.I x).symm (eE.symm p.2)) i
    have hΦ : ContDiffOn ℝ ∞ Φ W_Φ := by
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) 𝓘(ℝ, T.E) ∞
          (fun p : ℝ × (Fin d → ℝ) => eE.symm p.2) W_Φ :=
        (eE.symm.contDiff.contMDiff.comp contMDiff_snd).contMDiffOn
      have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) T.I ∞
          (fun p : ℝ × (Fin d → ℝ) => (extChartAt T.I x).symm (eE.symm p.2)) W_Φ :=
        (contMDiffOn_extChartAt_symm x).comp h1 fun _ hp => hp.2
      have h3 := he_sm.comp_contMDiffOn h2
      have h4 : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin d → ℝ) => e ((extChartAt T.I x).symm (eE.symm p.2))) W_Φ := by
        have hrange : range (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℝ)) = univ := by
          ext ⟨a, b⟩; exact ⟨fun _ => mem_univ _, fun _ => ⟨(a, b), rfl⟩⟩
        have h := (contMDiffOn_iff.1 h3).2 (0, 0) 0
        simpa [extChartAt_prod, extChartAt_model_space_eq_id, hrange, Function.comp_def] using h
      exact contDiffOn_pi.2 fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp_contDiffOn h4
    have hcoord_joint : ContinuousOn (fun p : unitInterval × PlaneCoord =>
        (p.2 0, (γ p.1).map.coord x eE p.2)) (K_s ×ˢ closure U₀) := by
      refine ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn.prod ?_
      exact eE.continuous.comp_continuousOn
        ((continuousOn_extChartAt x).comp (continuous_loop_outward γ hγ true).continuousOn
          fun p hp => hK_patch p.1 hp.1 hp.2)
    set K_Φ : Set (ℝ × (Fin d → ℝ)) :=
      (fun p : unitInterval × PlaneCoord => (p.2 0, (γ p.1).map.coord x eE p.2)) '' (K_s ×ˢ closure U₀)
    have hK_Φ_comp : IsCompact K_Φ :=
      ((isCompact_closedBall s₀ (ρ / 2)).prod (isCompact_closure_ball_sm y₀ (ρ / 2))).image_of_continuousOn hcoord_joint
    have hK_Φ_sub : K_Φ ⊆ W_Φ := by
      rintro _ ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
      refine ⟨mem_univ _, ?_⟩
      change eE.symm (eE (extChartAt T.I x ((γ s).map.outward true y))) ∈ (extChartAt T.I x).target
      rw [eE.symm_apply_apply]
      exact (extChartAt T.I x).map_source (hK_patch s hs hy)
    have hpatch₀ : (γ s₀).map.inPatch x U₀ := hK_patch s₀ (mem_closedBall_self (by positivity))
    have hsob₀ : ∀ j : Fin d, IsChartSobolev U₀ k 2 (fun y => (γ s₀).map.coord x eE y j) :=
      (γ s₀).weighted.1 x U₀ isOpen_ball (isCompact_closure_ball_sm y₀ (ρ / 2)) hpatch₀ d eE
    have hRne : (∑ j : Fin d, chartSobolevENorm U₀ k 2 (fun y => (γ s₀).map.coord x eE y j)) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ => FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hsob₀ j)
    have hΦ_eq : ∀ s ∈ K_s, ∀ y ∈ B₀, ∀ i : Fin N,
        Φ (y 0, (γ s).map.coord x eE y) i = e ((γ s).map.outward true y) i := fun s hs y hy i => by
      simp only [Φ, FloerCylinderMap.coord, eE.symm_apply_apply]
      rw [(extChartAt T.I x).left_inv (hK_patch s hs (subset_closure (hBU.2 (subset_closure hy))))]
    have hB₀_sob : ∀ i : Fin N, IsChartSobolev B₀ k 2 (fun y => e ((γ s₀).map.outward true y) i) := by
      obtain ⟨_, _, hcomp⟩ := FloerEndMap.Tube.Comp.compositionGeneralBound
        d N k hk4 U₀ B₀ isOpen_ball isOpen_ball hBU W_Φ K_Φ hW_Φ hK_Φ_comp hK_Φ_sub Φ hΦ _ hRne
      have hres := (hcomp ((γ s₀).map.coord x eE)
        (continuous_snd.comp_continuousOn (hcoord_joint.comp (((continuous_const (y := s₀)).prod_mk continuous_id).continuousOn (s := U₀))
          fun y hy => ⟨mem_closedBall_self (by positivity), subset_closure hy⟩))
        (fun y hy => ⟨(s₀, y), ⟨mem_closedBall_self (by positivity), subset_closure hy⟩, rfl⟩) le_rfl).1
      intro i
      obtain ⟨G, hG⟩ := hres i
      refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      exact (hΦ_eq s₀ (mem_closedBall_self (by positivity)) y hy i).symm
    refine ⟨B₀, isOpen_ball, mem_ball_self (by positivity), hB₀_sob, fun α hα => ?_⟩
    obtain ⟨η, hη, hcomp⟩ := comp_enorm_tendsto hk4 isOpen_ball (isCompact_closure_ball_sm y₀ (ρ / 2))
      isOpen_ball hBU hW_Φ hK_Φ_comp hK_Φ_sub Φ hΦ ((γ s₀).map.coord x eE)
      (continuous_snd.comp_continuousOn (hcoord_joint.comp (((continuous_const (y := s₀)).prod_mk continuous_id).continuousOn (s := U₀))
        fun y hy => ⟨mem_closedBall_self (by positivity), subset_closure hy⟩))
      (fun y hy => ⟨(s₀, y), ⟨mem_closedBall_self (by positivity), subset_closure hy⟩, rfl⟩)
      hsob₀ hα
    set ε_c : ℝ := η / ((d : ℝ) + 1)
    have hε_c : 0 < ε_c := by positivity
    letI : TopologicalSpace (FloerPair T p q) :=
      TopologicalSpace.generateFrom {s | FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0 s}
    letI : TopologicalSpace (FloerStage T p q k δ R) := FloerStage.standard T p q k δ R
    have hbas : FloerBasic (T := T) (p := p) (q := q) k δ (fun _ => Set.univ) 0
        {z | z.2.inPatch x U₀ ∧ ∀ j : Fin d, chartSobolevENorm U₀ k 2
          (fun y => z.2.coord x eE y j - (γ s₀).map.coord x eE y j) < ENNReal.ofReal ε_c} :=
      FloerBasic.core (γ s₀).map (γ s₀).weighted x U₀ isOpen_ball (isCompact_closure_ball_sm y₀ (ρ / 2))
        hpatch₀ d eE ε_c hε_c
    have hWopen : IsOpen (γ ⁻¹' (FloerStage.view ⁻¹'
        {z | z.2.inPatch x U₀ ∧ ∀ j : Fin d, chartSobolevENorm U₀ k 2
          (fun y => z.2.coord x eE y j - (γ s₀).map.coord x eE y j) < ENNReal.ofReal ε_c})) :=
      (TopologicalSpace.isOpen_generateFrom_of_mem hbas).preimage (continuous_induced_rng.1 hγ)
    have hs₀W : s₀ ∈ γ ⁻¹' (FloerStage.view ⁻¹'
        {z | z.2.inPatch x U₀ ∧ ∀ j : Fin d, chartSobolevENorm U₀ k 2
          (fun y => z.2.coord x eE y j - (γ s₀).map.coord x eE y j) < ENNReal.ofReal ε_c}) := by
      refine ⟨hpatch₀, fun j => ?_⟩
      have h0 : (fun y => (γ s₀).map.coord x eE y j - (γ s₀).map.coord x eE y j) = fun _ => 0 := by funext y; simp
      rw [FloerStage.view, h0]
      have hjet : HasChartWeakJet U₀ k 2 (fun _ : PlaneCoord => (0 : ℝ)) (fun _ _ => 0) :=
        fun ab _ => ⟨FloerEndMap.Topo.word_zero U₀ _, Memℒp.zero⟩
      have hle := FloerEndMap.Tube.enorm_le_jet hjet
      have hpow0 : chartJetNormPow U₀ k 2 (fun _ _ => 0) = 0 := by unfold chartJetNormPow; simp
      rw [hpow0, ENNReal.zero_rpow_of_pos (by norm_num)] at hle
      exact lt_of_le_of_lt hle (ENNReal.ofReal_pos.2 hε_c)
    filter_upwards [closedBall_mem_nhds s₀ (half_pos hρ), hWopen.mem_nhds hs₀W] with s hsK hsW
    have hsum_le : ∑ j : Fin d, chartSobolevENorm U₀ k 2
        (fun y => (γ s).map.coord x eE y j - (γ s₀).map.coord x eE y j) ≤ ENNReal.ofReal η := by
      calc ∑ j : Fin d, _ ≤ ∑ _j : Fin d, ENNReal.ofReal ε_c := Finset.sum_le_sum fun j _ => (hsW.2 j).le
        _ = (d : ℝ≥0∞) * ENNReal.ofReal ε_c := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((d : ℝ) * ε_c) := by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal η := by
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp [ε_c]
            have h1 : (d : ℝ) ≤ (d : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
            have : (d : ℝ) * (η / ((d : ℝ) + 1)) ≤ ((d : ℝ) + 1) * (η / ((d : ℝ) + 1)) := by gcongr
            refine this.trans_eq ?_
            field_simp [(show (d : ℝ) + 1 ≠ 0 by positivity)]
    obtain ⟨_, hlt⟩ := hcomp ((γ s).map.coord x eE)
      (continuous_snd.comp_continuousOn (hcoord_joint.comp (((continuous_const (y := s)).prod_mk continuous_id).continuousOn (s := U₀))
        fun y hy => ⟨hsK, subset_closure hy⟩))
      (fun y hy => ⟨(s, y), ⟨hsK, subset_closure hy⟩, rfl⟩) hsum_le
    intro i
    have hae : (fun y => e ((γ s).map.outward true y) i - e ((γ s₀).map.outward true y) i) =ᵐ[volume.restrict B₀]
        fun y => Φ (y 0, (γ s).map.coord x eE y) i - Φ (y 0, (γ s₀).map.coord x eE y) i := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      rw [hΦ_eq s hsK y hy i, hΦ_eq s₀ (mem_closedBall_self (by positivity)) y hy i]
    have hcongr : chartSobolevENorm B₀ k 2
        (fun y => e ((γ s).map.outward true y) i - e ((γ s₀).map.outward true y) i) =
        chartSobolevENorm B₀ k 2
          (fun y => Φ (y 0, (γ s).map.coord x eE y) i - Φ (y 0, (γ s₀).map.coord x eE y) i) := by
      simp only [chartSobolevENorm, chartSobolevNormPow]
      congr 1; refine iInf_congr fun G => iInf_congr_Prop ?_ fun _ => rfl
      exact forall₂_congr fun ab _ => and_congr_left fun _ =>
        chartWeakDerivWord_congr B₀ (chartDirectionWord ab) hae (G ab)
    rw [hcongr]
    exact lt_of_le_of_lt (Finset.single_le_sum
      (f := fun i' => chartSobolevENorm B₀ k 2 (fun y => Φ (y 0, (γ s).map.coord x eE y) i' - Φ (y 0, (γ s₀).map.coord x eE y) i'))
      (fun _ _ => zero_le _) (Finset.mem_univ i)) hlt
  have hsob_all : ∀ (s₀ : unitInterval) (i : Fin N),
      IsChartSobolev U k 2 (fun y => e ((γ s₀).map.outward true y) i) := by
    intro s₀ i
    choose B hBopen hyB hBsob _ using hloc s₀
    obtain ⟨F, hFcov⟩ := hUc.elim_finite_subcover (fun q : closure U => B q.1 q.2)
      (fun q => hBopen q.1 q.2) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyB y hy⟩)
    have hUcov : U ⊆ ⋃ q : F, B q.1.1 q.1.2 := fun y hy => by
      obtain ⟨q, hqF, hyq⟩ := Set.mem_iUnion₂.1 (hFcov (subset_closure hy))
      exact Set.mem_iUnion.2 ⟨⟨q, hqF⟩, hyq⟩
    exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.finiteCover (↥F) U hU
      (fun q : F => B q.1.1 q.1.2) (fun q => hBopen q.1.1 q.1.2) hUcov
      k 2 FloerLinearization.Continuity.Norms.TgtPatch.two_exp
      (fun _ => fun y => e ((γ s₀).map.outward true y) i) (fun q => hBsob q.1.1 q.1.2 i)
      (fun y => e ((γ s₀).map.outward true y) i) (fun _ => EventuallyEq.rfl)).1
  refine ⟨hsob_all, fun s₀ ε hε => ?_⟩
  choose B hBopen hyB _ hBcont using hloc s₀
  obtain ⟨F, hFcov⟩ := hUc.elim_finite_subcover (fun q : closure U => B q.1 q.2)
    (fun q => hBopen q.1 q.2) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyB y hy⟩)
  have hUcov : U ⊆ ⋃ q : F, B q.1.1 q.1.2 := fun y hy => by
    obtain ⟨q, hqF, hyq⟩ := Set.mem_iUnion₂.1 (hFcov (subset_closure hy))
    exact Set.mem_iUnion.2 ⟨⟨q, hqF⟩, hyq⟩
  set M_cov : ℝ := ((chartMultiIndices k).card : ℝ) * (F.card : ℝ) + 1
  have hM_cov_pos : 0 < M_cov := by dsimp [M_cov]; positivity
  have hall_B : ∀ᶠ s : unitInterval in 𝓝 s₀, ∀ q : F, ∀ i : Fin N,
      chartSobolevENorm (B q.1.1 q.1.2) k 2
        (fun y => e ((γ s).map.outward true y) i - e ((γ s₀).map.outward true y) i) <
        ENNReal.ofReal (ε / M_cov) := by
    rw [Filter.eventually_all]
    intro q; exact hBcont q.1.1 q.1.2 (ε / M_cov) (div_pos hε hM_cov_pos)
  refine hall_B.mono fun s hs i => ?_
  have hsob_diff := FloerLinearization.Continuity.Norms.TgtPatch.sob_sub hU (hsob_all s i) (hsob_all s₀ i)
  have h1 := enorm_le_sum_cover hU (fun q : F => hBopen q.1.1 q.1.2) hUcov hsob_diff
  refine lt_of_le_of_lt h1 ?_
  have hsum : ∑ q : F, chartSobolevENorm (B q.1.1 q.1.2) k 2
      (fun y => e ((γ s).map.outward true y) i - e ((γ s₀).map.outward true y) i) ≤
      (F.card : ℝ≥0∞) * ENNReal.ofReal (ε / M_cov) := by
    calc ∑ q : F, _ ≤ ∑ _q : F, ENNReal.ofReal (ε / M_cov) := Finset.sum_le_sum fun q _ => (hs q i).le
      _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (ε / M_cov) := by simp [Finset.sum_const, nsmul_eq_mul]
  calc ((chartMultiIndices k).card : ℝ≥0∞) * ∑ q : F, _
      ≤ ((chartMultiIndices k).card : ℝ≥0∞) * ((F.card : ℝ≥0∞) * ENNReal.ofReal (ε / M_cov)) :=
        mul_le_mul_left' hsum _
    _ = ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * (F.card : ℝ) * (ε / M_cov)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    _ < ENNReal.ofReal ε := by
        refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
        have hlt : ((chartMultiIndices k).card : ℝ) * (F.card : ℝ) < M_cov := by dsimp [M_cov]; linarith
        calc ((chartMultiIndices k).card : ℝ) * (F.card : ℝ) * (ε / M_cov)
            < M_cov * (ε / M_cov) := mul_lt_mul_of_pos_right hlt (div_pos hε hM_cov_pos)
          _ = ε := mul_div_cancel₀ _ hM_cov_pos.ne'

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Deform
