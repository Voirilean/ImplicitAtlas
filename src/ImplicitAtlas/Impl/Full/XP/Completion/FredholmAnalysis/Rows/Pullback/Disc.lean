import ImplicitAtlas.Specs.Full.EL.WeightedInclusion
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

/-!
# Estimates on the unit disc, uniform up to the boundary

A second order Taylor formula averaged over `ball 0 (1/2)` bounds a `C²` function on the whole
unit disc by the `L²` masses of its derivatives of order at most two.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel

/-- The squared `L²` mass on the unit disc. -/
def sqD (g : PlaneCoord → ℝ) : ℝ≥0∞ := ∫⁻ z in bubbleDisc, ‖g z‖ₑ ^ 2

/-- The `j`-th partial derivative. -/
def dd (j : Fin 2) (u : PlaneCoord → ℝ) : PlaneCoord → ℝ := fun z => fderiv ℝ u z (planeDir j)

/-- Smooth of every finite order. -/
def Smooth (u : PlaneCoord → ℝ) : Prop := ∀ m : ℕ, ContDiff ℝ m u

theorem contDiff_dd {u : PlaneCoord → ℝ} {n : ℕ} (hu : ContDiff ℝ (n + 1 : ℕ) u) (j : Fin 2) :
    ContDiff ℝ n (dd j u) := by
  have h : ContDiff ℝ n (fderiv ℝ u) := hu.fderiv_right (by exact_mod_cast le_rfl)
  exact h.clm_apply contDiff_const

theorem Smooth.dd {u : PlaneCoord → ℝ} (hu : Smooth u) (j : Fin 2) : Smooth (dd j u) :=
  fun m => contDiff_dd (hu (m + 1)) j

theorem Smooth.iterate {u : PlaneCoord → ℝ} (hu : Smooth u) (j : Fin 2) :
    ∀ n : ℕ, Smooth ((Pullback.dd j)^[n] u)
  | 0 => hu
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (Smooth.iterate hu j n).dd j

theorem Smooth.continuous {u : PlaneCoord → ℝ} (hu : Smooth u) : Continuous u :=
  (hu 0).continuous

/-- The derivative of multi-index `(a, b)`. -/
def mD (a b : ℕ) (u : PlaneCoord → ℝ) : PlaneCoord → ℝ := (dd 0)^[a] ((dd 1)^[b] u)

theorem Smooth.mD {u : PlaneCoord → ℝ} (hu : Smooth u) (a b : ℕ) : Smooth (mD a b u) :=
  Smooth.iterate (Smooth.iterate hu 1 b) 0 a

theorem fderiv_dd_apply {u : PlaneCoord → ℝ} (hu : ContDiff ℝ 2 u) (j : Fin 2)
    (x v : PlaneCoord) :
    fderiv ℝ (dd j u) x v = fderiv ℝ (fderiv ℝ u) x v (planeDir j) := by
  have h : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl) x
  have := (h.hasFDerivAt.clm_apply (hasFDerivAt_const (planeDir j) x)).fderiv
  unfold dd
  rw [this]
  simp [ContinuousLinearMap.flip_apply]

theorem dd_comm {u : PlaneCoord → ℝ} (hu : ContDiff ℝ 2 u) (i j : Fin 2) :
    dd i (dd j u) = dd j (dd i u) := by
  funext x
  show fderiv ℝ (dd j u) x (planeDir i) = fderiv ℝ (dd i u) x (planeDir j)
  rw [fderiv_dd_apply hu, fderiv_dd_apply hu]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem dd0_mD (a b : ℕ) (u : PlaneCoord → ℝ) : dd 0 (mD a b u) = mD (a + 1) b u := by
  unfold mD
  rw [Function.iterate_succ_apply']

theorem dd1_mD {u : PlaneCoord → ℝ} (hu : Smooth u) (a b : ℕ) :
    dd 1 (mD a b u) = mD a (b + 1) u := by
  induction a with
  | zero =>
    show dd 1 ((dd 1)^[b] u) = (dd 1)^[b + 1] u
    rw [Function.iterate_succ_apply']
  | succ a ih =>
    rw [← dd0_mD a b u, dd_comm (Smooth.mD hu a b 2) 1 0, ih, dd0_mD]

theorem chartWordDeriv_replicate (j : Fin 2) (w : List PlaneCoord) (u : PlaneCoord → ℝ) :
    ∀ n : ℕ, chartWordDeriv (List.replicate n (planeDir j) ++ w) u
      = (dd j)^[n] (chartWordDeriv w u)
  | 0 => rfl
  | n + 1 => by
    rw [List.replicate_succ, List.cons_append, Function.iterate_succ_apply',
      ← chartWordDeriv_replicate j w u n]
    rfl

theorem chartWordDeriv_multi (ab : ℕ × ℕ) (u : PlaneCoord → ℝ) :
    chartWordDeriv (chartDirectionWord ab) u = mD ab.1 ab.2 u := by
  unfold chartDirectionWord mD
  rw [chartWordDeriv_replicate]
  congr 1
  have h := chartWordDeriv_replicate 1 [] u ab.2
  rwa [List.append_nil] at h

theorem cauchy_schwarz {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (⟨one_lt_two, by norm_num⟩ : Real.IsConjExponent 2 2) hf
    (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  have h2 := pow_le_pow_left' h 2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow]
  have key : ∀ z : ℝ≥0∞, (z ^ (1 / (2 : ℝ))) ^ 2 = z := fun z => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [key, key, mul_comm]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.rpow_two]

theorem lintegral_comp_affine {a : ℝ} (ha : 0 < a) (b : PlaneCoord) {Φ : PlaneCoord → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ y, Φ (a • y + b) ∂volume = ENNReal.ofReal ((a ^ 2)⁻¹) * ∫⁻ z, Φ z ∂volume := by
  have h1 : Measurable fun w : PlaneCoord => Φ (w + b) := hΦ.comp (measurable_add_const b)
  have h2 := lintegral_map (μ := volume) h1 (measurable_const_smul a)
  rw [Measure.map_addHaar_smul volume ha.ne', lintegral_smul_measure,
    lintegral_add_right_eq_self] at h2
  rw [← h2, finrank_euclideanSpace_fin, abs_of_nonneg (by positivity)]

/-- Second order Taylor formula along a segment. -/
theorem taylor_two {u : PlaneCoord → ℝ} (hu : ContDiff ℝ 2 u) (x y : PlaneCoord) :
    u x = u y + fderiv ℝ u y (x - y) +
      ∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ u) (y + t • (x - y)) (x - y) (x - y) := by
  set h := x - y with hh
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => y + s • h) h t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const h).const_add y
  set g1 : ℝ → ℝ := fun t => fderiv ℝ u (y + t • h) h with hg1
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => u (y + s • h)) (g1 t) t := fun t =>
    ((hu.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hg' : ∀ t : ℝ, HasDerivAt g1 (fderiv ℝ (fderiv ℝ u) (y + t • h) h h) t := by
    intro t
    have hc := ((h1.differentiable le_rfl) (y + t • h)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have := hc.clm_apply (hasDerivAt_const t h)
    simpa [hg1, Function.comp_def] using this
  have hG : ∀ t : ℝ, HasDerivAt (fun s => (1 - s) * g1 s + u (y + s • h))
      ((1 - t) * fderiv ℝ (fderiv ℝ u) (y + t • h) h h) t := by
    intro t
    have := (((hasDerivAt_id t).const_sub 1).mul (hg' t)).add (hg t)
    refine this.congr_deriv ?_
    simp only [id_eq]
    ring
  have hcont : Continuous fun t : ℝ =>
      (1 - t) * fderiv ℝ (fderiv ℝ u) (y + t • h) h h := by
    have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) := h1.continuous_fderiv le_rfl
    exact (continuous_const.sub continuous_id).mul
      (((h2.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).clm_apply continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)
    (hcont.intervalIntegrable _ _)]
  have hx : y + (1 : ℝ) • h = x := by rw [one_smul, hh, add_sub_cancel]
  simp only [sub_self, zero_mul, zero_add, sub_zero, one_mul, zero_smul, add_zero, hg1, hx]
  ring

theorem coord_le_norm (h : PlaneCoord) (i : Fin 2) : |h i| ≤ ‖h‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun i => ‖h i‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa only [Real.norm_eq_abs, sq_abs] using this

theorem eq_sum_planeDir (h : PlaneCoord) : h = h 0 • planeDir 0 + h 1 • planeDir 1 := by
  ext i
  fin_cases i <;> simp [planeDir]

theorem fderiv_le {u : PlaneCoord → ℝ} (y h : PlaneCoord) (hh : ‖h‖ ≤ 2) :
    |fderiv ℝ u y h| ≤ 2 * (|dd 0 u y| + |dd 1 u y|) := by
  have e : fderiv ℝ u y h = h 0 * dd 0 u y + h 1 * dd 1 u y := by
    conv_lhs => rw [eq_sum_planeDir h]
    rw [map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
    rfl
  have h0 := (coord_le_norm h 0).trans hh
  have h1 := (coord_le_norm h 1).trans hh
  rw [e, mul_add]
  refine (abs_add _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

theorem fderiv2_le {u : PlaneCoord → ℝ} (hu : ContDiff ℝ 2 u) (w h : PlaneCoord) (hh : ‖h‖ ≤ 2) :
    |fderiv ℝ (fderiv ℝ u) w h h| ≤ 4 * ∑ i : Fin 2, ∑ j : Fin 2, |dd i (dd j u) w| := by
  have e : fderiv ℝ (fderiv ℝ u) w h h
      = ∑ i : Fin 2, ∑ j : Fin 2, (h i * h j) * dd i (dd j u) w := by
    have e1 : ∀ i j : Fin 2, fderiv ℝ (fderiv ℝ u) w (planeDir i) (planeDir j)
        = dd i (dd j u) w := fun i j => (fderiv_dd_apply hu j w (planeDir i)).symm
    conv_lhs => rw [eq_sum_planeDir h]
    simp only [map_add, _root_.map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, e1, Fin.sum_univ_two]
    ring
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h0 := (coord_le_norm h i).trans hh
  have h1 := (coord_le_norm h j).trans hh
  nlinarith [abs_nonneg (h i), abs_nonneg (h j)]

theorem sq_ofReal_abs {g : PlaneCoord → ℝ} :
    ∫⁻ z in bubbleDisc, ENNReal.ofReal (g z ^ 2) = sqD g := by
  refine lintegral_congr fun z => ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **Sup estimate on the disc**, uniform up to the boundary. -/
theorem sup_estimate : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ u : PlaneCoord → ℝ, Smooth u → ∀ x ∈ bubbleDisc,
    ‖u x‖ₑ ^ 2 ≤ C * (sqD u + ∑ j : Fin 2, sqD (dd j u)
      + ∑ i : Fin 2, ∑ j : Fin 2, sqD (dd i (dd j u))) := by
  refine ⟨1000, by norm_num, fun u hu x hx => ?_⟩
  have hx1 : ‖x‖ < 1 := by simpa [bubbleDisc] using hx
  set B : Set PlaneCoord := ball 0 (1 / 2) with hB
  have hBD : B ⊆ bubbleDisc := ball_subset_ball (by norm_num)
  set P : PlaneCoord → ℝ := fun y => |u y| + 2 * (|dd 0 u y| + |dd 1 u y|) with hP
  set Q : PlaneCoord → ℝ := fun w => ∑ i : Fin 2, ∑ j : Fin 2, |dd i (dd j u) w| with hQ
  have hu0 : Continuous u := hu.continuous
  have hu1 : ∀ j, Continuous (dd j u) := fun j => (hu.dd j).continuous
  have hu2 : ∀ i j, Continuous (dd i (dd j u)) := fun i j => ((hu.dd j).dd i).continuous
  have hPc : Continuous P :=
    hu0.abs.add (continuous_const.mul ((hu1 0).abs.add (hu1 1).abs))
  have hQc : Continuous Q :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (hu2 i j).abs
  have hPn : ∀ y, 0 ≤ P y := fun y => by positivity
  have hQn : ∀ y, 0 ≤ Q y := fun y =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- pointwise Taylor bound
  have point : ∀ y ∈ B, ENNReal.ofReal |u x| ≤ ENNReal.ofReal (P y)
      + 4 * ∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (1 - t) * ENNReal.ofReal (Q ((1 - t) • y + t • x)) := by
    intro y hy
    have hy1 : ‖y‖ < 1 / 2 := by simpa [hB] using hy
    have hh : ‖x - y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have hseg : ∀ t : ℝ, y + t • (x - y) = (1 - t) • y + t • x := fun t => by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hcont : Continuous fun t : ℝ => (1 - t) * Q ((1 - t) • y + t • x) :=
      (continuous_const.sub continuous_id).mul (hQc.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)))
    have hreal : |u x| ≤ P y + 4 * ∫ t in (0 : ℝ)..1, (1 - t) * Q ((1 - t) • y + t • x) := by
      have htay := taylor_two (hu 2) x y
      have h1 := fderiv_le (u := u) y (x - y) hh
      have hbc : Continuous fun t : ℝ =>
          (1 - t) * fderiv ℝ (fderiv ℝ u) (y + t • (x - y)) (x - y) (x - y) := by
        have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
          ((hu 2).fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl
        exact (continuous_const.sub continuous_id).mul
          (((h2.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
            continuous_const).clm_apply continuous_const)
      have h2 : |∫ t in (0 : ℝ)..1,
            (1 - t) * fderiv ℝ (fderiv ℝ u) (y + t • (x - y)) (x - y) (x - y)|
          ≤ 4 * ∫ t in (0 : ℝ)..1, (1 - t) * Q ((1 - t) • y + t • x) := by
        rw [← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
        refine intervalIntegral.integral_mono_on zero_le_one (hbc.abs.intervalIntegrable _ _)
          ((continuous_const.mul hcont).intervalIntegrable _ _) (fun t ht => ?_)
        have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
        rw [abs_mul, abs_of_nonneg ht1, hseg t]
        have := fderiv2_le (hu 2) ((1 - t) • y + t • x) (x - y) hh
        calc (1 - t) * |fderiv ℝ (fderiv ℝ u) ((1 - t) • y + t • x) (x - y) (x - y)|
            ≤ (1 - t) * (4 * Q ((1 - t) • y + t • x)) := mul_le_mul_of_nonneg_left this ht1
          _ = 4 * ((1 - t) * Q ((1 - t) • y + t • x)) := by ring
      calc |u x| = |u y + fderiv ℝ u y (x - y) + ∫ t in (0 : ℝ)..1,
            (1 - t) * fderiv ℝ (fderiv ℝ u) (y + t • (x - y)) (x - y) (x - y)| := by rw [← htay]
        _ ≤ |u y| + |fderiv ℝ u y (x - y)| + |∫ t in (0 : ℝ)..1,
            (1 - t) * fderiv ℝ (fderiv ℝ u) (y + t • (x - y)) (x - y) (x - y)| :=
          (abs_add _ _).trans (add_le_add_right (abs_add _ _) _)
        _ ≤ P y + 4 * ∫ t in (0 : ℝ)..1, (1 - t) * Q ((1 - t) • y + t • x) := by
          rw [hP]; dsimp only; linarith
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
        fun t => (1 - t) * Q ((1 - t) • y + t • x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (by linarith [ht.2]) (hQn _)
    have hconv : ENNReal.ofReal (∫ t in (0 : ℝ)..1, (1 - t) * Q ((1 - t) • y + t • x))
        = ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (1 - t) * ENNReal.ofReal (Q ((1 - t) • y + t • x)) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc hnn]
      refine setLIntegral_congr_fun measurableSet_Ioc (ae_of_all _ fun t ht => ?_)
      exact ENNReal.ofReal_mul (by linarith [ht.2])
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    refine (ENNReal.ofReal_add_le).trans (add_le_add_left (le_of_eq ?_) _)
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hconv]
  -- integrate over `B`
  set T : ℝ≥0∞ := ∫⁻ w in bubbleDisc, ENNReal.ofReal (Q w) ^ 2 with hT
  set m : ℝ≥0∞ := T ^ (1 / (2 : ℝ)) with hm
  have hm2 : m ^ 2 = T := by
    rw [hm, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hQm : Measurable fun w => ENNReal.ofReal (Q w) := hQc.measurable.ennreal_ofReal
  have inner : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫⁻ y in B, ENNReal.ofReal (Q ((1 - t) • y + t • x))
        ≤ ENNReal.ofReal (((1 - t) ^ 2)⁻¹) * (ENNReal.ofReal (1 - t) * m) := by
    intro t ht
    have ha : 0 < 1 - t := by linarith [ht.2]
    set S : Set PlaneCoord := ball (t • x) ((1 - t) / 2) with hS
    have hSD : S ⊆ bubbleDisc := by
      refine ball_subset_ball' ?_
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1.le]
      have := mul_le_mul_of_nonneg_left hx1.le ht.1.le
      linarith
    have hind : ∀ y, B.indicator (fun y => ENNReal.ofReal (Q ((1 - t) • y + t • x))) y
        = S.indicator (fun w => ENNReal.ofReal (Q w)) ((1 - t) • y + t • x) := by
      intro y
      have hiff : y ∈ B ↔ (1 - t) • y + t • x ∈ S := by
        rw [hB, hS, mem_ball_zero_iff, mem_ball, dist_eq_norm, add_sub_cancel_right,
          norm_smul, Real.norm_of_nonneg ha.le]
        constructor
        · intro h
          have := mul_lt_mul_of_pos_left h ha
          linarith
        · intro h
          have h' : (1 - t) * ‖y‖ < (1 - t) * (1 / 2) := by linarith
          exact lt_of_mul_lt_mul_left h' ha.le
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy, indicator_of_mem (hiff.1 hy)]
      · rw [indicator_of_not_mem hy, indicator_of_not_mem (fun h => hy (hiff.2 h))]
    have hcs : (∫⁻ w in S, ENNReal.ofReal (Q w)) ≤ ENNReal.ofReal (1 - t) * m := by
      refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
      rw [ENNReal.rpow_two, ENNReal.rpow_two]
      refine (cauchy_schwarz (volume.restrict S) hQm.aemeasurable).trans ?_
      rw [mul_pow, hm2, Measure.restrict_apply_univ]
      refine mul_le_mul' ?_ (lintegral_mono_set hSD)
      rw [hS, EuclideanSpace.volume_ball_fin_two]
      rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow ha.le,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [Real.pi_le_four, sq_nonneg (1 - t), Real.pi_pos]
    rw [← lintegral_indicator measurableSet_ball, lintegral_congr hind,
      lintegral_comp_affine ha (t • x) (hQm.indicator measurableSet_ball),
      lintegral_indicator measurableSet_ball]
    exact mul_le_mul_left' hcs _
  have hswapm : AEMeasurable (Function.uncurry fun (y : PlaneCoord) (t : ℝ) =>
      ENNReal.ofReal (1 - t) * ENNReal.ofReal (Q ((1 - t) • y + t • x)))
      ((volume.restrict B).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    refine Measurable.aemeasurable ?_
    refine ((measurable_const.sub measurable_snd).ennreal_ofReal).mul (hQm.comp ?_)
    exact (((continuous_const.sub continuous_snd).smul continuous_fst).add
      (continuous_snd.smul continuous_const)).measurable
  have dbl : ∫⁻ y in B, ∫⁻ t in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (1 - t) * ENNReal.ofReal (Q ((1 - t) • y + t • x)) ≤ m := by
    rw [lintegral_lintegral_swap hswapm]
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    have hle : ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in B,
        ENNReal.ofReal (1 - t) * ENNReal.ofReal (Q ((1 - t) • y + t • x))
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, m := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with t ht
      have ha : 0 < 1 - t := by linarith [ht.2]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_left' (inner t ht) _).trans (le_of_eq ?_)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul (by positivity)]
      have e : (1 - t) * ((1 - t) ^ 2)⁻¹ * (1 - t) = 1 := by
        field_simp
        ring
      rw [e, ENNReal.ofReal_one, one_mul]
    refine hle.trans ?_
    rw [setLIntegral_const, Real.volume_Ioc]
    simp
  have hvolB : volume B = ENNReal.ofReal (Real.pi / 4) := by
    rw [hB, EuclideanSpace.volume_ball_fin_two]
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hPm : Measurable fun w => ENNReal.ofReal (P w) := hPc.measurable.ennreal_ofReal
  set R : ℝ≥0∞ := ∫⁻ w in bubbleDisc, ENNReal.ofReal (P w) ^ 2 with hR
  set p : ℝ≥0∞ := R ^ (1 / (2 : ℝ)) with hp
  have hp2 : p ^ 2 = R := by
    rw [hp, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hPint : ∫⁻ y in B, ENNReal.ofReal (P y) ≤ p := by
    refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
    rw [ENNReal.rpow_two, ENNReal.rpow_two]
    refine (cauchy_schwarz (volume.restrict B) hPm.aemeasurable).trans ?_
    rw [hp2, Measure.restrict_apply_univ, hvolB]
    refine (mul_le_mul' ?_ (lintegral_mono_set hBD)).trans (one_mul _).le
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_le_four])
  have total : ENNReal.ofReal |u x| * volume B ≤ p + 4 * m := by
    have h1 : ∫⁻ _ in B, ENNReal.ofReal |u x| ≤ ∫⁻ y in B, (ENNReal.ofReal (P y)
        + 4 * ∫⁻ t in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (1 - t) * ENNReal.ofReal (Q ((1 - t) • y + t • x))) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact point y hy
    rw [setLIntegral_const, lintegral_add_left hPm, lintegral_const_mul' _ _ (by norm_num)] at h1
    exact h1.trans (add_le_add hPint (mul_le_mul_left' dbl _))
  have half : ENNReal.ofReal |u x| ≤ 2 * (p + 4 * m) := by
    have h2 : (1 : ℝ≥0∞) ≤ 2 * volume B := by
      rw [hvolB, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
    calc ENNReal.ofReal |u x| = ENNReal.ofReal |u x| * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal |u x| * (2 * volume B) := mul_le_mul_left' h2 _
      _ = 2 * (ENNReal.ofReal |u x| * volume B) := by ring
      _ ≤ 2 * (p + 4 * m) := mul_le_mul_left' total _
  have addsq : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    intro a b
    have := ENNReal.rpow_add_le_mul_rpow_add_rpow a b (p := 2) (by norm_num)
    norm_num at this
    exact this
  have hRle : R ≤ 12 * (sqD u + ∑ j : Fin 2, sqD (dd j u)) := by
    have hpt : ∀ w, ENNReal.ofReal (P w) ^ 2 ≤ 12 * (ENNReal.ofReal (u w ^ 2)
        + (ENNReal.ofReal (dd 0 u w ^ 2) + ENNReal.ofReal (dd 1 u w ^ 2))) := by
      intro w
      rw [← ENNReal.ofReal_pow (hPn w), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hP]
      dsimp only
      rw [← sq_abs (u w), ← sq_abs (dd 0 u w), ← sq_abs (dd 1 u w)]
      nlinarith [sq_nonneg (|u w| - 2 * |dd 0 u w|), sq_nonneg (|u w| - 2 * |dd 1 u w|),
        sq_nonneg (|dd 0 u w| - |dd 1 u w|), abs_nonneg (u w)]
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    have m0 : Measurable fun w => ENNReal.ofReal (u w ^ 2) :=
      (hu0.pow 2).measurable.ennreal_ofReal
    have m1 : ∀ j, Measurable fun w => ENNReal.ofReal (dd j u w ^ 2) := fun j =>
      ((hu1 j).pow 2).measurable.ennreal_ofReal
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left m0,
      lintegral_add_left (m1 0), sq_ofReal_abs, sq_ofReal_abs, sq_ofReal_abs, Fin.sum_univ_two]
  have hTle : T ≤ 4 * ∑ i : Fin 2, ∑ j : Fin 2, sqD (dd i (dd j u)) := by
    have hpt : ∀ w, ENNReal.ofReal (Q w) ^ 2 ≤ 4 * ((ENNReal.ofReal (dd 0 (dd 0 u) w ^ 2)
        + ENNReal.ofReal (dd 0 (dd 1 u) w ^ 2)) + (ENNReal.ofReal (dd 1 (dd 0 u) w ^ 2)
        + ENNReal.ofReal (dd 1 (dd 1 u) w ^ 2))) := by
      intro w
      rw [← ENNReal.ofReal_pow (hQn w), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hQ]
      simp only [Fin.sum_univ_two]
      rw [← sq_abs (dd 0 (dd 0 u) w), ← sq_abs (dd 0 (dd 1 u) w), ← sq_abs (dd 1 (dd 0 u) w),
        ← sq_abs (dd 1 (dd 1 u) w)]
      nlinarith [sq_nonneg (|dd 0 (dd 0 u) w| - |dd 0 (dd 1 u) w|),
        sq_nonneg (|dd 0 (dd 0 u) w| - |dd 1 (dd 0 u) w|),
        sq_nonneg (|dd 0 (dd 0 u) w| - |dd 1 (dd 1 u) w|),
        sq_nonneg (|dd 0 (dd 1 u) w| - |dd 1 (dd 0 u) w|),
        sq_nonneg (|dd 0 (dd 1 u) w| - |dd 1 (dd 1 u) w|),
        sq_nonneg (|dd 1 (dd 0 u) w| - |dd 1 (dd 1 u) w|)]
    refine (lintegral_mono hpt).trans (le_of_eq ?_)
    have m2 : ∀ i j, Measurable fun w => ENNReal.ofReal (dd i (dd j u) w ^ 2) := fun i j =>
      ((hu2 i j).pow 2).measurable.ennreal_ofReal
    rw [lintegral_const_mul' _ _ (by norm_num),
      lintegral_add_left (show Measurable fun w => ENNReal.ofReal (dd 0 (dd 0 u) w ^ 2)
        + ENNReal.ofReal (dd 0 (dd 1 u) w ^ 2) from (m2 0 0).add (m2 0 1)),
      lintegral_add_left (m2 0 0), lintegral_add_left (m2 1 0), sq_ofReal_abs, sq_ofReal_abs,
      sq_ofReal_abs, sq_ofReal_abs]
    simp only [Fin.sum_univ_two]
  set A := sqD u + ∑ j : Fin 2, sqD (dd j u) with hA
  set Bs := ∑ i : Fin 2, ∑ j : Fin 2, sqD (dd i (dd j u)) with hBs
  have h4m : (4 * m) ^ 2 = 16 * T := by
    rw [mul_pow, hm2]
    norm_num
  calc ‖u x‖ₑ ^ 2 = ENNReal.ofReal |u x| ^ 2 := by rw [Real.enorm_eq_ofReal_abs]
    _ ≤ (2 * (p + 4 * m)) ^ 2 := pow_le_pow_left' half 2
    _ = 4 * (p + 4 * m) ^ 2 := by rw [mul_pow]; norm_num
    _ ≤ 4 * (2 * (p ^ 2 + (4 * m) ^ 2)) := mul_le_mul_left' (addsq _ _) _
    _ = 8 * R + 128 * T := by rw [hp2, h4m]; ring
    _ ≤ 8 * (12 * A) + 128 * (4 * Bs) :=
      add_le_add (mul_le_mul_left' hRle _) (mul_le_mul_left' hTle _)
    _ = 96 * A + 512 * Bs := by ring
    _ ≤ 1000 * A + 1000 * Bs :=
      add_le_add (mul_le_mul_right' (by norm_num) _) (mul_le_mul_right' (by norm_num) _)
    _ = 1000 * (A + Bs) := by ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback
end
