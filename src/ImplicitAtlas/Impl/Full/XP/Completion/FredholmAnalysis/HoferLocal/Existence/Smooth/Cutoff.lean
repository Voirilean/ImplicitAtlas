import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Gluing
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.SmoothHomotopy
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Ends
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.General
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Locality.Basic
import ImplicitAtlas.Impl.Full.EL.FloerCompactify

/-!
# Stage 1: Continuous cutoff deformation to an end-constant weighted cylinder map

Given any `s : FloerStage T p q k δ R`, constructs a continuous path
`γ₁ : unitInterval → FloerStage T p q k δ R` in `FloerStage.standard` with constant
`path = s.path`, `γ₁ 0 = s`, preserving `floerRelativeClass`, and ending at a weighted
map `s₁.map` that agrees identically with `p.loop` / `q.loop` for `|y 1| ≥ S₁`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal

/-! ### Smooth transition derivative bounds -/

private theorem iteratedDeriv_const_succ (m : ℕ) (c s : ℝ) :
    iteratedDeriv (m + 1) (fun _ : ℝ => c) s = 0 := by
  induction m generalizing s with
  | zero => simp [iteratedDeriv_succ]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv (m + 1) (fun _ : ℝ => c) = fun _ => 0 := funext ih
    rw [hfun, deriv_const]

theorem smoothTransition_iteratedDeriv_bounded (L : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, ‖iteratedDeriv m (fun r => Real.smoothTransition (r - L)) s‖ ≤ C := by
  let χ : ℝ → ℝ := fun r => Real.smoothTransition (r - L)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  cases m with
  | zero =>
    refine ⟨1, fun s => ?_⟩
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  | succ m =>
    have hcont : Continuous (iteratedDeriv (m + 1) χ) :=
      (hχ.continuous_iteratedDeriv (m + 1) (by exact_mod_cast le_top))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := L) (b := L + 1)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, fun s => ?_⟩
    by_cases hs1 : s < L
    · have hev : χ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hs1] with r hr
        exact Real.smoothTransition.zero_of_nonpos (by linarith [mem_Iio.1 hr])
      rw [hev.iteratedDeriv_eq (m + 1), iteratedDeriv_const_succ, norm_zero]
      exact le_max_right C 0
    · by_cases hs2 : L + 1 < s
      · have hev : χ =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hs2] with r hr
          exact Real.smoothTransition.one_of_one_le (by linarith [mem_Ioi.1 hr])
        rw [hev.iteratedDeriv_eq (m + 1), iteratedDeriv_const_succ, norm_zero]
        exact le_max_right C 0
      · exact (hC s ⟨not_lt.1 hs1, not_lt.1 hs2⟩).trans (le_max_left C 0)

private lemma isCompact_closure_ball (x : PlaneCoord) (r : ℝ) :
    IsCompact (closure (ball x r)) :=
  (isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall

private theorem chartSobolevENorm_congr_ae {U : Set PlaneCoord} {k : ℕ} {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevENorm U k 2 f = chartSobolevENorm U k 2 g := by
  simp only [chartSobolevENorm, chartSobolevNormPow]
  congr 1
  refine iInf_congr fun G => iInf_congr_Prop ?_ fun _ => rfl
  exact forall₂_congr fun ab _ => and_congr_left fun _ =>
    chartWeakDerivWord_congr U (chartDirectionWord ab) h (G ab)

private theorem chartSobolevENorm_const_mul_le {U : Set PlaneCoord} {k : ℕ} (c : ℝ)
    (f : PlaneCoord → ℝ) :
    chartSobolevENorm U k 2 (fun y => c * f y) ≤
      ENNReal.ofReal |c| * chartSobolevENorm U k 2 f := by
  by_cases hc : c = 0
  · subst hc
    have h0 : chartSobolevENorm U k 2 (fun _ : PlaneCoord => (0 : ℝ)) = 0 := by
      refine le_antisymm ?_ (zero_le _)
      have hw : HasChartWeakJet U k 2 (fun _ : PlaneCoord => (0 : ℝ)) (fun _ _ => 0) :=
        fun ab _ => ⟨chartWeakDerivWord_zero U (chartDirectionWord ab) EventuallyEq.rfl, Memℒp.zero⟩
      exact (FloerModels.enorm_le_sum_eLpNorm hw).trans (by simp)
    simp [h0]
  · have hsmul_w : ∀ (w : List PlaneCoord) (g h : PlaneCoord → ℝ),
        chartWeakDerivWord U w g h →
        chartWeakDerivWord U w (fun y => c * g y) (fun y => c * h y) := by
      intro w
      induction w with
      | nil => intro g h hgh; filter_upwards [hgh] with y hy; simp [hy]
      | cons v w ih =>
        intro g h ⟨h0, hw, hd⟩
        refine ⟨fun y => c * h0 y, ih g h0 hw, ?_⟩
        refine ⟨fun x hx => let ⟨s, hs, hsf⟩ := hd.1 x hx; ⟨s, hs, hsf.const_mul c⟩,
          fun x hx => let ⟨s, hs, hsf⟩ := hd.2.1 x hx; ⟨s, hs, hsf.const_mul c⟩, fun φ hφ => ?_⟩
        have h1 : (fun x => c * h0 x * fderiv ℝ φ x v) = fun x => c * (h0 x * fderiv ℝ φ x v) := by ext x; ring
        have h2 : (fun x => c * h x * φ x) = fun x => c * (h x * φ x) := by ext x; ring
        rw [h1, h2, integral_mul_left, integral_mul_left, hd.2.2 φ hφ, mul_neg]
    have hc_pos : 0 < |c| := abs_pos.2 hc
    have ha0 : ENNReal.ofReal |c| ^ (2 : ℝ) ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hc_pos) ENNReal.ofReal_ne_top).ne'
    have hatop : ENNReal.ofReal |c| ^ (2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hpow : chartSobolevNormPow U k 2 (fun y => c * f y) ≤
        ENNReal.ofReal |c| ^ (2 : ℝ) * chartSobolevNormPow U k 2 f := by
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop)]
      refine le_iInf fun G => le_iInf fun hG => ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl ha0) (Or.inl hatop), mul_comm]
      have hGsm : HasChartWeakJet U k 2 (fun y => c * f y) (fun ab y => c * G ab y) :=
        fun ab hab => ⟨hsmul_w _ _ _ (hG ab hab).1, (hG ab hab).2.const_mul c⟩
      refine le_trans (iInf_le _ (fun ab y => c * G ab y))
        (le_trans (iInf_le _ hGsm) (le_of_eq ?_))
      simp only [chartJetNormPow, ENNReal.toReal_ofNat]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [← lintegral_const_mul' _ _ hatop]
      refine lintegral_congr fun y => ?_
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      congr 1
      change (‖c * G ab y‖₊ : ℝ≥0∞) = ENNReal.ofReal |c| * (‖G ab y‖₊ : ℝ≥0∞)
      rw [nnnorm_mul, ENNReal.coe_mul, ← Real.enorm_eq_ofReal_abs, enorm_eq_nnnorm]
    simp only [chartSobolevENorm, ENNReal.toReal_ofNat]
    calc chartSobolevNormPow U k 2 (fun y => c * f y) ^ ((1 : ℝ) / 2)
        ≤ (ENNReal.ofReal |c| ^ (2 : ℝ) * chartSobolevNormPow U k 2 f) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow hpow (by norm_num)
      _ = ENNReal.ofReal |c| * chartSobolevNormPow U k 2 f ^ ((1 : ℝ) / 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

private theorem contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.1 ih).2

private theorem iteratedDeriv_const_mul_smooth (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (s : ℝ) :
    iteratedDeriv m (fun y => c * f y) s = c * iteratedDeriv m f s := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun y => c * f y) = fun y => c * iteratedDeriv m f y := funext ih
    rw [hfun, deriv_const_mul c ((contDiff_iteratedDeriv_infty hf m).differentiable (by simp) s)]

theorem one_sub_mul_smoothTransition_bounded (L τ : ℝ) (m : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, ‖iteratedDeriv m (fun r => 1 - τ * Real.smoothTransition (r - L)) s‖ ≤ C := by
  obtain ⟨C, hC⟩ := smoothTransition_iteratedDeriv_bounded L m
  have hχ : ContDiff ℝ ∞ (fun r => Real.smoothTransition (r - L)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  cases m with
  | zero =>
    refine ⟨1 + |τ| * max C 0, fun s => ?_⟩
    rw [iteratedDeriv_zero]
    have h0 := hC s
    rw [iteratedDeriv_zero] at h0
    calc ‖1 - τ * Real.smoothTransition (s - L)‖
        ≤ ‖(1 : ℝ)‖ + ‖τ * Real.smoothTransition (s - L)‖ := norm_sub_le _ _
      _ = 1 + |τ| * ‖Real.smoothTransition (s - L)‖ := by simp [norm_mul, Real.norm_eq_abs]
      _ ≤ 1 + |τ| * max C 0 := by
          gcongr
          exact h0.trans (le_max_left C 0)
  | succ m =>
    refine ⟨|τ| * max C 0, fun s => ?_⟩
    have hfun : (fun r => 1 - τ * Real.smoothTransition (r - L)) =
        (fun _ => (1 : ℝ)) - (fun r => τ * Real.smoothTransition (r - L)) := rfl
    rw [hfun, iteratedDeriv_sub (contDiff_const.of_le (WithTop.coe_le_coe.2 le_top))
      ((contDiff_const.mul hχ).of_le (WithTop.coe_le_coe.2 le_top)),
      iteratedDeriv_const_succ, zero_sub, norm_neg,
      iteratedDeriv_const_mul_smooth τ hχ (m + 1) s, norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC s).trans (le_max_left C 0)) (abs_nonneg τ)

/-! ### Perturbation of `FloerTailBound` by a small additive term -/

theorem floerTailBound_add_small {n k : ℕ} {δ N ε : ℝ} (hε : 0 < ε)
    {f : PlaneCoord → Fin n → ℝ}
    (hf : FloerTailBound k δ N f (ENNReal.ofReal (ε ^ 2))) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ g : PlaneCoord → Fin n → ℝ,
      FloerTailBound k δ N g (ENNReal.ofReal (ε₁ ^ 2)) →
      FloerTailBound k δ N (fun y => f y + g y) (ENNReal.ofReal (ε ^ 2)) := by
  obtain ⟨F, hF, hFlt⟩ := hf
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  set I0 : ℝ≥0∞ := ∑ i, ∑ ab ∈ chartMultiIndices k,
    ∫⁻ y in endPeriod N, ENNReal.ofReal ((F i ab y) ^ 2 * Real.exp (2 * δ * y 1))
  have hI0_ne : I0 ≠ ⊤ := (hFlt.trans ENNReal.ofReal_lt_top).ne
  have hI0_lt : I0.toReal < ε ^ 2 := by
    have := (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).1 (by rwa [ENNReal.ofReal_toReal hI0_ne])
    exact this
  set gap : ℝ := ε ^ 2 - I0.toReal
  have hgap : 0 < gap := sub_pos.2 hI0_lt
  set α : ℝ := gap / (2 * (I0.toReal + 1))
  have hα : 0 < α := by
    dsimp [α]; have := ENNReal.toReal_nonneg (a := I0); positivity
  set c2 : ℝ := 1 + α⁻¹
  have hc2 : 0 < c2 := by dsimp [c2]; positivity
  set ε₁ : ℝ := Real.sqrt (gap / (2 * c2))
  have hε₁ : 0 < ε₁ := Real.sqrt_pos.2 (by positivity)
  refine ⟨ε₁, hε₁, fun g hg => ?_⟩
  obtain ⟨G, hG, hGlt⟩ := hg
  refine ⟨fun i ab y => F i ab y + G i ab y, fun i ab hab => ?_, ?_⟩
  · refine ⟨FloerEndMap.Topo.word_add hO _ _ _ _ _ (hF i ab hab).1 (hG i ab hab).1,
      fun y => by simp [(hF i ab hab).2.1 y, (hG i ab hab).2.1 y],
      (hF i ab hab).2.2.add (hG i ab hab).2.2⟩
  · have hquad : ∀ a b : ℝ, (a + b) ^ 2 ≤ (1 + α) * a ^ 2 + c2 * b ^ 2 := fun a b => by
      have hsq : 0 ≤ (Real.sqrt α * a - b / Real.sqrt α) ^ 2 := sq_nonneg _
      have hsr : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      have hsr_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
      have h2ab : 2 * a * b ≤ α * a ^ 2 + α⁻¹ * b ^ 2 := by
        have h1 : (Real.sqrt α * a - b / Real.sqrt α) ^ 2 =
            α * a ^ 2 - 2 * a * b + α⁻¹ * b ^ 2 := by
          rw [sub_sq, mul_pow, div_pow, hsr]
          field_simp [hα.ne', hsr_ne]
          ring
        linarith
      dsimp [c2]; linarith
    set IG : ℝ≥0∞ := ∑ i, ∑ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
    have hIG_ne : IG ≠ ⊤ := (hGlt.trans ENNReal.ofReal_lt_top).ne
    have hIG_lt : IG.toReal < ε₁ ^ 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε₁)).1 (by rwa [ENNReal.ofReal_toReal hIG_ne])
    have hle : (∑ i, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((F i ab y + G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal (1 + α) * I0 + ENNReal.ofReal c2 * IG := by
      dsimp only [I0, IG]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hae_sub : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
        refine Measure.restrict_mono_ae ?_
        have hzero : volume {y : PlaneCoord | y 1 = N} = 0 := by
          have htr : ({y : PlaneCoord | y 1 = N} : Set PlaneCoord) =
              (fun y : PlaneCoord => y + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -N]) ⁻¹'
                (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap : Set PlaneCoord) := by
            ext y; simp [add_neg_eq_zero]
          rw [htr, measure_preimage_add_right]
          refine Measure.addHaar_submodule volume _ fun htop => ?_
          have hmem1 : planeDir 1 ∈ LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap := by
            rw [htop]; trivial
          simp [planeDir] at hmem1
        filter_upwards [compl_mem_ae_iff.2 hzero] with y hy hyP
        exact lt_of_le_of_ne hyP.2.2 (Ne.symm hy)
      have hexpm : Continuous (fun y : PlaneCoord => Real.exp (2 * δ * y 1)) :=
        Real.continuous_exp.comp (continuous_const.mul
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      by_cases hab : ab ∈ chartMultiIndices k
      · have hFm : AEStronglyMeasurable
            (fun y : PlaneCoord => F i ab y ^ 2 * Real.exp (2 * δ * y 1))
            (volume.restrict (endPeriod N)) :=
          (((hF i ab hab).2.2.mono_measure hae_sub).pow 2).mul hexpm.aestronglyMeasurable
        rw [← lintegral_add_left' (hFm.aemeasurable.ennreal_ofReal.const_mul _)]
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hc2.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : 0 ≤ Real.exp (2 * δ * y 1) := (Real.exp_pos _).le
        have hq := hquad (F i ab y) (G i ab y)
        nlinarith
      · exfalso; exact hab (by assumption)
    refine lt_of_le_of_lt hle ?_
    rw [← ENNReal.ofReal_toReal hI0_ne, ← ENNReal.ofReal_toReal hIG_ne,
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul hc2.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).2 ?_
    have hε₁_sq : ε₁ ^ 2 = gap / (2 * c2) := Real.sq_sqrt (by positivity)
    have h1 : α * I0.toReal < gap / 2 := by
      have hpos : 0 < I0.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := I0)]
      have h2 : I0.toReal < I0.toReal + 1 := by linarith
      calc α * I0.toReal < α * (I0.toReal + 1) := mul_lt_mul_of_pos_left h2 hα
        _ = gap / 2 := by dsimp [α]; field_simp [hpos.ne']; ring
    have h2 : c2 * IG.toReal < gap / 2 := by
      calc c2 * IG.toReal < c2 * ε₁ ^ 2 := mul_lt_mul_of_pos_left hIG_lt hc2
        _ = gap / 2 := by rw [hε₁_sq]; field_simp [hc2.ne']; ring
    dsimp [gap] at h1 h2
    calc (1 + α) * I0.toReal + c2 * IG.toReal
        = I0.toReal + α * I0.toReal + c2 * IG.toReal := by ring
      _ < I0.toReal + (ε ^ 2 - I0.toReal) / 2 + (ε ^ 2 - I0.toReal) / 2 := by
          linarith only [h1, h2]
      _ = ε ^ 2 := by ring

/-! ### Reflection invariance of local `W^{k,2}` -/

private theorem refl_involutive (y : PlaneCoord) :
    FloerBridge.reflIso false (FloerBridge.reflIso false y) = y := by
  ext j
  fin_cases j <;> simp [FloerBridge.reflIso, FloerEndMap.Tube.refl1]

private theorem isChartSobolev_reflect {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev (FloerBridge.reflIso false ⁻¹' U) k 2 f) :
    IsChartSobolev U k 2 (fun y => f (FloerBridge.reflIso false y)) := by
  obtain ⟨G, hG⟩ := hf
  have hU' : IsOpen (FloerBridge.reflIso false ⁻¹' U) :=
    hU.preimage (FloerBridge.reflIso false).continuous
  have hpre : FloerBridge.reflIso false ⁻¹' (FloerBridge.reflIso false ⁻¹' U) = U := by
    ext y; simp [refl_involutive]
  have hstep : ∀ ab ∈ chartMultiIndices k,
      ∃ τ : ℝ, τ ^ 2 = 1 ∧
        chartWeakDerivWord U (chartDirectionWord ab)
          (fun y => f (FloerBridge.reflIso false y))
          (fun y => τ * G ab (FloerBridge.reflIso false y)) := fun ab hab => by
    obtain ⟨τ, hτ, hw⟩ := FloerBridge.word_reflect false hU' ab f (G ab) (hG ab hab).1
    rw [hpre] at hw
    exact ⟨τ, hτ, hw⟩
  choose τ hτ using hstep
  refine ⟨fun ab y => if hab : ab ∈ chartMultiIndices k then
      τ ab hab * G ab (FloerBridge.reflIso false y) else 0, fun ab hab => ?_⟩
  simp only [dif_pos hab]
  refine ⟨(hτ ab hab).2, ?_⟩
  have hmp : MeasurePreserving (FloerBridge.reflIso false) volume volume :=
    (FloerBridge.reflIso false).measurePreserving
  have hmem := (hG ab hab).2
  have hcomp : Memℒp (fun y => G ab (FloerBridge.reflIso false y)) 2 (volume.restrict U) := by
    have hmp_res : MeasurePreserving (FloerBridge.reflIso false) (volume.restrict U)
        (volume.restrict (FloerBridge.reflIso false ⁻¹' U)) := by
      have h1 := hmp.restrict_preimage (hU'.measurableSet)
      rwa [hpre] at h1
    exact hmem.comp_measurePreserving hmp_res
  exact hcomp.const_mul (τ ab hab)

private theorem chartSobolevENorm_reflect_le {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev (FloerBridge.reflIso false ⁻¹' U) k 2 f) :
    chartSobolevENorm U k 2 (fun y => f (FloerBridge.reflIso false y)) ≤
      ((chartMultiIndices k).card : ℝ≥0∞) *
        chartSobolevENorm (FloerBridge.reflIso false ⁻¹' U) k 2 f := by
  obtain ⟨G, hG⟩ := hf
  have hU' : IsOpen (FloerBridge.reflIso false ⁻¹' U) :=
    hU.preimage (FloerBridge.reflIso false).continuous
  have hpre : FloerBridge.reflIso false ⁻¹' (FloerBridge.reflIso false ⁻¹' U) = U := by
    ext y; simp [refl_involutive]
  have hmp : MeasurePreserving (FloerBridge.reflIso false) volume volume :=
    (FloerBridge.reflIso false).measurePreserving
  have hmp_res : MeasurePreserving (FloerBridge.reflIso false) (volume.restrict U)
      (volume.restrict (FloerBridge.reflIso false ⁻¹' U)) := by
    have h1 := hmp.restrict_preimage hU'.measurableSet
    rwa [hpre] at h1
  have hstep : ∀ ab ∈ chartMultiIndices k,
      ∃ τ : ℝ, τ ^ 2 = 1 ∧
        chartWeakDerivWord U (chartDirectionWord ab)
          (fun y => f (FloerBridge.reflIso false y))
          (fun y => τ * G ab (FloerBridge.reflIso false y)) := fun ab hab => by
    obtain ⟨τ, hτ, hw⟩ := FloerBridge.word_reflect false hU' ab f (G ab) (hG ab hab).1
    rw [hpre] at hw
    exact ⟨τ, hτ, hw⟩
  choose τ hτ using hstep
  let H : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
    if hab : ab ∈ chartMultiIndices k then τ ab hab * G ab (FloerBridge.reflIso false y) else 0
  have hHjet : HasChartWeakJet U k 2 (fun y => f (FloerBridge.reflIso false y)) H := by
    intro ab hab
    have hHeq : H ab = fun y => τ ab hab * G ab (FloerBridge.reflIso false y) := by
      ext y; simp [H, dif_pos hab]
    rw [hHeq]
    exact ⟨(hτ ab hab).2, ((hG ab hab).2.comp_measurePreserving hmp_res).const_mul (τ ab hab)⟩
  refine (FloerModels.enorm_le_sum_eLpNorm hHjet).trans ?_
  have hterm : ∀ ab ∈ chartMultiIndices k,
      eLpNorm (H ab) 2 (volume.restrict U) ≤
        chartSobolevENorm (FloerBridge.reflIso false ⁻¹' U) k 2 f := by
    intro ab hab
    have hHeq : H ab = τ ab hab • fun y => G ab (FloerBridge.reflIso false y) := by
      ext y; simp [H, dif_pos hab]
    rw [hHeq, eLpNorm_const_smul]
    have hτ1 : ‖τ ab hab‖ₑ = 1 := by
      have h1 : |τ ab hab| = 1 := by
        have := (hτ ab hab).1
        rw [← sq_abs] at this
        nlinarith [abs_nonneg (τ ab hab)]
      rw [Real.enorm_eq_ofReal_abs, h1, ENNReal.ofReal_one]
    have hcomp : (fun y => G ab (FloerBridge.reflIso false y)) = G ab ∘ FloerBridge.reflIso false := rfl
    rw [hτ1, one_mul, hcomp, MeasureTheory.eLpNorm_comp_measurePreserving (hG ab hab).2.aestronglyMeasurable hmp_res]
    exact FloerModels.eLpNorm_jet_le_enorm hU' (fun cd hcd => (hG cd hcd).1) hab
  calc ∑ ab ∈ chartMultiIndices k, eLpNorm (H ab) 2 (volume.restrict U)
      ≤ ∑ _ab ∈ chartMultiIndices k, chartSobolevENorm (FloerBridge.reflIso false ⁻¹' U) k 2 f :=
        Finset.sum_le_sum hterm
    _ = ((chartMultiIndices k).card : ℝ≥0∞) *
          chartSobolevENorm (FloerBridge.reflIso false ⁻¹' U) k 2 f := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-! ### Tube domain radius and uniform cutoff parameter -/

private theorem exists_tube_radius {T : FloerTarget} {p : FloerEnd T} (A : FloerTube p)
    {N : ℕ} {e : T.M → EuclideanSpace ℝ (Fin N)} (he : Continuous e)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ (t : FloerTime) (v : Fin A.n → ℝ), ‖v‖ ≤ ρ → v ∈ A.dom t) ∧
      (∀ (t : FloerTime) (v w : Fin A.n → ℝ), ‖v‖ ≤ ρ → ‖w‖ ≤ ρ →
        dist (e (A.exp t v)) (e (A.exp t w)) < ε) := by
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A.n → ℝ)} : Set (Fin A.n → ℝ)) ⊆
      {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact A.zero _
  obtain ⟨U₁, U₂, hU₁, hU₂, hIcc, h0, hprod⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton A.openDom hsub
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hU₂ 0 (h0 rfl)
  -- Shrink `r₁` so that `e (A.exp t v)` stays within `ε / 2` of `e (p.loop t)`.
  have hexp_cont : ContinuousOn (fun z : ℝ × (Fin A.n → ℝ) => e (A.exp (z.1 : FloerTime) z.2))
      {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} :=
    he.comp_continuousOn A.smoothExp.continuousOn
  have hdist_open : IsOpen {z : ℝ × (Fin A.n → ℝ) |
      z.2 ∈ A.dom (z.1 : FloerTime) ∧
      dist (e (A.exp (z.1 : FloerTime) z.2)) (e (p.loop (z.1 : FloerTime))) < ε / 2} := by
    have hloop : Continuous (fun z : ℝ × (Fin A.n → ℝ) => e (p.loop (z.1 : FloerTime))) :=
      he.comp (p.smooth.continuous.comp continuous_fst)
    have hdiff : ContinuousOn (fun z : ℝ × (Fin A.n → ℝ) =>
        dist (e (A.exp (z.1 : FloerTime) z.2)) (e (p.loop (z.1 : FloerTime))))
        {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} :=
      continuous_dist.comp_continuousOn (hexp_cont.prod hloop.continuousOn)
    exact hdiff.isOpen_inter_preimage A.openDom isOpen_Iio
  have hsub2 : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin A.n → ℝ)} : Set (Fin A.n → ℝ)) ⊆
      {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime) ∧
        dist (e (A.exp (z.1 : FloerTime) z.2)) (e (p.loop (z.1 : FloerTime))) < ε / 2} := by
    rintro ⟨t, v⟩ ⟨_, hv⟩
    rw [Set.mem_singleton_iff] at hv
    subst hv
    refine ⟨A.zero _, ?_⟩
    rw [A.center, dist_self]
    positivity
  obtain ⟨V₁, V₂, _, hV₂, hIcc2, h02, hprod2⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hdist_open hsub2
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.1 hV₂ 0 (h02 rfl)
  set ρ : ℝ := min r₁ r₂ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hlift : ∀ t : FloerTime, ∃ r ∈ Set.Icc (0 : ℝ) 1, (r : FloerTime) = t := by
    intro t
    induction t using QuotientAddGroup.induction_on with
    | H x =>
      refine ⟨x - ↑⌊x⌋, ⟨sub_nonneg.2 (Int.floor_le x), ?_⟩, ?_⟩
      · linarith [Int.lt_floor_add_one x]
      · rw [QuotientAddGroup.eq]
        change -(x - ↑⌊x⌋) + x ∈ AddSubgroup.zmultiples (1 : ℝ)
        refine ⟨⌊x⌋, ?_⟩
        dsimp
        rw [zsmul_eq_mul, mul_one]
        linarith [Int.floor_add_fract x]
  refine ⟨ρ, hρ, fun t v hv => ?_, fun t v w hv hw => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hlift t
    have hv1 : v ∈ ball (0 : Fin A.n → ℝ) r₁ := by
      rw [mem_ball_zero_iff]; exact hv.trans_lt (by dsimp [ρ]; linarith [min_le_left r₁ r₂])
    exact hprod (Set.mk_mem_prod (hIcc hr) (hball₁ hv1))
  · obtain ⟨r, hr, rfl⟩ := hlift t
    have hv2 : v ∈ ball (0 : Fin A.n → ℝ) r₂ := by
      rw [mem_ball_zero_iff]; exact hv.trans_lt (by dsimp [ρ]; linarith [min_le_right r₁ r₂])
    have hw2 : w ∈ ball (0 : Fin A.n → ℝ) r₂ := by
      rw [mem_ball_zero_iff]; exact hw.trans_lt (by dsimp [ρ]; linarith [min_le_right r₁ r₂])
    have hdv := (hprod2 (Set.mk_mem_prod (hIcc2 hr) (hball₂ hv2))).2
    have hdw := (hprod2 (Set.mk_mem_prod (hIcc2 hr) (hball₂ hw2))).2
    calc dist (e (A.exp (r : FloerTime) v)) (e (A.exp (r : FloerTime) w))
        ≤ dist (e (A.exp (r : FloerTime) v)) (e (p.loop (r : FloerTime))) +
          dist (e (p.loop (r : FloerTime))) (e (A.exp (r : FloerTime) w)) := dist_triangle _ _ _
      _ = dist (e (A.exp (r : FloerTime) v)) (e (p.loop (r : FloerTime))) +
          dist (e (A.exp (r : FloerTime) w)) (e (p.loop (r : FloerTime))) := by rw [dist_comm (e (p.loop _))]
      _ < ε / 2 + ε / 2 := add_lt_add hdv hdw
      _ = ε := add_halves ε

private theorem exists_large_log_small {T : FloerTarget} {p q : FloerEnd T}
    (u : FloerCylinderMap T p q) (b : Bool) (A : FloerTube (floerOrbitAt p q b))
    {N₀ : ℝ} (_hin : u.inTube b A N₀) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ L₀ : ℝ, N₀ + 1 ≤ L₀ ∧
      ∀ (t : FloerTime) (r : ℝ), L₀ - 1 ≤ r →
        u.u (t, if b then r else -r) ∈ A.image t ∧
        ‖A.log t (u.u (t, if b then r else -r))‖ ≤ ρ / 2 := by
  have hlog_cont : ContinuousOn (fun z : ℝ × T.M => A.log (z.1 : FloerTime) z.2)
      {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime)} := A.smoothLog.continuousOn
  have hopen : IsOpen {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime) ∧
      ‖A.log (z.1 : FloerTime) z.2‖ < ρ / 2} :=
    (hlog_cont.norm).isOpen_inter_preimage A.openImage isOpen_Iio
  have hgraph_open : IsOpen {z : T.M × FloerTime | z.1 ∈ A.image z.2 ∧ ‖A.log z.2 z.1‖ < ρ / 2} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, t⟩ ⟨hx1, hx2⟩
    induction t using QuotientAddGroup.induction_on with
    | H r =>
      have hmem : (r, x) ∈ {z : ℝ × T.M | z.2 ∈ A.image (z.1 : FloerTime) ∧
          ‖A.log (z.1 : FloerTime) z.2‖ < ρ / 2} := ⟨hx1, hx2⟩
      obtain ⟨J, W, hJ, hW, hrJ, hxW, hJW⟩ := isOpen_prod_iff.1 hopen r x hmem
      have hqopen : IsOpen ((fun a : ℝ => (a : FloerTime)) '' J) :=
        QuotientAddGroup.isOpenMap_coe J hJ
      refine Filter.mem_of_superset (IsOpen.mem_nhds (hW.prod hqopen) ⟨hxW, ⟨r, hrJ, rfl⟩⟩) ?_
      rintro ⟨x', t'⟩ ⟨hx'W, ⟨r', hr'J, rfl⟩⟩
      exact hJW (Set.mk_mem_prod hr'J hx'W)
  have hdiag : ∀ t : FloerTime, ((floerOrbitAt p q b).loop t, t) ∈
      {z : T.M × FloerTime | z.1 ∈ A.image z.2 ∧ ‖A.log z.2 z.1‖ < ρ / 2} := fun t => by
    refine ⟨by simpa [A.center] using (A.log_exp t 0 (A.zero t)).1, ?_⟩
    rw [A.log_center, norm_zero]; positivity
  cases b with
  | true =>
    have hev := tendstoLoop_of_angle (u := u.u) (γ := p.loop) (l := atTop) u.positive
      _ hgraph_open hdiag
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    refine ⟨max (N₀ + 1) (M + 1), le_max_left _ _, fun t r hr => ?_⟩
    have hrM : M ≤ r := by linarith [le_max_right (N₀ + 1) (M + 1)]
    have h2 := hM r hrM t
    exact ⟨h2.1, h2.2.le⟩
  | false =>
    have hev := tendstoLoop_of_angle (u := u.u) (γ := q.loop) (l := atBot) u.negative
      _ hgraph_open hdiag
    rw [Filter.eventually_atBot] at hev
    obtain ⟨M, hM⟩ := hev
    refine ⟨max (N₀ + 1) (-M + 1), le_max_left _ _, fun t r hr => ?_⟩
    have hrM : -r ≤ M := by linarith [le_max_right (N₀ + 1) (-M + 1)]
    have h2 := hM (-r) hrM t
    exact ⟨h2.1, h2.2.le⟩

/-! ### Main Stage 1 theorem -/

set_option maxHeartbeats 6400000 in
theorem exists_cutoff_path
    (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
    (s : FloerStage T p q k δ R) :
    ∃ (s₁ : FloerStage T p q k δ R)
      (γ₁ : unitInterval → FloerStage T p q k δ R)
      (S₁ : ℝ),
      2 ≤ S₁ ∧
      @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) γ₁ ∧
      γ₁ 0 = s ∧ γ₁ 1 = s₁ ∧
      s₁.path = s.path ∧
      floerRelativeClass s₁.map = floerRelativeClass s.map ∧
      (∀ y : PlaneCoord, S₁ ≤ |y 1| →
        s₁.map.outward true y =
          if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : Nonempty T.M := ⟨p.loop 0⟩
  have hk4 : 4 ≤ k := by have := s.small.1; omega
  have hδ0 : 0 ≤ δ := s.small.2.1.le
  -- 1. Tubular retraction of `T.M` into `ℝ^N`.
  obtain ⟨Nret, eret, εret, rret, hεret, heret_sm, hrret_inv, hrret_sm⟩ :=
    FloerLinearization.Index.exists_smooth_retraction_mdiff (I := T.I) (M := T.M) T.boundaryless
  -- 2. Extract tubes `A b` and cutoffs `N₀ b ≥ 0` from `s.weighted.2`.
  choose A N₀ hN₀0 honEnd using s.weighted.2
  -- 3. Pick tube radii `ρ b > 0` and common cutoff `L ≥ max (N₀ b) 2 + 1`.
  choose ρ hρ_pos hρ_dom hρ_dist using fun b =>
    exists_tube_radius (A b) heret_sm.continuous hεret
  choose L₀ hL₀_ge hL₀_small using fun b =>
    exists_large_log_small s.map b (A b) (honEnd b).1 (hρ_pos b)
  set L : ℝ := max (max (L₀ true) (L₀ false)) 2
  have hL2 : 2 ≤ L := le_max_right _ _
  have hL_ge : ∀ b, L₀ b ≤ L := fun b => by
    cases b with
    | true => exact (le_max_left _ _).trans (le_max_left _ _)
    | false => exact (le_max_right _ _).trans (le_max_left _ _)
  have hLN₀ : ∀ b, N₀ b ≤ L - 1 := fun b => by
    have := hL₀_ge b; have := hL_ge b; linarith
  have hL_small : ∀ (b : Bool) (t : FloerTime) (r : ℝ), L - 1 ≤ r →
      s.map.u (t, if b then r else -r) ∈ (A b).image t ∧
      ‖(A b).log t (s.map.u (t, if b then r else -r))‖ ≤ ρ b / 2 := fun b t r hr =>
    hL₀_small b t r (by linarith [hL_ge b])
  -- Smooth cutoff `χ(r) = smoothTransition (r - L)`.
  let χ : ℝ → ℝ := fun r => Real.smoothTransition (r - L)
  have hχ_sm : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχ_zero : ∀ r ≤ L, χ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ_one : ∀ r, L + 1 ≤ r → χ r = 1 := fun r hr => Real.smoothTransition.one_of_one_le (by linarith)
  have hχ_01 : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1 := fun r =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  -- 4. Define the homotopy raw map `Hraw (τ : unitInterval) (z : FloerTime × ℝ) : T.M`.
  let Hraw : unitInterval → FloerTime × ℝ → T.M := fun τ z =>
    if L ≤ z.2 then
      (A true).exp z.1 ((1 - (τ : ℝ) * χ z.2) • (A true).log z.1 (s.map.u z))
    else if z.2 ≤ -L then
      (A false).exp z.1 ((1 - (τ : ℝ) * χ (-z.2)) • (A false).log z.1 (s.map.u z))
    else s.map.u z
  have hHraw_pos : ∀ (τ : unitInterval) (t : FloerTime) (r : ℝ), L - 1 ≤ r →
      Hraw τ (t, r) = (A true).exp t ((1 - (τ : ℝ) * χ r) • (A true).log t (s.map.u (t, r))) := by
    intro τ t r hr
    dsimp only [Hraw]
    by_cases h1 : L ≤ r
    · rw [if_pos h1]
    · have h2 : ¬ r ≤ -L := by linarith
      rw [if_neg h1, if_neg h2, hχ_zero r (le_of_not_ge h1), mul_zero, sub_zero, one_smul]
      exact ((A true).exp_log t _ (hL_small true t r hr).1).2.symm
  have hHraw_neg : ∀ (τ : unitInterval) (t : FloerTime) (r : ℝ), r ≤ -(L - 1) →
      Hraw τ (t, r) = (A false).exp t ((1 - (τ : ℝ) * χ (-r)) • (A false).log t (s.map.u (t, r))) := by
    intro τ t r hr
    dsimp only [Hraw]
    have h1 : ¬ L ≤ r := by linarith
    rw [if_neg h1]
    by_cases h2 : r ≤ -L
    · rw [if_pos h2]
    · rw [if_neg h2, hχ_zero (-r) (by linarith), mul_zero, sub_zero, one_smul]
      have hin := (hL_small false t (-r) (by linarith)).1
      simp only [Bool.false_eq_true, ↓reduceIte, neg_neg] at hin
      exact ((A false).exp_log t _ hin).2.symm
  have hHraw_mid : ∀ (τ : unitInterval) (t : FloerTime) (r : ℝ), |r| < L →
      Hraw τ (t, r) = s.map.u (t, r) := by
    intro τ t r hr
    have ⟨h1, h2⟩ := abs_lt.1 hr
    dsimp only [Hraw]
    rw [if_neg (by linarith), if_neg (by linarith)]
  have hHraw_dom : ∀ (b : Bool) (τ : unitInterval) (t : FloerTime) (r : ℝ), L - 1 ≤ r →
      (1 - (τ : ℝ) * χ r) • (A b).log t (s.map.u (t, if b then r else -r)) ∈ (A b).dom t ∧
      ‖(1 - (τ : ℝ) * χ r) • (A b).log t (s.map.u (t, if b then r else -r))‖ ≤ ρ b / 2 := by
    intro b τ t r hr
    have hcoeff : |1 - (τ : ℝ) * χ r| ≤ 1 := by
      have hτ0 := τ.2.1; have hτ1 := τ.2.2
      have hc0 := (hχ_01 r).1; have hc1 := (hχ_01 r).2
      rw [abs_le]
      constructor <;> nlinarith
    have hnorm : ‖(1 - (τ : ℝ) * χ r) • (A b).log t (s.map.u (t, if b then r else -r))‖ ≤ ρ b / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |1 - (τ : ℝ) * χ r| * ‖(A b).log t (s.map.u (t, if b then r else -r))‖
          ≤ 1 * (ρ b / 2) := mul_le_mul hcoeff (hL_small b t r hr).2 (norm_nonneg _) zero_le_one
        _ = ρ b / 2 := one_mul _
    exact ⟨hρ_dom b t _ (hnorm.trans (by linarith [hρ_pos b])), hnorm⟩
  -- Joint continuity of `(τ, z) ↦ Hraw τ z`.
  have hHraw_cont : Continuous (fun p : unitInterval × (FloerTime × ℝ) => Hraw p.1 p.2) := by
    -- Lift to `unitInterval × (ℝ × ℝ)` via the open surjective quotient map `ℝ → FloerTime`.
    have hq : IsQuotientMap (fun x : unitInterval × (ℝ × ℝ) =>
        (x.1, ((x.2.1 : FloerTime), x.2.2))) := by
      have hopen : IsOpenMap (fun x : unitInterval × (ℝ × ℝ) =>
          (x.1, ((x.2.1 : FloerTime), x.2.2))) :=
        IsOpenMap.id.prodMap (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id)
      have hcont : Continuous (fun x : unitInterval × (ℝ × ℝ) =>
          (x.1, ((x.2.1 : FloerTime), x.2.2))) :=
        continuous_fst.prod_mk ((QuotientAddGroup.continuous_mk.comp
          (continuous_fst.comp continuous_snd)).prod_mk (continuous_snd.comp continuous_snd))
      have hsurj : Function.Surjective (fun x : unitInterval × (ℝ × ℝ) =>
          (x.1, ((x.2.1 : FloerTime), x.2.2))) := by
        rintro ⟨τ, t, r⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
        exact ⟨(τ, x, r), rfl⟩
      exact hopen.isQuotientMap hcont hsurj
    rw [hq.continuous_iff]
    rw [continuous_iff_continuousAt]
    rintro ⟨τ, t, r⟩
    change ContinuousAt (fun x : unitInterval × (ℝ × ℝ) => Hraw x.1 ((x.2.1 : FloerTime), x.2.2)) (τ, t, r)
    by_cases h1 : L - 1 < r
    · have hopen : IsOpen {x : unitInterval × (ℝ × ℝ) | L - 1 < x.2.2} :=
        isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
      have hev : (fun x : unitInterval × (ℝ × ℝ) => Hraw x.1 ((x.2.1 : FloerTime), x.2.2)) =ᶠ[𝓝 (τ, t, r)]
          fun x => (A true).exp (x.2.1 : FloerTime)
            ((1 - (x.1 : ℝ) * χ x.2.2) • (A true).log (x.2.1 : FloerTime)
              (s.map.u ((x.2.1 : FloerTime), x.2.2))) := by
        filter_upwards [hopen.mem_nhds h1] with x hx
        exact hHraw_pos x.1 (x.2.1 : FloerTime) x.2.2 hx.le
      rw [continuousAt_congr hev]
      have hlog_at : ContinuousAt (fun x : unitInterval × (ℝ × ℝ) =>
          (A true).log (x.2.1 : FloerTime) (s.map.u ((x.2.1 : FloerTime), x.2.2))) (τ, t, r) := by
        have hcomp : ContinuousAt (fun x : unitInterval × (ℝ × ℝ) =>
            (x.2.1, s.map.u ((x.2.1 : FloerTime), x.2.2))) (τ, t, r) :=
          (continuous_fst.comp continuous_snd).continuousAt.prod
            (s.map.u.continuous.comp ((QuotientAddGroup.continuous_mk.comp
              (continuous_fst.comp continuous_snd)).prod_mk (continuous_snd.comp continuous_snd))).continuousAt
        exact ((A true).smoothLog.continuousOn.continuousAt
          ((A true).openImage.mem_nhds (hL_small true (t : FloerTime) r h1.le).1)).comp hcomp
      have hvec_at : ContinuousAt (fun x : unitInterval × (ℝ × ℝ) =>
          (x.2.1, (1 - (x.1 : ℝ) * χ x.2.2) •
            (A true).log (x.2.1 : FloerTime) (s.map.u ((x.2.1 : FloerTime), x.2.2)))) (τ, t, r) := by
        refine (continuous_fst.comp continuous_snd).continuousAt.prod ?_
        exact ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
          (hχ_sm.continuous.comp (continuous_snd.comp continuous_snd)))).continuousAt).smul hlog_at
      exact ((A true).smoothExp.continuousOn.continuousAt
        ((A true).openDom.mem_nhds (hHraw_dom true τ (t : FloerTime) r h1.le).1)).comp hvec_at
    · by_cases h2 : r < -(L - 1)
      · have hopen : IsOpen {x : unitInterval × (ℝ × ℝ) | x.2.2 < -(L - 1)} :=
          isOpen_lt (continuous_snd.comp continuous_snd) continuous_const
        have hev : (fun x : unitInterval × (ℝ × ℝ) => Hraw x.1 ((x.2.1 : FloerTime), x.2.2)) =ᶠ[𝓝 (τ, t, r)]
            fun x => (A false).exp (x.2.1 : FloerTime)
              ((1 - (x.1 : ℝ) * χ (-x.2.2)) • (A false).log (x.2.1 : FloerTime)
                (s.map.u ((x.2.1 : FloerTime), x.2.2))) := by
          filter_upwards [hopen.mem_nhds h2] with x hx
          exact hHraw_neg x.1 (x.2.1 : FloerTime) x.2.2 hx.le
        rw [continuousAt_congr hev]
        have hin : s.map.u ((t : FloerTime), r) ∈ (A false).image (t : FloerTime) := by
          have := (hL_small false (t : FloerTime) (-r) (by linarith)).1
          simpa using this
        have hdom : (1 - (τ : ℝ) * χ (-r)) • (A false).log (t : FloerTime) (s.map.u ((t : FloerTime), r)) ∈
            (A false).dom (t : FloerTime) := by
          have := (hHraw_dom false τ (t : FloerTime) (-r) (by linarith)).1
          simpa using this
        have hlog_at : ContinuousAt (fun x : unitInterval × (ℝ × ℝ) =>
            (A false).log (x.2.1 : FloerTime) (s.map.u ((x.2.1 : FloerTime), x.2.2))) (τ, t, r) := by
          have hcomp : ContinuousAt (fun x : unitInterval × (ℝ × ℝ) =>
              (x.2.1, s.map.u ((x.2.1 : FloerTime), x.2.2))) (τ, t, r) :=
            (continuous_fst.comp continuous_snd).continuousAt.prod
              (s.map.u.continuous.comp ((QuotientAddGroup.continuous_mk.comp
                (continuous_fst.comp continuous_snd)).prod_mk (continuous_snd.comp continuous_snd))).continuousAt
          exact ((A false).smoothLog.continuousOn.continuousAt
            ((A false).openImage.mem_nhds hin)).comp hcomp
        have hvec_at : ContinuousAt (fun x : unitInterval × (ℝ × ℝ) =>
            (x.2.1, (1 - (x.1 : ℝ) * χ (-x.2.2)) •
              (A false).log (x.2.1 : FloerTime) (s.map.u ((x.2.1 : FloerTime), x.2.2)))) (τ, t, r) := by
          refine (continuous_fst.comp continuous_snd).continuousAt.prod ?_
          exact ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
            (hχ_sm.continuous.comp (continuous_snd.comp continuous_snd).neg))).continuousAt).smul hlog_at
        exact ((A false).smoothExp.continuousOn.continuousAt
          ((A false).openDom.mem_nhds hdom)).comp hvec_at
      · have hmid : |r| < L := abs_lt.2 ⟨by linarith, by linarith⟩
        have hopen : IsOpen {x : unitInterval × (ℝ × ℝ) | |x.2.2| < L} :=
          isOpen_lt (continuous_snd.comp continuous_snd).abs continuous_const
        have hev : (fun x : unitInterval × (ℝ × ℝ) => Hraw x.1 ((x.2.1 : FloerTime), x.2.2)) =ᶠ[𝓝 (τ, t, r)]
            fun x => s.map.u ((x.2.1 : FloerTime), x.2.2) := by
          filter_upwards [hopen.mem_nhds hmid] with x hx
          exact hHraw_mid x.1 (x.2.1 : FloerTime) x.2.2 hx
        rw [continuousAt_congr hev]
        exact (s.map.u.continuous.comp ((QuotientAddGroup.continuous_mk.comp
          (continuous_fst.comp continuous_snd)).prod_mk (continuous_snd.comp continuous_snd))).continuousAt
  -- 5. Package `u₁ τ : FloerCylinderMap T p q`.
  have hconv_end : ∀ (b : Bool) (τ : unitInterval),
      TendstoLoopUniformly
        (fun z => Hraw τ (unitCircleToAngle.symm z.1, if b then z.2 else -z.2))
        (fun t => (floerOrbitAt p q b).loop (unitCircleToAngle.symm t)) atTop := by
    intro b τ W hW hWdiag
    -- Pick `η > 0` such that `‖v‖ ≤ η → ((A b).exp (unitCircleToAngle.symm t) v, t) ∈ W` for all `t`.
    have hexp_unif : ∃ η > 0, ∀ (t : AngleCircle) (v : Fin (A b).n → ℝ), ‖v‖ ≤ η →
        ((A b).exp (unitCircleToAngle.symm t) v, t) ∈ W := by
      have hopenE : IsOpen {z : ℝ × (Fin (A b).n → ℝ) | z.2 ∈ (A b).dom (z.1 : FloerTime) ∧
          ((A b).exp (z.1 : FloerTime) z.2, unitCircleToAngle (z.1 : FloerTime)) ∈ W} := by
        have hangle : Continuous (fun z : ℝ × (Fin (A b).n → ℝ) =>
            unitCircleToAngle (z.1 : FloerTime)) := by
          have heq : (fun z : ℝ × (Fin (A b).n → ℝ) => unitCircleToAngle (z.1 : FloerTime)) =
              fun z => ((2 * Real.pi * z.1 : ℝ) : AngleCircle) := by
            ext z; exact unitCircleToAngle_mk z.1
          rw [heq]
          exact QuotientAddGroup.continuous_mk.comp (continuous_const.mul continuous_fst)
        have hprod_cont : ContinuousOn (fun z : ℝ × (Fin (A b).n → ℝ) =>
            ((A b).exp (z.1 : FloerTime) z.2, unitCircleToAngle (z.1 : FloerTime)))
            {z : ℝ × (Fin (A b).n → ℝ) | z.2 ∈ (A b).dom (z.1 : FloerTime)} :=
          (A b).smoothExp.continuousOn.prod hangle.continuousOn
        exact hprod_cont.isOpen_inter_preimage (A b).openDom hW
      have hsubE : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin (A b).n → ℝ)} : Set (Fin (A b).n → ℝ)) ⊆
          {z : ℝ × (Fin (A b).n → ℝ) | z.2 ∈ (A b).dom (z.1 : FloerTime) ∧
            ((A b).exp (z.1 : FloerTime) z.2, unitCircleToAngle (z.1 : FloerTime)) ∈ W} := by
        rintro ⟨t, v⟩ ⟨_, hv⟩
        rw [Set.mem_singleton_iff] at hv; subst hv
        refine ⟨(A b).zero _, ?_⟩
        rw [(A b).center]
        simpa using hWdiag (unitCircleToAngle (t : FloerTime))
      obtain ⟨_, V₂, _, hV₂, hIcc, h0, hprod⟩ :=
        generalized_tube_lemma isCompact_Icc isCompact_singleton hopenE hsubE
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hV₂ 0 (h0 rfl)
      refine ⟨r₀ / 2, by positivity, fun t v hv => ?_⟩
      have hlift : ∃ r ∈ Set.Icc (0 : ℝ) 1, (r : FloerTime) = unitCircleToAngle.symm t := by
        generalize unitCircleToAngle.symm t = u
        induction u using QuotientAddGroup.induction_on with
        | H x =>
          refine ⟨x - ↑⌊x⌋, ⟨sub_nonneg.2 (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩, ?_⟩
          rw [QuotientAddGroup.eq]
          change -(x - ↑⌊x⌋) + x ∈ AddSubgroup.zmultiples (1 : ℝ)
          refine ⟨⌊x⌋, ?_⟩
          dsimp; rw [zsmul_eq_mul, mul_one]; linarith [Int.floor_add_fract x]
      obtain ⟨r, hr, hreq⟩ := hlift
      have hv' : v ∈ ball (0 : Fin (A b).n → ℝ) r₀ := by
        rw [mem_ball_zero_iff]; linarith
      have hmem := (hprod (Set.mk_mem_prod (hIcc hr) (hball hv'))).2
      rw [hreq, unitCircleToAngle.apply_symm_apply] at hmem
      exact hmem
    obtain ⟨η, hη, hη_good⟩ := hexp_unif
    obtain ⟨L₁, hL₁_ge, hL₁_small⟩ :=
      exists_large_log_small s.map b (A b) (honEnd b).1 (ρ := min (ρ b) η) (lt_min (hρ_pos b) hη)
    rw [Filter.eventually_atTop]
    refine ⟨max L L₁, fun r hr t => ?_⟩
    have hrL : L - 1 ≤ r := by linarith [le_max_left L L₁]
    have hrL₁ : L₁ - 1 ≤ r := by linarith [le_max_right L L₁]
    have heq : Hraw τ (unitCircleToAngle.symm t, if b then r else -r) =
        (A b).exp (unitCircleToAngle.symm t)
          ((1 - (τ : ℝ) * χ r) • (A b).log (unitCircleToAngle.symm t)
            (s.map.u (unitCircleToAngle.symm t, if b then r else -r))) := by
      cases b with
      | true => simpa using hHraw_pos τ (unitCircleToAngle.symm t) r hrL
      | false =>
        have h := hHraw_neg τ (unitCircleToAngle.symm t) (-r) (by linarith)
        simpa using h
    dsimp only
    rw [heq]
    refine hη_good t _ ?_
    have hcoeff : |1 - (τ : ℝ) * χ r| ≤ 1 := by
      have hτ0 := τ.2.1; have hτ1 := τ.2.2
      have hc0 := (hχ_01 r).1; have hc1 := (hχ_01 r).2
      rw [abs_le]; constructor <;> nlinarith
    rw [norm_smul, Real.norm_eq_abs]
    calc |1 - (τ : ℝ) * χ r| * ‖(A b).log _ _‖
        ≤ 1 * (min (ρ b) η / 2) := mul_le_mul hcoeff (hL₁_small _ r hrL₁).2 (norm_nonneg _) zero_le_one
      _ ≤ η := by linarith [min_le_right (ρ b) η]
  let u₁ : unitInterval → FloerCylinderMap T p q := fun τ =>
    { u := ⟨Hraw τ, hHraw_cont.comp (continuous_const.prod_mk continuous_id)⟩
      positive := by simpa [floerOrbitAt] using hconv_end true τ
      negative := by
        intro W hW hWdiag
        have h1 := hconv_end false τ W hW hWdiag
        rw [Filter.eventually_atTop] at h1
        rw [Filter.eventually_atBot]
        obtain ⟨M, hM⟩ := h1
        exact ⟨-M, fun r hr t => by simpa [floerOrbitAt] using hM (-r) (by linarith) t⟩ }
  -- Key properties of `u₁`:
  have hu₁_zero : u₁ 0 = s.map := by
    cases hs : s.map with
    | mk su sneg spos =>
      have heq : (u₁ 0).u = su := by
        ext ⟨t, r⟩
        change Hraw 0 (t, r) = su (t, r)
        dsimp only [Hraw]
        rw [hs]
        by_cases h1 : L ≤ r
        · rw [if_pos h1]; simp only [Set.Icc.coe_zero, zero_mul, sub_zero, one_smul]
          have hin := (hL_small true t r (by linarith)).1
          rw [hs] at hin; exact ((A true).exp_log t _ hin).2
        · by_cases h2 : r ≤ -L
          · rw [if_neg h1, if_pos h2]; simp only [Set.Icc.coe_zero, zero_mul, sub_zero, one_smul]
            have hin := (hL_small false t (-r) (by linarith)).1
            simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, hs] at hin
            exact ((A false).exp_log t _ hin).2
          · rw [if_neg h1, if_neg h2]
      cases hu : u₁ 0
      rw [hu] at heq
      simp only at heq
      subst heq; rfl
  have hu₁_one_const : ∀ y : PlaneCoord, L + 1 ≤ |y 1| →
      (u₁ 1).outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime) := by
    intro y hy
    change Hraw 1 ((y 0 : FloerTime), y 1) = _
    by_cases hpos : 0 ≤ y 1
    · rw [if_pos hpos]
      have hy1 : L + 1 ≤ y 1 := by rwa [abs_of_nonneg hpos] at hy
      rw [hHraw_pos 1 _ _ (by linarith), hχ_one (y 1) hy1]
      simp [(A true).center, floerOrbitAt]
    · rw [if_neg hpos]
      have hy1 : L + 1 ≤ -(y 1) := by rwa [abs_of_neg (not_le.1 hpos)] at hy
      rw [hHraw_neg 1 _ _ (by linarith), hχ_one (-(y 1)) hy1]
      simp [(A false).center, floerOrbitAt]
  have hu₁_inTube : ∀ (b : Bool) (τ : unitInterval), (u₁ τ).inTube b (A b) (L - 1) := by
    intro b τ y hy
    change Hraw τ ((y 0 : FloerTime), if b then y 1 else -(y 1)) ∈ (A b).image (y 0 : FloerTime)
    cases b with
    | true =>
      simp only [↓reduceIte]
      rw [hHraw_pos τ _ _ hy]
      exact ((A true).log_exp _ _ (hHraw_dom true τ _ _ hy).1).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hHraw_neg τ _ _ (by linarith), neg_neg]
      have hd := (hHraw_dom false τ (y 0 : FloerTime) (y 1) hy).1
      simp only [Bool.false_eq_true, ↓reduceIte] at hd
      exact ((A false).log_exp _ _ hd).1
  have hu₁_logAt : ∀ (b : Bool) (τ : unitInterval) (y : PlaneCoord), L - 1 ≤ y 1 →
      (u₁ τ).logAt b (A b) y = (1 - (τ : ℝ) * χ (y 1)) • s.map.logAt b (A b) y := by
    intro b τ y hy
    change (A b).log (y 0 : FloerTime) (Hraw τ ((y 0 : FloerTime), if b then y 1 else -(y 1))) = _
    cases b with
    | true =>
      simp only [↓reduceIte]
      rw [hHraw_pos τ _ _ hy]
      exact ((A true).log_exp _ _ (hHraw_dom true τ _ _ hy).1).2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hHraw_neg τ _ _ (by linarith), neg_neg]
      have hd := (hHraw_dom false τ (y 0 : FloerTime) (y 1) hy).1
      simp only [Bool.false_eq_true, ↓reduceIte] at hd
      exact ((A false).log_exp _ _ hd).2
  -- Tail `FloerTailBound` for `u₁ τ` on `endStrip (L - 1)` (hence also on `endStrip L`).
  have hs_tail : ∀ b, FloerTailBound k δ (L - 1) (s.map.logAt b (A b)) ⊤ := fun b =>
    floerTailBound_mono_N (hLN₀ b) (honEnd b).2
  have hu₁_tail : ∀ (b : Bool) (τ : unitInterval),
      FloerTailBound k δ (L - 1) ((u₁ τ).logAt b (A b)) ⊤ := by
    intro b τ
    have hmul := floerTailBound_mul_smooth_s (hs_tail b)
      (contDiff_const.sub (contDiff_const.mul hχ_sm))
      (one_sub_mul_smoothTransition_bounded L τ)
    obtain ⟨G, hG, hlt⟩ := hmul
    refine ⟨G, fun i ab hab => ?_, hlt⟩
    refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
    refine (chartWeakDerivWord_congr (endStrip (L - 1)) (chartDirectionWord ab) ?_ _).2 (hG i ab hab).1
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
    show (u₁ τ).logAt b (A b) y i = (1 - (τ : ℝ) * χ (y 1)) * s.map.logAt b (A b) y i
    rw [hu₁_logAt b τ y hy.le]; rfl
  -- Local `W^{k,2}` for `u₁ τ` on any patch `(x, V)`.
  have hu₁_localW : ∀ τ : unitInterval, (u₁ τ).localW k := by
    intro τ x V hV hVc hpatch n e'
    -- For each `y₀ ∈ closure V`, find an open ball `B y₀` on which `(u₁ τ).coord x e'` is `W^{k,2}`.
    have hloc : ∀ y₀ ∈ closure V, ∃ B : Set PlaneCoord, IsOpen B ∧ y₀ ∈ B ∧
        ∀ j : Fin n, IsChartSobolev B k 2 (fun y => (u₁ τ).coord x e' y j) := by
      intro y₀ hy₀
      by_cases hmid : |y₀ 1| < L
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const)
          y₀ hmid
        have hopen_patch : IsOpen ((u₁ τ).outward true ⁻¹' (extChartAt T.I x).source) :=
          (isOpen_extChartAt_source (I := T.I) x).preimage
            ((u₁ τ).u.continuous.comp ((QuotientAddGroup.continuous_mk.comp
              (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
              (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous))
        obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.1 hopen_patch y₀ (hpatch hy₀)
        set ρ₀ : ℝ := min r r' / 2
        have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
        have hcl_sub : closure (ball y₀ ρ₀) ⊆ ball y₀ r ∩ ball y₀ r' := fun y hy => by
          rw [closure_ball y₀ hρ₀.ne'] at hy
          have h1 : dist y y₀ ≤ ρ₀ := mem_closedBall.1 hy
          exact ⟨mem_ball.2 (h1.trans_lt (by dsimp [ρ₀]; linarith [min_le_left r r'])),
            mem_ball.2 (h1.trans_lt (by dsimp [ρ₀]; linarith [min_le_right r r']))⟩
        have hs_patch : s.map.inPatch x (ball y₀ ρ₀) := fun y hy => by
          have ⟨h1, h2⟩ := hcl_sub hy
          have heq : (u₁ τ).outward true y = s.map.outward true y :=
            hHraw_mid τ (y 0 : FloerTime) (y 1) (hball h1)
          rw [← heq]; exact hball' h2
        have hs_sob := s.weighted.1 x (ball y₀ ρ₀) isOpen_ball (isCompact_closure_ball y₀ ρ₀) hs_patch n e'
        refine ⟨ball y₀ ρ₀, isOpen_ball, mem_ball_self hρ₀, fun j => ?_⟩
        obtain ⟨G, hG⟩ := hs_sob j
        refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have h1 : |y 1| < L := hball (hcl_sub (subset_closure hy)).1
        show (u₁ τ).coord x e' y j = s.map.coord x e' y j
        simp only [FloerCylinderMap.coord]
        rw [show (u₁ τ).outward true y = s.map.outward true y from hHraw_mid τ _ _ h1]
      · -- Either `y₀ 1 ≥ L` or `y₀ 1 ≤ -L`.
        have hge : L ≤ |y₀ 1| := not_lt.1 hmid
        by_cases hpos : 0 ≤ y₀ 1
        · have hy1 : L - 1 < y₀ 1 := by linarith [abs_of_nonneg hpos]
          -- Smooth map `Φ(t, v) = e' (extChartAt T.I x ((A true).exp t v))` on open `W`.
          let W : Set (ℝ × (Fin (A true).n → ℝ)) :=
            {z | z.2 ∈ (A true).dom (z.1 : FloerTime) ∧
              (A true).exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
          have hW : IsOpen W :=
            (A true).smoothExp.continuousOn.isOpen_inter_preimage (A true).openDom
              (isOpen_extChartAt_source (I := T.I) x)
          let Φ : ℝ × (Fin (A true).n → ℝ) → Fin n → ℝ := fun z =>
            e' (extChartAt T.I x ((A true).exp (z.1 : FloerTime) z.2))
          have hΦ : ContDiffOn ℝ ∞ Φ W := by
            have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A true).n → ℝ)) T.I ∞
                (fun z : ℝ × (Fin (A true).n → ℝ) => (A true).exp (z.1 : FloerTime) z.2) W :=
              (A true).smoothExp.mono fun _ hz => hz.1
            have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A true).n → ℝ)) 𝓘(ℝ, T.E) ∞
                (fun z : ℝ × (Fin (A true).n → ℝ) =>
                  extChartAt T.I x ((A true).exp (z.1 : FloerTime) z.2)) W :=
              (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1
                (fun _ hz => by simpa [extChartAt_source] using hz.2)
            exact e'.contDiff.comp_contDiffOn (by
              have h3 := (contMDiffOn_iff.1 h2).2 (0, 0) 0
              simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
          have hf_cont : ContinuousOn (fun y : PlaneCoord => (y 0, (u₁ τ).logAt true (A true) y))
              (endStrip (L - 1)) := by
            have h1 : ContinuousOn (fun y : PlaneCoord =>
                (y 0, (u₁ τ).outward true y)) (endStrip (L - 1)) :=
              ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
                ((u₁ τ).u.continuous.comp ((QuotientAddGroup.continuous_mk.comp
                  (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
                  (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous))).continuousOn
            refine (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod ?_
            exact (A true).smoothLog.continuousOn.comp h1 fun y hy => hu₁_inTube true τ y hy.le
          have hy₀W : (y₀ 0, (u₁ τ).logAt true (A true) y₀) ∈ W := by
            refine ⟨?_, ?_⟩
            · rw [hu₁_logAt true τ y₀ hy1.le]; exact (hHraw_dom true τ _ _ hy1.le).1
            · rw [(u₁ τ).exp_logAt true (A true) (hu₁_inTube true τ) y₀ hy1.le]
              exact hpatch hy₀
          have hOstrip : IsOpen (endStrip (L - 1)) :=
            isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
          have hpreW : IsOpen (endStrip (L - 1) ∩
              (fun y : PlaneCoord => (y 0, (u₁ τ).logAt true (A true) y)) ⁻¹' W) :=
            hf_cont.isOpen_inter_preimage hOstrip hW
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hpreW y₀ ⟨hy1, hy₀W⟩
          set U₀ : Set PlaneCoord := ball y₀ (r / 2)
          set B₀ : Set PlaneCoord := ball y₀ (r / 4)
          have hclU₀ : closure U₀ ⊆ endStrip (L - 1) ∩
              (fun y : PlaneCoord => (y 0, (u₁ τ).logAt true (A true) y)) ⁻¹' W := fun y hy => by
            rw [closure_ball y₀ (by positivity)] at hy
            exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
          have hK_comp : IsCompact ((fun y : PlaneCoord => (y 0, (u₁ τ).logAt true (A true) y)) '' closure U₀) :=
            (isCompact_closure_ball y₀ (r / 2)).image_of_continuousOn
              (hf_cont.mono fun y hy => (hclU₀ hy).1)
          have hKW : (fun y : PlaneCoord => (y 0, (u₁ τ).logAt true (A true) y)) '' closure U₀ ⊆ W := by
            rintro _ ⟨y, hy, rfl⟩; exact (hclU₀ hy).2
          have hf_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => (u₁ τ).logAt true (A true) y i) := fun i =>
            isChartSobolev_of_tail hδ0 (by linarith) (hu₁_tail true τ) isOpen_ball
              (isCompact_closure_ball y₀ (r / 2)) (fun y hy => (hclU₀ hy).1) i
          have hRne : (∑ i, chartSobolevENorm U₀ k 2 (fun y => (u₁ τ).logAt true (A true) y i)) ≠ ⊤ :=
            ENNReal.sum_ne_top.2 fun i _ => FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hf_sob i)
          have hBU : IsChartRelCompact B₀ U₀ :=
            ⟨isCompact_closure_ball y₀ (r / 4), fun y hy => by
              rw [closure_ball y₀ (by positivity)] at hy
              exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
          obtain ⟨_, _, hcomp⟩ := FloerEndMap.Tube.Comp.compositionGeneralBound
            (A true).n n k hk4 U₀ B₀ isOpen_ball isOpen_ball hBU W _ hW hK_comp hKW Φ hΦ _ hRne
          have hres := (hcomp ((u₁ τ).logAt true (A true))
            (continuous_snd.comp_continuousOn (hf_cont.mono fun y hy => (hclU₀ (subset_closure hy)).1))
            (fun y hy => Set.mem_image_of_mem _ (subset_closure hy)) le_rfl).1
          refine ⟨B₀, isOpen_ball, mem_ball_self (div_pos hr (by norm_num)), fun j => ?_⟩
          obtain ⟨G, hG⟩ := hres j
          refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have hyU : y ∈ endStrip (L - 1) := (hclU₀ (subset_closure (hBU.2 (subset_closure hy)))).1
          show (u₁ τ).coord x e' y j = Φ (y 0, (u₁ τ).logAt true (A true) y) j
          simp only [FloerCylinderMap.coord, Φ]
          rw [(u₁ τ).exp_logAt true (A true) (hu₁_inTube true τ) y hyU.le]
        · -- Negative end: `y₀ 1 ≤ -L`, so `(reflIso false y₀) 1 ≥ L > L - 1`.
          have hy1 : L - 1 < -(y₀ 1) := by linarith [abs_of_neg (not_le.1 hpos)]
          let W : Set (ℝ × (Fin (A false).n → ℝ)) :=
            {z | z.2 ∈ (A false).dom (z.1 : FloerTime) ∧
              (A false).exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
          have hW : IsOpen W :=
            (A false).smoothExp.continuousOn.isOpen_inter_preimage (A false).openDom
              (isOpen_extChartAt_source (I := T.I) x)
          let Φ : ℝ × (Fin (A false).n → ℝ) → Fin n → ℝ := fun z =>
            e' (extChartAt T.I x ((A false).exp (z.1 : FloerTime) z.2))
          have hΦ : ContDiffOn ℝ ∞ Φ W := by
            have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A false).n → ℝ)) T.I ∞
                (fun z : ℝ × (Fin (A false).n → ℝ) => (A false).exp (z.1 : FloerTime) z.2) W :=
              (A false).smoothExp.mono fun _ hz => hz.1
            have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A false).n → ℝ)) 𝓘(ℝ, T.E) ∞
                (fun z : ℝ × (Fin (A false).n → ℝ) =>
                  extChartAt T.I x ((A false).exp (z.1 : FloerTime) z.2)) W :=
              (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1
                (fun _ hz => by simpa [extChartAt_source] using hz.2)
            exact e'.contDiff.comp_contDiffOn (by
              have h3 := (contMDiffOn_iff.1 h2).2 (0, 0) 0
              simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
          have hf_cont : ContinuousOn (fun y : PlaneCoord => (y 0, (u₁ τ).logAt false (A false) y))
              (endStrip (L - 1)) := by
            have h1 : ContinuousOn (fun y : PlaneCoord =>
                (y 0, (u₁ τ).outward false y)) (endStrip (L - 1)) :=
              ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
                ((u₁ τ).u.continuous.comp ((QuotientAddGroup.continuous_mk.comp
                  (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
                  (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.neg))).continuousOn
            refine (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod ?_
            exact (A false).smoothLog.continuousOn.comp h1 fun y hy => hu₁_inTube false τ y hy.le
          set z₀ : PlaneCoord := FloerBridge.reflIso false y₀
          have hz₀0 : z₀ 0 = y₀ 0 := by simp [z₀, FloerBridge.reflIso, FloerEndMap.Tube.refl1]
          have hz₀1 : z₀ 1 = -(y₀ 1) := by simp [z₀, FloerBridge.reflIso, FloerEndMap.Tube.refl1]
          have hz₀_out : (u₁ τ).outward false z₀ = (u₁ τ).outward true y₀ := by
            simp [FloerCylinderMap.outward, hz₀0, hz₀1]
          have hz₀W : (z₀ 0, (u₁ τ).logAt false (A false) z₀) ∈ W := by
            refine ⟨?_, ?_⟩
            · rw [hu₁_logAt false τ z₀ (by rw [hz₀1]; exact hy1.le)]
              have hd := (hHraw_dom false τ (z₀ 0 : FloerTime) (z₀ 1) (by rw [hz₀1]; exact hy1.le)).1
              simpa [FloerCylinderMap.logAt, FloerCylinderMap.outward] using hd
            · rw [(u₁ τ).exp_logAt false (A false) (hu₁_inTube false τ) z₀ (by rw [hz₀1]; exact hy1.le),
                hz₀_out]
              exact hpatch hy₀
          have hOstrip : IsOpen (endStrip (L - 1)) :=
            isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
          have hpreW : IsOpen (endStrip (L - 1) ∩
              (fun y : PlaneCoord => (y 0, (u₁ τ).logAt false (A false) y)) ⁻¹' W) :=
            hf_cont.isOpen_inter_preimage hOstrip hW
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hpreW z₀ ⟨by show L - 1 < z₀ 1; rw [hz₀1]; exact hy1, hz₀W⟩
          set U₀ : Set PlaneCoord := ball z₀ (r / 2)
          set B₀ : Set PlaneCoord := ball z₀ (r / 4)
          have hclU₀ : closure U₀ ⊆ endStrip (L - 1) ∩
              (fun y : PlaneCoord => (y 0, (u₁ τ).logAt false (A false) y)) ⁻¹' W := fun y hy => by
            rw [closure_ball z₀ (by positivity)] at hy
            exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
          have hK_comp : IsCompact ((fun y : PlaneCoord => (y 0, (u₁ τ).logAt false (A false) y)) '' closure U₀) :=
            (isCompact_closure_ball z₀ (r / 2)).image_of_continuousOn
              (hf_cont.mono fun y hy => (hclU₀ hy).1)
          have hKW : (fun y : PlaneCoord => (y 0, (u₁ τ).logAt false (A false) y)) '' closure U₀ ⊆ W := by
            rintro _ ⟨y, hy, rfl⟩; exact (hclU₀ hy).2
          have hf_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => (u₁ τ).logAt false (A false) y i) := fun i =>
            isChartSobolev_of_tail hδ0 (by linarith) (hu₁_tail false τ) isOpen_ball
              (isCompact_closure_ball z₀ (r / 2)) (fun y hy => (hclU₀ hy).1) i
          have hRne : (∑ i, chartSobolevENorm U₀ k 2 (fun y => (u₁ τ).logAt false (A false) y i)) ≠ ⊤ :=
            ENNReal.sum_ne_top.2 fun i _ => FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hf_sob i)
          have hBU : IsChartRelCompact B₀ U₀ :=
            ⟨isCompact_closure_ball z₀ (r / 4), fun y hy => by
              rw [closure_ball z₀ (by positivity)] at hy
              exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
          obtain ⟨_, _, hcomp⟩ := FloerEndMap.Tube.Comp.compositionGeneralBound
            (A false).n n k hk4 U₀ B₀ isOpen_ball isOpen_ball hBU W _ hW hK_comp hKW Φ hΦ _ hRne
          have hres := (hcomp ((u₁ τ).logAt false (A false))
            (continuous_snd.comp_continuousOn (hf_cont.mono fun y hy => (hclU₀ (subset_closure hy)).1))
            (fun y hy => Set.mem_image_of_mem _ (subset_closure hy)) le_rfl).1
          set B₁ : Set PlaneCoord := FloerBridge.reflIso false ⁻¹' B₀
          have hB₁_open : IsOpen B₁ := isOpen_ball.preimage (FloerBridge.reflIso false).continuous
          have hB₁_pre : FloerBridge.reflIso false ⁻¹' B₁ = B₀ := by
            ext y; simp [B₁, refl_involutive]
          refine ⟨B₁, hB₁_open, by show FloerBridge.reflIso false y₀ ∈ B₀; exact mem_ball_self (by linarith : (0 : ℝ) < r / 4), fun j => ?_⟩
          have hsob_B₁ := isChartSobolev_reflect hB₁_open (by rw [hB₁_pre]; exact hres j)
          obtain ⟨G, hG⟩ := hsob_B₁
          refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
          filter_upwards [ae_restrict_mem hB₁_open.measurableSet] with y hy
          have hyB₀ : FloerBridge.reflIso false y ∈ B₀ := hy
          have hyU : FloerBridge.reflIso false y ∈ endStrip (L - 1) :=
            (hclU₀ (subset_closure (hBU.2 (subset_closure hyB₀)))).1
          show (u₁ τ).coord x e' y j = Φ ((FloerBridge.reflIso false y) 0,
            (u₁ τ).logAt false (A false) (FloerBridge.reflIso false y)) j
          simp only [FloerCylinderMap.coord, Φ]
          rw [(u₁ τ).exp_logAt false (A false) (hu₁_inTube false τ) (FloerBridge.reflIso false y) hyU.le]
          have h0 : (FloerBridge.reflIso false y) 0 = y 0 := by
            simp [FloerBridge.reflIso, FloerEndMap.Tube.refl1]
          have h1 : (FloerBridge.reflIso false y) 1 = -(y 1) := by
            simp [FloerBridge.reflIso, FloerEndMap.Tube.refl1]
          simp [FloerCylinderMap.outward, h0, h1]
    choose B hBopen hyB hBsob using hloc
    obtain ⟨F, hFcov⟩ := hVc.elim_finite_subcover (fun p : closure V => B p.1 p.2)
      (fun p => hBopen p.1 p.2)
      (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyB y hy⟩)
    have hVcov : V ⊆ ⋃ p : F, B p.1.1 p.1.2 := fun y hy => by
      obtain ⟨p, hpF, hyp⟩ := Set.mem_iUnion₂.1 (hFcov (subset_closure hy))
      exact Set.mem_iUnion.2 ⟨⟨p, hpF⟩, hyp⟩
    intro j
    exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.finiteCover (↥F) V hV
      (fun p : F => B p.1.1 p.1.2) (fun p => hBopen p.1.1 p.1.2) hVcov
      k 2 FloerLinearization.Continuity.Norms.TgtPatch.two_exp
      (fun _ => fun y => (u₁ τ).coord x e' y j)
      (fun p => hBsob p.1.1 p.1.2 j)
      (fun y => (u₁ τ).coord x e' y j) (fun _ => EventuallyEq.rfl)).1
  have hu₁_weighted : ∀ τ : unitInterval, (u₁ τ).weighted k δ := fun τ =>
    ⟨hu₁_localW τ, fun b => ⟨A b, L, by linarith,
      fun y hy => hu₁_inTube b τ y (by linarith),
      floerTailBound_mono_N (by linarith) (hu₁_tail b τ)⟩⟩
  -- 6. Build the stage path `γ₁`.
  let γ₁ : unitInterval → FloerStage T p q k δ R := fun τ =>
    ⟨s.path, s.small, u₁ τ, hu₁_weighted τ, s.left, s.right⟩
  have hγ₁_zero : γ₁ 0 = s := by
    cases s
    simp only [γ₁, hu₁_zero]
  -- 7. Relative homotopy class preservation via `floerRelativeClass_eq_of_retraction`.
  have hrel : floerRelativeClass (u₁ 1) = floerRelativeClass s.map := by
    refine (floerRelativeClass_eq_of_retraction hεret heret_sm.continuous hrret_inv
      hrret_sm.continuousOn fun y => ?_).symm
    set t : FloerTime := (y 0 : FloerTime)
    set r : ℝ := y 1
    change dist (eret (s.map.u (t, r))) (eret (Hraw 1 (t, r))) < εret
    dsimp only [Hraw]
    by_cases h1 : L ≤ r
    · rw [if_pos h1]
      have hin := (hL_small true t r (by linarith)).1
      have hlog := (hL_small true t r (by linarith)).2
      have hdom := (hHraw_dom true 1 t r (by linarith)).2
      simp only [↓reduceIte] at hin hlog hdom
      have hlog' : ‖(A true).log t (s.map.u (t, r))‖ ≤ ρ true := by linarith [hρ_pos true]
      have hdom' : ‖(1 - ((1 : unitInterval) : ℝ) * χ r) • (A true).log t (s.map.u (t, r))‖ ≤ ρ true := by
        linarith [hρ_pos true]
      have hdist := hρ_dist true t _ _ hlog' hdom'
      rwa [((A true).exp_log t _ hin).2] at hdist
    · by_cases h2 : r ≤ -L
      · rw [if_neg h1, if_pos h2]
        have hin := (hL_small false t (-r) (by linarith)).1
        have hlog := (hL_small false t (-r) (by linarith)).2
        have hdom := (hHraw_dom false 1 t (-r) (by linarith)).2
        simp only [Bool.false_eq_true, ↓reduceIte, neg_neg] at hin hlog hdom
        have hlog' : ‖(A false).log t (s.map.u (t, r))‖ ≤ ρ false := by linarith [hρ_pos false]
        have hdom' : ‖(1 - ((1 : unitInterval) : ℝ) * χ (-r)) • (A false).log t (s.map.u (t, r))‖ ≤ ρ false := by
          linarith [hρ_pos false]
        have hdist := hρ_dist false t _ _ hlog' hdom'
        rwa [((A false).exp_log t _ hin).2] at hdist
      · rw [if_neg h1, if_neg h2, dist_self]
        exact hεret
  -- 8. Continuity of `γ₁` in `FloerStage.standard`.
  have hγ₁_cont : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R) γ₁ := by
    rw [← FloerEndMap.Topo.stage_topology_eq A L (by linarith)]
    unfold FloerStage.topology
    letI : TopologicalSpace (FloerPair T p q) :=
      TopologicalSpace.generateFrom {S | FloerBasic k δ (fun b => {A b}) L S}
    rw [continuous_induced_rng]
    rw [continuous_generateFrom_iff]
    rintro S hS
    cases hS with
    | h a x j K hc hv ε hε =>
      change IsOpen {τ : unitInterval | ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (s.path.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε}
      by_cases hp : ∀ y ∈ K,
          ‖iteratedFDeriv ℝ j (s.path.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε
      · convert isOpen_univ; ext τ; exact iff_true_intro hp
      · convert isOpen_empty; ext τ; exact iff_false_intro hp
    | j a x v j K hc hv ε hε =>
      change IsOpen {τ : unitInterval | ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (s.path.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε}
      by_cases hp : ∀ y ∈ K,
          ‖iteratedFDeriv ℝ j (s.path.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε
      · convert isOpen_univ; ext τ; exact iff_true_intro hp
      · convert isOpen_empty; ext τ; exact iff_false_intro hp
    | tail a ha b A' hA' N hLN ha_end ε hε =>
      rw [Set.mem_singleton_iff] at hA'
      subst hA'
      rw [Metric.isOpen_iff]
      intro τ₀ ⟨_, htail₀⟩
      obtain ⟨ε₁, hε₁, hadd⟩ := floerTailBound_add_small hε htail₀
      have hχlog : FloerTailBound k δ N (fun y => χ (y 1) • s.map.logAt b (A b) y) ⊤ :=
        floerTailBound_mul_smooth_s (floerTailBound_mono_N (by linarith) (hs_tail b))
          hχ_sm (smoothTransition_iteratedDeriv_bounded L)
      obtain ⟨η, hη, hsmul⟩ := floerTailBound_smul hχlog hε₁
      refine ⟨η, hη, fun τ hτ => ?_⟩
      refine ⟨fun y hy => hu₁_inTube b τ y (by linarith), ?_⟩
      have hdist : |(τ₀ : ℝ) - (τ : ℝ)| < η := by
        simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using mem_ball.1 hτ
      have hsum := hadd _ (hsmul ((τ₀ : ℝ) - (τ : ℝ)) hdist)
      obtain ⟨G, hG, hGlt⟩ := hsum
      refine ⟨G, fun i ab hab => ?_, hGlt⟩
      refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
      refine (chartWeakDerivWord_congr (endStrip N) (chartDirectionWord ab) ?_ _).2 (hG i ab hab).1
      filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
      have hyN : N < y 1 := hy
      have hyL : L - 1 ≤ y 1 := by linarith
      show (u₁ τ).logAt b (A b) y i - a.logAt b (A b) y i =
        ((u₁ τ₀).logAt b (A b) y i - a.logAt b (A b) y i) +
          ((τ₀ : ℝ) - (τ : ℝ)) * (χ (y 1) * s.map.logAt b (A b) y i)
      rw [hu₁_logAt b τ y hyL, hu₁_logAt b τ₀ y hyL]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    | core a ha x V hV hVc ha_patch n e' ε hε =>
      rw [Metric.isOpen_iff]
      intro τ₀ ⟨hpatch₀, hnorm₀⟩
      -- (a) Openness of `inPatch x V` near `τ₀`.
      have hpatch_nbhd : ∃ η₀ > 0, ∀ τ : unitInterval, dist τ τ₀ < η₀ → (u₁ τ).inPatch x V := by
        have hopen_src : IsOpen {p : unitInterval × PlaneCoord |
            (u₁ p.1).outward true p.2 ∈ (extChartAt T.I x).source} :=
          (isOpen_extChartAt_source (I := T.I) x).preimage
            (hHraw_cont.comp (continuous_fst.prod_mk
              ((QuotientAddGroup.continuous_mk.comp
                ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)).prod_mk
                ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd))))
        have hsub : ({τ₀} : Set unitInterval) ×ˢ closure V ⊆
            {p : unitInterval × PlaneCoord | (u₁ p.1).outward true p.2 ∈ (extChartAt T.I x).source} := by
          rintro ⟨τ, y⟩ ⟨hτ, hy⟩
          rw [Set.mem_singleton_iff] at hτ; subst hτ
          exact hpatch₀ hy
        obtain ⟨U₁, _, hU₁, _, hτ₀U₁, hVcU₂, hprod⟩ :=
          generalized_tube_lemma isCompact_singleton hVc hopen_src hsub
        obtain ⟨η₀, hη₀, hball⟩ := Metric.isOpen_iff.1 hU₁ τ₀ (hτ₀U₁ rfl)
        exact ⟨η₀, hη₀, fun τ hτ y hy => hprod (Set.mk_mem_prod (hball (mem_ball.2 hτ)) (hVcU₂ hy))⟩
      obtain ⟨η₀, hη₀, hpatch_near⟩ := hpatch_nbhd
      -- (b) Margin `ε' > 0` below `ε` for all coordinates `i : Fin n`.
      have hmargin : ∃ ε' > 0, ∀ i : Fin n,
          chartSobolevENorm V k 2 (fun y => (u₁ τ₀).coord x e' y i - a.coord x e' y i) +
            ENNReal.ofReal ε' < ENNReal.ofReal ε := by
        have hlt_real : ∀ i : Fin n,
            (chartSobolevENorm V k 2 (fun y => (u₁ τ₀).coord x e' y i - a.coord x e' y i)).toReal < ε := by
          intro i
          have hne : chartSobolevENorm V k 2 (fun y => (u₁ τ₀).coord x e' y i - a.coord x e' y i) ≠ ⊤ :=
            ((hnorm₀ i).trans ENNReal.ofReal_lt_top).ne
          exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (by rw [ENNReal.ofReal_toReal hne]; exact hnorm₀ i)
        by_cases hn : Nonempty (Fin n)
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
            (fun i : Fin n => (chartSobolevENorm V k 2
              (fun y => (u₁ τ₀).coord x e' y i - a.coord x e' y i)).toReal) Finset.univ_nonempty
          set M := (chartSobolevENorm V k 2
            (fun y => (u₁ τ₀).coord x e' y i₀ - a.coord x e' y i₀)).toReal
          refine ⟨(ε - M) / 2, by linarith [hlt_real i₀], fun i => ?_⟩
          have hne : chartSobolevENorm V k 2 (fun y => (u₁ τ₀).coord x e' y i - a.coord x e' y i) ≠ ⊤ :=
            ((hnorm₀ i).trans ENNReal.ofReal_lt_top).ne
          rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith [hlt_real i₀])]
          refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
          have hle := hi₀ i (Finset.mem_univ i)
          linarith [hlt_real i₀]
        · refine ⟨ε / 2, by positivity, fun i => (hn ⟨i⟩).elim⟩
      obtain ⟨ε', hε', hmargin_lt⟩ := hmargin
      -- (c) Locally on balls `B y₀` covering `closure V`, `chartSobolevENorm (B y₀) k 2 (diff) → 0`.
      have hloc_cont : ∀ y₀ ∈ closure V, ∃ B : Set PlaneCoord, IsOpen B ∧ y₀ ∈ B ∧
          ∀ α > 0, ∃ η > 0, ∀ τ : unitInterval, dist τ τ₀ < η →
            ∀ j : Fin n, chartSobolevENorm B k 2
              (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) < ENNReal.ofReal α := by
        intro y₀ hy₀
        by_cases hmid : |y₀ 1| < L
        · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
            (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const)
            y₀ hmid
          refine ⟨ball y₀ r, isOpen_ball, mem_ball_self hr, fun α hα => ⟨1, zero_lt_one, fun τ _ j => ?_⟩⟩
          have hzero : (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) =ᵐ[volume.restrict (ball y₀ r)]
              fun _ => (0 : ℝ) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            have h1 : |y 1| < L := hball hy
            simp only [FloerCylinderMap.coord]
            rw [show (u₁ τ).outward true y = s.map.outward true y from hHraw_mid τ _ _ h1,
              show (u₁ τ₀).outward true y = s.map.outward true y from hHraw_mid τ₀ _ _ h1, sub_self]
          have h0 : chartSobolevENorm (ball y₀ r) k 2
              (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) = 0 := by
            refine le_antisymm ?_ (zero_le _)
            have hw : HasChartWeakJet (ball y₀ r) k 2
                (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) (fun _ _ => 0) := fun ab _ =>
              ⟨chartWeakDerivWord_zero (ball y₀ r) (chartDirectionWord ab) hzero, Memℒp.zero⟩
            refine (FloerModels.enorm_le_sum_eLpNorm hw).trans ?_
            simp
          rw [h0]
          exact ENNReal.ofReal_pos.2 hα
        · have hge : L ≤ |y₀ 1| := not_lt.1 hmid
          by_cases hpos : 0 ≤ y₀ 1
          · -- Positive end `y₀ 1 ≥ L > L - 1`.
            have hy1 : L - 1 < y₀ 1 := by linarith [abs_of_nonneg hpos]
            let W : Set (ℝ × (Fin (A true).n → ℝ)) :=
              {z | z.2 ∈ (A true).dom (z.1 : FloerTime) ∧
                (A true).exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
            have hW : IsOpen W :=
              (A true).smoothExp.continuousOn.isOpen_inter_preimage (A true).openDom
                (isOpen_extChartAt_source (I := T.I) x)
            let Φ : ℝ × (Fin (A true).n → ℝ) → Fin n → ℝ := fun z =>
              e' (extChartAt T.I x ((A true).exp (z.1 : FloerTime) z.2))
            have hΦ : ContDiffOn ℝ ∞ Φ W := by
              have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A true).n → ℝ)) T.I ∞
                  (fun z : ℝ × (Fin (A true).n → ℝ) => (A true).exp (z.1 : FloerTime) z.2) W :=
                (A true).smoothExp.mono fun _ hz => hz.1
              have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A true).n → ℝ)) 𝓘(ℝ, T.E) ∞
                  (fun z : ℝ × (Fin (A true).n → ℝ) =>
                    extChartAt T.I x ((A true).exp (z.1 : FloerTime) z.2)) W :=
                (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1
                  (fun _ hz => by simpa [extChartAt_source] using hz.2)
              exact e'.contDiff.comp_contDiffOn (by
                have h3 := (contMDiffOn_iff.1 h2).2 (0, 0) 0
                simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
            have hjoint : ContinuousOn (fun p : unitInterval × PlaneCoord =>
                (p.2 0, (u₁ p.1).logAt true (A true) p.2))
                (Set.univ ×ˢ endStrip (L - 1)) := by
              have h1 : ContinuousOn (fun p : unitInterval × PlaneCoord =>
                  (p.2 0, (u₁ p.1).outward true p.2)) (Set.univ ×ˢ endStrip (L - 1)) :=
                (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk
                  (hHraw_cont.comp (continuous_fst.prod_mk
                    ((QuotientAddGroup.continuous_mk.comp
                      ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)).prod_mk
                      ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd))))).continuousOn
              refine ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn.prod ?_
              exact (A true).smoothLog.continuousOn.comp h1 fun p hp => hu₁_inTube true p.1 p.2 hp.2.le
            have hy₀W : (y₀ 0, (u₁ τ₀).logAt true (A true) y₀) ∈ W := by
              refine ⟨?_, ?_⟩
              · rw [hu₁_logAt true τ₀ y₀ hy1.le]; exact (hHraw_dom true τ₀ _ _ hy1.le).1
              · rw [(u₁ τ₀).exp_logAt true (A true) (hu₁_inTube true τ₀) y₀ hy1.le]
                exact hpatch₀ hy₀
            have hOstrip : IsOpen (endStrip (L - 1)) :=
              isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
            have hpreW : IsOpen ((Set.univ ×ˢ endStrip (L - 1)) ∩
                (fun p : unitInterval × PlaneCoord => (p.2 0, (u₁ p.1).logAt true (A true) p.2)) ⁻¹' W) :=
              hjoint.isOpen_inter_preimage (isOpen_univ.prod hOstrip) hW
            obtain ⟨I₁, I₂, hI₁, hI₂, hτ₀I₁, hy₀I₂, hprodW⟩ :=
              isOpen_prod_iff.1 hpreW τ₀ y₀ ⟨⟨trivial, hy1⟩, hy₀W⟩
            obtain ⟨η₁, hη₁, hball₁⟩ := Metric.isOpen_iff.1 hI₁ τ₀ hτ₀I₁
            obtain ⟨r, hr, hball₂⟩ := Metric.isOpen_iff.1 hI₂ y₀ hy₀I₂
            set U₀ : Set PlaneCoord := ball y₀ (r / 2)
            set B₀ : Set PlaneCoord := ball y₀ (r / 4)
            have hclU₀ : closure U₀ ⊆ I₂ := fun y hy => by
              rw [closure_ball y₀ (by positivity)] at hy
              exact hball₂ (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
            have hclU₀_strip : closure U₀ ⊆ endStrip (L - 1) := fun y hy =>
              (hprodW (Set.mk_mem_prod hτ₀I₁ (hclU₀ hy))).1.2
            have hclI₁ : closedBall τ₀ (η₁ / 2) ⊆ I₁ := fun τ hτ =>
              hball₁ (mem_ball.2 ((mem_closedBall.1 hτ).trans_lt (by linarith)))
            let K : Set (ℝ × (Fin (A true).n → ℝ)) :=
              (fun p : unitInterval × PlaneCoord => (p.2 0, (u₁ p.1).logAt true (A true) p.2)) ''
                (closedBall τ₀ (η₁ / 2) ×ˢ closure U₀)
            have hK_comp : IsCompact K :=
              ((isCompact_closedBall τ₀ (η₁ / 2)).prod (isCompact_closure_ball y₀ (r / 2))).image_of_continuousOn
                (hjoint.mono fun p hp => ⟨trivial, hclU₀_strip hp.2⟩)
            have hKW : K ⊆ W := by
              rintro _ ⟨⟨τ, y⟩, ⟨hτ, hy⟩, rfl⟩
              exact (hprodW ⟨hclI₁ hτ, hclU₀ hy⟩).2
            have hBU : IsChartRelCompact B₀ U₀ :=
              ⟨isCompact_closure_ball y₀ (r / 4), fun y hy => by
                rw [closure_ball y₀ (by positivity)] at hy
                exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
            have hf₀_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => (u₁ τ₀).logAt true (A true) y i) := fun i =>
              isChartSobolev_of_tail hδ0 (by linarith) (hu₁_tail true τ₀) isOpen_ball
                (isCompact_closure_ball y₀ (r / 2)) hclU₀_strip i
            have hg_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => χ (y 1) * s.map.logAt true (A true) y i) := fun i =>
              isChartSobolev_of_tail hδ0 (by linarith)
                (floerTailBound_mul_smooth_s (hs_tail true) hχ_sm (smoothTransition_iteratedDeriv_bounded L))
                isOpen_ball (isCompact_closure_ball y₀ (r / 2)) hclU₀_strip i
            set Mg : ℝ≥0∞ := ∑ i, chartSobolevENorm U₀ k 2 (fun y => χ (y 1) * s.map.logAt true (A true) y i)
            have hMg_ne : Mg ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ =>
              FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hg_sob i)
            refine ⟨B₀, isOpen_ball, mem_ball_self (div_pos hr (by norm_num)), fun α hα => ?_⟩
            obtain ⟨η₂, hη₂, hcomp⟩ := comp_enorm_tendsto hk4 isOpen_ball
              (isCompact_closure_ball y₀ (r / 2)) isOpen_ball hBU hW hK_comp hKW Φ hΦ
              ((u₁ τ₀).logAt true (A true))
              (continuous_snd.comp_continuousOn (hjoint.comp
                (continuous_const.prod_mk continuous_id).continuousOn
                fun y hy => Set.mk_mem_prod trivial (hclU₀_strip (subset_closure hy))))
              (fun y hy => ⟨(τ₀, y), ⟨mem_closedBall_self (by linarith : (0 : ℝ) ≤ η₁ / 2), subset_closure hy⟩, rfl⟩)
              hf₀_sob hα
            set η : ℝ := min (η₁ / 2) (η₂ / (Mg.toReal + 1))
            have hη : 0 < η := by
              dsimp [η]; have := ENNReal.toReal_nonneg (a := Mg); positivity
            refine ⟨η, hη, fun τ hτ j => ?_⟩
            have hτ_cb : τ ∈ closedBall τ₀ (η₁ / 2) :=
              mem_closedBall.2 (hτ.le.trans (min_le_left _ _))
            have hdiff_le : (∑ i, chartSobolevENorm U₀ k 2
                (fun y => (u₁ τ).logAt true (A true) y i - (u₁ τ₀).logAt true (A true) y i)) ≤
                ENNReal.ofReal η₂ := by
              have hterm : ∀ i, chartSobolevENorm U₀ k 2
                  (fun y => (u₁ τ).logAt true (A true) y i - (u₁ τ₀).logAt true (A true) y i) ≤
                  ENNReal.ofReal |(τ₀ : ℝ) - (τ : ℝ)| *
                    chartSobolevENorm U₀ k 2 (fun y => χ (y 1) * s.map.logAt true (A true) y i) := by
                intro i
                set c : ℝ := (τ₀ : ℝ) - (τ : ℝ)
                have hceq : (fun y => (u₁ τ).logAt true (A true) y i - (u₁ τ₀).logAt true (A true) y i) =ᵐ[volume.restrict U₀]
                    fun y => c * (χ (y 1) * s.map.logAt true (A true) y i) := by
                  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
                  have hyL : L - 1 ≤ y 1 := (hclU₀_strip (subset_closure hy)).le
                  rw [hu₁_logAt true τ y hyL, hu₁_logAt true τ₀ y hyL]
                  simp only [Pi.smul_apply, smul_eq_mul, c]; ring
                rw [chartSobolevENorm_congr_ae hceq]
                exact chartSobolevENorm_const_mul_le c _
              calc (∑ i, chartSobolevENorm U₀ k 2
                    (fun y => (u₁ τ).logAt true (A true) y i - (u₁ τ₀).logAt true (A true) y i))
                  ≤ ∑ i, ENNReal.ofReal |(τ₀ : ℝ) - (τ : ℝ)| *
                      chartSobolevENorm U₀ k 2 (fun y => χ (y 1) * s.map.logAt true (A true) y i) :=
                    Finset.sum_le_sum fun i _ => hterm i
                _ = ENNReal.ofReal |(τ₀ : ℝ) - (τ : ℝ)| * Mg := (Finset.mul_sum _ _ _).symm
                _ ≤ ENNReal.ofReal (η₂ / (Mg.toReal + 1)) * ENNReal.ofReal (Mg.toReal + 1) := by
                    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
                    · have : |(τ₀ : ℝ) - (τ : ℝ)| < η := by
                        simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hτ
                      exact this.le.trans (min_le_right _ _)
                    · conv_lhs => rw [← ENNReal.ofReal_toReal hMg_ne]
                      exact ENNReal.ofReal_le_ofReal (by linarith)
                _ = ENNReal.ofReal (η₂ / (Mg.toReal + 1) * (Mg.toReal + 1)) :=
                    (ENNReal.ofReal_mul (by have := ENNReal.toReal_nonneg (a := Mg); positivity)).symm
                _ = ENNReal.ofReal η₂ := by
                    congr 1
                    have hpos : (0 : ℝ) < Mg.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := Mg)]
                    exact div_mul_cancel₀ η₂ hpos.ne'
            have hres := (hcomp ((u₁ τ).logAt true (A true))
              (continuous_snd.comp_continuousOn (hjoint.comp
                (continuous_const.prod_mk continuous_id).continuousOn
                fun y hy => Set.mk_mem_prod trivial (hclU₀_strip (subset_closure hy))))
              (fun y hy => ⟨(τ, y), ⟨hτ_cb, subset_closure hy⟩, rfl⟩)
              hdiff_le).2
            have heq_coord : chartSobolevENorm B₀ k 2
                (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) =
                chartSobolevENorm B₀ k 2
                  (fun y => Φ (y 0, (u₁ τ).logAt true (A true) y) j - Φ (y 0, (u₁ τ₀).logAt true (A true) y) j) := by
              have hae : (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) =ᵐ[volume.restrict B₀]
                  fun y => Φ (y 0, (u₁ τ).logAt true (A true) y) j - Φ (y 0, (u₁ τ₀).logAt true (A true) y) j := by
                filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
                have hyU : y ∈ endStrip (L - 1) := hclU₀_strip (subset_closure (hBU.2 (subset_closure hy)))
                simp only [FloerCylinderMap.coord, Φ]
                rw [(u₁ τ).exp_logAt true (A true) (hu₁_inTube true τ) y hyU.le,
                  (u₁ τ₀).exp_logAt true (A true) (hu₁_inTube true τ₀) y hyU.le]
              exact chartSobolevENorm_congr_ae hae
            rw [heq_coord]
            exact lt_of_le_of_lt (Finset.single_le_sum
              (f := fun j' => chartSobolevENorm B₀ k 2
                (fun y => Φ (y 0, (u₁ τ).logAt true (A true) y) j' - Φ (y 0, (u₁ τ₀).logAt true (A true) y) j'))
              (fun _ _ => zero_le _) (Finset.mem_univ j)) hres
          · -- Negative end `y₀ 1 ≤ -L`.
            have hy1 : L - 1 < -(y₀ 1) := by linarith [abs_of_neg (not_le.1 hpos)]
            let W : Set (ℝ × (Fin (A false).n → ℝ)) :=
              {z | z.2 ∈ (A false).dom (z.1 : FloerTime) ∧
                (A false).exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
            have hW : IsOpen W :=
              (A false).smoothExp.continuousOn.isOpen_inter_preimage (A false).openDom
                (isOpen_extChartAt_source (I := T.I) x)
            let Φ : ℝ × (Fin (A false).n → ℝ) → Fin n → ℝ := fun z =>
              e' (extChartAt T.I x ((A false).exp (z.1 : FloerTime) z.2))
            have hΦ : ContDiffOn ℝ ∞ Φ W := by
              have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A false).n → ℝ)) T.I ∞
                  (fun z : ℝ × (Fin (A false).n → ℝ) => (A false).exp (z.1 : FloerTime) z.2) W :=
                (A false).smoothExp.mono fun _ hz => hz.1
              have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (A false).n → ℝ)) 𝓘(ℝ, T.E) ∞
                  (fun z : ℝ × (Fin (A false).n → ℝ) =>
                    extChartAt T.I x ((A false).exp (z.1 : FloerTime) z.2)) W :=
                (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1
                  (fun _ hz => by simpa [extChartAt_source] using hz.2)
              exact e'.contDiff.comp_contDiffOn (by
                have h3 := (contMDiffOn_iff.1 h2).2 (0, 0) 0
                simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
            have hjoint : ContinuousOn (fun p : unitInterval × PlaneCoord =>
                (p.2 0, (u₁ p.1).logAt false (A false) p.2))
                (Set.univ ×ˢ endStrip (L - 1)) := by
              have h1 : ContinuousOn (fun p : unitInterval × PlaneCoord =>
                  (p.2 0, (u₁ p.1).outward false p.2)) (Set.univ ×ˢ endStrip (L - 1)) :=
                (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk
                  (hHraw_cont.comp (continuous_fst.prod_mk
                    ((QuotientAddGroup.continuous_mk.comp
                      ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)).prod_mk
                      ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).neg)))).continuousOn
              refine ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).continuousOn.prod ?_
              exact (A false).smoothLog.continuousOn.comp h1 fun p hp => hu₁_inTube false p.1 p.2 hp.2.le
            set z₀ : PlaneCoord := FloerBridge.reflIso false y₀
            have hz₀0 : z₀ 0 = y₀ 0 := by simp [z₀, FloerBridge.reflIso, FloerEndMap.Tube.refl1]
            have hz₀1 : z₀ 1 = -(y₀ 1) := by simp [z₀, FloerBridge.reflIso, FloerEndMap.Tube.refl1]
            have hz₀_out : (u₁ τ₀).outward false z₀ = (u₁ τ₀).outward true y₀ := by
              simp [FloerCylinderMap.outward, hz₀0, hz₀1]
            have hz₀W : (z₀ 0, (u₁ τ₀).logAt false (A false) z₀) ∈ W := by
              refine ⟨?_, ?_⟩
              · rw [hu₁_logAt false τ₀ z₀ (by rw [hz₀1]; exact hy1.le)]
                have hd := (hHraw_dom false τ₀ (z₀ 0 : FloerTime) (z₀ 1) (by rw [hz₀1]; exact hy1.le)).1
                simpa [FloerCylinderMap.logAt, FloerCylinderMap.outward] using hd
              · rw [(u₁ τ₀).exp_logAt false (A false) (hu₁_inTube false τ₀) z₀ (by rw [hz₀1]; exact hy1.le),
                  hz₀_out]
                exact hpatch₀ hy₀
            have hOstrip : IsOpen (endStrip (L - 1)) :=
              isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
            have hpreW : IsOpen ((Set.univ ×ˢ endStrip (L - 1)) ∩
                (fun p : unitInterval × PlaneCoord => (p.2 0, (u₁ p.1).logAt false (A false) p.2)) ⁻¹' W) :=
              hjoint.isOpen_inter_preimage (isOpen_univ.prod hOstrip) hW
            obtain ⟨I₁, I₂, hI₁, hI₂, hτ₀I₁, hz₀I₂, hprodW⟩ :=
              isOpen_prod_iff.1 hpreW τ₀ z₀ ⟨⟨trivial, by show L - 1 < z₀ 1; rw [hz₀1]; exact hy1⟩, hz₀W⟩
            obtain ⟨η₁, hη₁, hball₁⟩ := Metric.isOpen_iff.1 hI₁ τ₀ hτ₀I₁
            obtain ⟨r, hr, hball₂⟩ := Metric.isOpen_iff.1 hI₂ z₀ hz₀I₂
            set U₀ : Set PlaneCoord := ball z₀ (r / 2)
            set B₀ : Set PlaneCoord := ball z₀ (r / 4)
            have hclU₀ : closure U₀ ⊆ I₂ := fun y hy => by
              rw [closure_ball z₀ (by positivity)] at hy
              exact hball₂ (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
            have hclU₀_strip : closure U₀ ⊆ endStrip (L - 1) := fun y hy =>
              (hprodW (Set.mk_mem_prod hτ₀I₁ (hclU₀ hy))).1.2
            have hclI₁ : closedBall τ₀ (η₁ / 2) ⊆ I₁ := fun τ hτ =>
              hball₁ (mem_ball.2 ((mem_closedBall.1 hτ).trans_lt (by linarith)))
            let K : Set (ℝ × (Fin (A false).n → ℝ)) :=
              (fun p : unitInterval × PlaneCoord => (p.2 0, (u₁ p.1).logAt false (A false) p.2)) ''
                (closedBall τ₀ (η₁ / 2) ×ˢ closure U₀)
            have hK_comp : IsCompact K :=
              ((isCompact_closedBall τ₀ (η₁ / 2)).prod (isCompact_closure_ball z₀ (r / 2))).image_of_continuousOn
                (hjoint.mono fun p hp => ⟨trivial, hclU₀_strip hp.2⟩)
            have hKW : K ⊆ W := by
              rintro _ ⟨⟨τ, y⟩, ⟨hτ, hy⟩, rfl⟩
              exact (hprodW ⟨hclI₁ hτ, hclU₀ hy⟩).2
            have hBU : IsChartRelCompact B₀ U₀ :=
              ⟨isCompact_closure_ball z₀ (r / 4), fun y hy => by
                rw [closure_ball z₀ (by positivity)] at hy
                exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
            have hf₀_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => (u₁ τ₀).logAt false (A false) y i) := fun i =>
              isChartSobolev_of_tail hδ0 (by linarith) (hu₁_tail false τ₀) isOpen_ball
                (isCompact_closure_ball z₀ (r / 2)) hclU₀_strip i
            have hg_sob : ∀ i, IsChartSobolev U₀ k 2 (fun y => χ (y 1) * s.map.logAt false (A false) y i) := fun i =>
              isChartSobolev_of_tail hδ0 (by linarith)
                (floerTailBound_mul_smooth_s (hs_tail false) hχ_sm (smoothTransition_iteratedDeriv_bounded L))
                isOpen_ball (isCompact_closure_ball z₀ (r / 2)) hclU₀_strip i
            set Mg : ℝ≥0∞ := ∑ i, chartSobolevENorm U₀ k 2 (fun y => χ (y 1) * s.map.logAt false (A false) y i)
            have hMg_ne : Mg ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ =>
              FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hg_sob i)
            set B₁ : Set PlaneCoord := FloerBridge.reflIso false ⁻¹' B₀
            have hB₁_open : IsOpen B₁ := isOpen_ball.preimage (FloerBridge.reflIso false).continuous
            have hB₁_pre : FloerBridge.reflIso false ⁻¹' B₁ = B₀ := by
              ext y; simp [B₁, refl_involutive]
            refine ⟨B₁, hB₁_open, by show FloerBridge.reflIso false y₀ ∈ B₀; exact mem_ball_self (by linarith : (0 : ℝ) < r / 4), fun α hα => ?_⟩
            set Ck : ℝ := ((chartMultiIndices k).card : ℝ) + 1
            have hCk_pos : 0 < Ck := by dsimp [Ck]; positivity
            obtain ⟨η₂, hη₂, hcomp⟩ := comp_enorm_tendsto hk4 isOpen_ball
              (isCompact_closure_ball z₀ (r / 2)) isOpen_ball hBU hW hK_comp hKW Φ hΦ
              ((u₁ τ₀).logAt false (A false))
              (continuous_snd.comp_continuousOn (hjoint.comp
                (continuous_const.prod_mk continuous_id).continuousOn
                fun y hy => Set.mk_mem_prod trivial (hclU₀_strip (subset_closure hy))))
              (fun y hy => ⟨(τ₀, y), ⟨mem_closedBall_self (by linarith : (0 : ℝ) ≤ η₁ / 2), subset_closure hy⟩, rfl⟩)
              hf₀_sob (div_pos hα hCk_pos)
            set η : ℝ := min (η₁ / 2) (η₂ / (Mg.toReal + 1))
            have hη : 0 < η := by
              dsimp [η]; have := ENNReal.toReal_nonneg (a := Mg); positivity
            refine ⟨η, hη, fun τ hτ j => ?_⟩
            have hτ_cb : τ ∈ closedBall τ₀ (η₁ / 2) :=
              mem_closedBall.2 (hτ.le.trans (min_le_left _ _))
            have hdiff_le : (∑ i, chartSobolevENorm U₀ k 2
                (fun y => (u₁ τ).logAt false (A false) y i - (u₁ τ₀).logAt false (A false) y i)) ≤
                ENNReal.ofReal η₂ := by
              have hterm : ∀ i, chartSobolevENorm U₀ k 2
                  (fun y => (u₁ τ).logAt false (A false) y i - (u₁ τ₀).logAt false (A false) y i) ≤
                  ENNReal.ofReal |(τ₀ : ℝ) - (τ : ℝ)| *
                    chartSobolevENorm U₀ k 2 (fun y => χ (y 1) * s.map.logAt false (A false) y i) := by
                intro i
                set c : ℝ := (τ₀ : ℝ) - (τ : ℝ)
                have hceq : (fun y => (u₁ τ).logAt false (A false) y i - (u₁ τ₀).logAt false (A false) y i) =ᵐ[volume.restrict U₀]
                    fun y => c * (χ (y 1) * s.map.logAt false (A false) y i) := by
                  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
                  have hyL : L - 1 ≤ y 1 := (hclU₀_strip (subset_closure hy)).le
                  rw [hu₁_logAt false τ y hyL, hu₁_logAt false τ₀ y hyL]
                  simp only [Pi.smul_apply, smul_eq_mul, c]; ring
                rw [chartSobolevENorm_congr_ae hceq]
                exact chartSobolevENorm_const_mul_le c _
              calc (∑ i, chartSobolevENorm U₀ k 2
                    (fun y => (u₁ τ).logAt false (A false) y i - (u₁ τ₀).logAt false (A false) y i))
                  ≤ ∑ i, ENNReal.ofReal |(τ₀ : ℝ) - (τ : ℝ)| *
                      chartSobolevENorm U₀ k 2 (fun y => χ (y 1) * s.map.logAt false (A false) y i) :=
                    Finset.sum_le_sum fun i _ => hterm i
                _ = ENNReal.ofReal |(τ₀ : ℝ) - (τ : ℝ)| * Mg := (Finset.mul_sum _ _ _).symm
                _ ≤ ENNReal.ofReal (η₂ / (Mg.toReal + 1)) * ENNReal.ofReal (Mg.toReal + 1) := by
                    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
                    · have : |(τ₀ : ℝ) - (τ : ℝ)| < η := by
                        simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hτ
                      exact this.le.trans (min_le_right _ _)
                    · conv_lhs => rw [← ENNReal.ofReal_toReal hMg_ne]
                      exact ENNReal.ofReal_le_ofReal (by linarith)
                _ = ENNReal.ofReal (η₂ / (Mg.toReal + 1) * (Mg.toReal + 1)) :=
                    (ENNReal.ofReal_mul (by have := ENNReal.toReal_nonneg (a := Mg); positivity)).symm
                _ = ENNReal.ofReal η₂ := by
                    congr 1
                    have hpos : (0 : ℝ) < Mg.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := Mg)]
                    exact div_mul_cancel₀ η₂ hpos.ne'
            obtain ⟨hsob_B₀, hlt_B₀⟩ := hcomp ((u₁ τ).logAt false (A false))
              (continuous_snd.comp_continuousOn (hjoint.comp
                (continuous_const.prod_mk continuous_id).continuousOn
                fun y hy => Set.mk_mem_prod trivial (hclU₀_strip (subset_closure hy))))
              (fun y hy => ⟨(τ, y), ⟨hτ_cb, subset_closure hy⟩, rfl⟩)
              hdiff_le
            have hae_B₁ : (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) =ᵐ[volume.restrict B₁]
                fun y => Φ ((FloerBridge.reflIso false y) 0, (u₁ τ).logAt false (A false) (FloerBridge.reflIso false y)) j -
                  Φ ((FloerBridge.reflIso false y) 0, (u₁ τ₀).logAt false (A false) (FloerBridge.reflIso false y)) j := by
              filter_upwards [ae_restrict_mem hB₁_open.measurableSet] with y hy
              have hyB₀ : FloerBridge.reflIso false y ∈ B₀ := hy
              have hyU : FloerBridge.reflIso false y ∈ endStrip (L - 1) :=
                hclU₀_strip (subset_closure (hBU.2 (subset_closure hyB₀)))
              simp only [FloerCylinderMap.coord, Φ]
              rw [(u₁ τ).exp_logAt false (A false) (hu₁_inTube false τ) (FloerBridge.reflIso false y) hyU.le,
                (u₁ τ₀).exp_logAt false (A false) (hu₁_inTube false τ₀) (FloerBridge.reflIso false y) hyU.le]
              have h0 : (FloerBridge.reflIso false y) 0 = y 0 := by
                simp [FloerBridge.reflIso, FloerEndMap.Tube.refl1]
              have h1 : (FloerBridge.reflIso false y) 1 = -(y 1) := by
                simp [FloerBridge.reflIso, FloerEndMap.Tube.refl1]
              simp [FloerCylinderMap.outward, h0, h1]
            have heq_B₁ : chartSobolevENorm B₁ k 2
                (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) =
                chartSobolevENorm B₁ k 2
                  (fun y => Φ ((FloerBridge.reflIso false y) 0, (u₁ τ).logAt false (A false) (FloerBridge.reflIso false y)) j -
                    Φ ((FloerBridge.reflIso false y) 0, (u₁ τ₀).logAt false (A false) (FloerBridge.reflIso false y)) j) := by
              exact chartSobolevENorm_congr_ae hae_B₁
            rw [heq_B₁]
            have hrefl := chartSobolevENorm_reflect_le hB₁_open (by rw [hB₁_pre]; exact hsob_B₀ j)
            rw [hB₁_pre] at hrefl
            have hj_lt : chartSobolevENorm B₀ k 2
                (fun y => Φ (y 0, (u₁ τ).logAt false (A false) y) j - Φ (y 0, (u₁ τ₀).logAt false (A false) y) j) <
                ENNReal.ofReal (α / Ck) :=
              lt_of_le_of_lt (Finset.single_le_sum
                (f := fun j' => chartSobolevENorm B₀ k 2
                  (fun y => Φ (y 0, (u₁ τ).logAt false (A false) y) j' - Φ (y 0, (u₁ τ₀).logAt false (A false) y) j'))
                (fun _ _ => zero_le _) (Finset.mem_univ j)) hlt_B₀
            have hcard_lt : ((chartMultiIndices k).card : ℝ≥0∞) < ENNReal.ofReal Ck := by
              rw [← ENNReal.ofReal_natCast]
              exact (ENNReal.ofReal_lt_ofReal_iff hCk_pos).2 (by dsimp [Ck]; linarith)
            calc chartSobolevENorm B₁ k 2 _
                ≤ ((chartMultiIndices k).card : ℝ≥0∞) * chartSobolevENorm B₀ k 2 _ := hrefl
              _ ≤ ((chartMultiIndices k).card : ℝ≥0∞) * ENNReal.ofReal (α / Ck) :=
                  mul_le_mul_left' hj_lt.le _
              _ < ENNReal.ofReal Ck * ENNReal.ofReal (α / Ck) :=
                  ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 (div_pos hα hCk_pos)).ne'
                    ENNReal.ofReal_ne_top |>.2 hcard_lt
              _ = ENNReal.ofReal α := by
                  rw [← ENNReal.ofReal_mul hCk_pos.le, mul_div_cancel₀ _ hCk_pos.ne']
      -- Extract finite cover `F` of `closure V`.
      choose B hBopen hyB hBcont using hloc_cont
      obtain ⟨F, hFcov⟩ := hVc.elim_finite_subcover (fun p : closure V => B p.1 p.2)
        (fun p => hBopen p.1 p.2)
        (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hyB y hy⟩)
      have hVcov : V ⊆ ⋃ p : F, B p.1.1 p.1.2 := fun y hy => by
        obtain ⟨p, hpF, hyp⟩ := Set.mem_iUnion₂.1 (hFcov (subset_closure hy))
        exact Set.mem_iUnion.2 ⟨⟨p, hpF⟩, hyp⟩
      set M_cov : ℝ := ((chartMultiIndices k).card : ℝ) * (F.card : ℝ) + 1
      have hM_cov_pos : 0 < M_cov := by dsimp [M_cov]; positivity
      have hη_each : ∀ p : F, ∃ η > 0, ∀ τ : unitInterval, dist τ τ₀ < η →
          ∀ j : Fin n, chartSobolevENorm (B p.1.1 p.1.2) k 2
            (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) <
            ENNReal.ofReal (ε' / M_cov) := fun p => hBcont p.1.1 p.1.2 (ε' / M_cov) (div_pos hε' hM_cov_pos)
      choose ηp hηp_pos hηp_good using hη_each
      -- Take `η = min η₀ (min_{p ∈ F} ηp p)`.
      have hη_all : ∃ η > 0, η ≤ η₀ ∧ ∀ p : F, η ≤ ηp p := by
        by_cases hFne : (Finset.univ : Finset (↥F)).Nonempty
        · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image (Finset.univ : Finset (↥F)) ηp hFne
          exact ⟨min η₀ (ηp p₀), lt_min hη₀ (hηp_pos p₀), min_le_left _ _,
            fun p => (min_le_right _ _).trans (hp₀ p (Finset.mem_univ p))⟩
        · exact ⟨η₀, hη₀, le_rfl, fun p => (hFne ⟨p, Finset.mem_univ p⟩).elim⟩
      obtain ⟨η, hη, hη_le0, hη_lep⟩ := hη_all
      refine ⟨η, hη, fun τ hτ => ?_⟩
      have hτ_dist : dist τ τ₀ < η := mem_ball.1 hτ
      have hpatch_τ : (u₁ τ).inPatch x V := hpatch_near τ (hτ_dist.trans_le hη_le0)
      refine ⟨hpatch_τ, fun j => ?_⟩
      have hsob_τ : IsChartSobolev V k 2 (fun y => (u₁ τ).coord x e' y j) :=
        hu₁_localW τ x V hV hVc hpatch_τ n e' j
      have hsob_τ₀ : IsChartSobolev V k 2 (fun y => (u₁ τ₀).coord x e' y j) :=
        hu₁_localW τ₀ x V hV hVc hpatch₀ n e' j
      have hsob_a : IsChartSobolev V k 2 (fun y => a.coord x e' y j) :=
        ha.1 x V hV hVc ha_patch n e' j
      have hsob_diff1 : IsChartSobolev V k 2
          (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) :=
        FloerLinearization.Continuity.Norms.TgtPatch.sob_sub hV hsob_τ hsob_τ₀
      have hsob_diff2 : IsChartSobolev V k 2
          (fun y => (u₁ τ₀).coord x e' y j - a.coord x e' y j) :=
        FloerLinearization.Continuity.Norms.TgtPatch.sob_sub hV hsob_τ₀ hsob_a
      have hdiff_small : chartSobolevENorm V k 2
          (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) ≤ ENNReal.ofReal ε' := by
        have hcov_le := enorm_le_sum_cover hV (fun p : F => hBopen p.1.1 p.1.2) hVcov hsob_diff1
        calc chartSobolevENorm V k 2 (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j)
            ≤ ((chartMultiIndices k).card : ℝ≥0∞) *
                ∑ p : F, chartSobolevENorm (B p.1.1 p.1.2) k 2
                  (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) := hcov_le
          _ ≤ ((chartMultiIndices k).card : ℝ≥0∞) *
                ∑ _p : F, ENNReal.ofReal (ε' / M_cov) :=
              mul_le_mul_left' (Finset.sum_le_sum fun p _ =>
                (hηp_good p τ (hτ_dist.trans_le (hη_lep p)) j).le) _
          _ = ((chartMultiIndices k).card : ℝ≥0∞) * ((F.card : ℝ≥0∞) * ENNReal.ofReal (ε' / M_cov)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = ENNReal.ofReal (((chartMultiIndices k).card : ℝ) * (F.card : ℝ)) *
                ENNReal.ofReal (ε' / M_cov) := by
              rw [← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal M_cov * ENNReal.ofReal (ε' / M_cov) :=
              mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by dsimp [M_cov]; linarith)) _
          _ = ENNReal.ofReal (M_cov * (ε' / M_cov)) := (ENNReal.ofReal_mul hM_cov_pos.le).symm
          _ = ENNReal.ofReal ε' := by rw [mul_div_cancel₀ _ hM_cov_pos.ne']
      have hsplit : (fun y => (u₁ τ).coord x e' y j - a.coord x e' y j) =
          fun y => ((u₁ τ₀).coord x e' y j - a.coord x e' y j) +
            ((u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) := by
        ext y; ring
      change chartSobolevENorm V k 2 (fun y => (u₁ τ).coord x e' y j - a.coord x e' y j) < ENNReal.ofReal ε
      rw [hsplit]
      calc chartSobolevENorm V k 2
            (fun y => ((u₁ τ₀).coord x e' y j - a.coord x e' y j) +
              ((u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j))
          ≤ chartSobolevENorm V k 2 (fun y => (u₁ τ₀).coord x e' y j - a.coord x e' y j) +
              chartSobolevENorm V k 2 (fun y => (u₁ τ).coord x e' y j - (u₁ τ₀).coord x e' y j) :=
            FloerLinearization.Continuity.Norms.TgtPatch.enorm_add hV hsob_diff2 hsob_diff1
        _ ≤ chartSobolevENorm V k 2 (fun y => (u₁ τ₀).coord x e' y j - a.coord x e' y j) +
              ENNReal.ofReal ε' := add_le_add_left hdiff_small _
        _ < ENNReal.ofReal ε := hmargin_lt j
  exact ⟨γ₁ 1, γ₁, L + 1, by linarith, hγ₁_cont, hγ₁_zero, rfl, rfl, hrel, hu₁_one_const⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
