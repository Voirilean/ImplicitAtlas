import ImplicitAtlas.Impl.Full.DM.RiemannDipole.Planar
import ImplicitAtlas.Impl.Full.DM.RiemannWeyl.Basic

/-!
# Interior regularity for a weakly convergent sequence on a disc

If the gradients and the normalised values of smooth functions converge in `L²` and the limit is
weakly harmonic, the values converge to the real part of a holomorphic function on a smaller disc.
-/

open scoped Topology ContDiff InnerProductSpace
open MeasureTheory Metric Set Filter

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.RiemannDipole

theorem conj_mul_eq_inner (a b : ℂ) :
    starRingEnd ℂ a * b = (⟪a, b⟫_ℝ : ℂ) + Complex.I * (⟪a, -Complex.I * b⟫_ℝ : ℂ) := by
  rw [inner_eq, inner_eq]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem integrableOn_ball_of_continuousOn {g : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (h : ContinuousOn g (closedBall c r)) : IntegrableOn g (ball c r) :=
  (h.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem planar_regularity {c : ℂ} {δ : ℝ} (hδ : 0 < δ) {U : Set ℂ} (hU : IsOpen U)
    (hsub : closedBall c (2*δ) ⊆ U) (w : ℕ → ℂ → ℝ) (b : ℕ → ℝ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U)
    (hg : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ z in ball c (2*δ), ‖grad (w m) z - grad (w n) z‖ ^ 2 < ε)
    (hb : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ z in ball c (2*δ), ((w m z - b m) - (w n z - b n)) ^ 2 < ε)
    (heq : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball c (2*δ) →
      Tendsto (fun n => ∫ z in ball c (2*δ), ⟪grad (w n) z, grad φ z⟫_ℝ) atTop (𝓝 0)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball c (3*δ/2)) ∧
      Tendsto (fun n => ∫ z in ball c δ, (w n z - b n - (F z).re) ^ 2) atTop (𝓝 0) := by
  set μ : Measure ℂ := volume.restrict (ball c (2*δ)) with hμ
  have μfin : IsFiniteMeasure μ :=
    ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have gc : ∀ n, ContinuousOn (grad (w n)) (closedBall c (2*δ)) :=
    fun n => (continuousOn_grad hU (hw n)).mono hsub
  have mem : ∀ (k : ℂ → ℂ), ContinuousOn k (closedBall c (2*δ)) → Memℒp k 2 μ := by
    intro k hk
    obtain ⟨M, hM⟩ := (isCompact_closedBall c (2*δ)).exists_bound_of_continuousOn hk
    refine Memℒp.of_bound
      ((hk.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) M ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hM z (ball_subset_closedBall hz)
  let P : ℕ → Lp ℂ 2 μ := fun n => (mem _ (gc n)).toLp _
  have sqP : ∀ f : Lp ℂ 2 μ, ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂μ := by
    intro f
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun z => real_inner_self_eq_norm_sq _)
  have diffP : ∀ m n, ‖P m - P n‖ ^ 2 =
      ∫ z in ball c (2*δ), ‖grad (w m) z - grad (w n) z‖ ^ 2 := by
    intro m n
    rw [sqP]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (P m) (P n), (mem _ (gc m)).coeFn_toLp,
      (mem _ (gc n)).coeFn_toLp] with z h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have cau : CauchySeq P := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hg (ε^2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h := hN m hm n hn
    rw [← diffP] at h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨g, hgl⟩ := cauchySeq_tendsto_of_complete cau
  have pair : ∀ (k : ℂ → ℂ), Continuous k →
      Tendsto (fun n => ∫ z, ⟪grad (w n) z, k z⟫_ℝ ∂μ) atTop (𝓝 (∫ z, ⟪g z, k z⟫_ℝ ∂μ)) := by
    intro k hk
    have hK := mem k hk.continuousOn
    have t : Tendsto (fun n => ⟪P n, hK.toLp k⟫_ℝ) atTop (𝓝 ⟪g, hK.toLp k⟫_ℝ) :=
      hgl.inner tendsto_const_nhds
    have e : ∀ (f : Lp ℂ 2 μ) (f' : ℂ → ℂ), (f : ℂ → ℂ) =ᵐ[μ] f' →
        ⟪f, hK.toLp k⟫_ℝ = ∫ z, ⟪f' z, k z⟫_ℝ ∂μ := by
      intro f f' h
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [h, hK.coeFn_toLp] with z h1 h2
      rw [h1, h2]
    rw [e g g (EventuallyEq.refl _ _)] at t
    exact t.congr fun n => e _ _ (mem _ (gc n)).coeFn_toLp
  have gz : ∀ ψ : ℂ → ℝ, tsupport ψ ⊆ ball c (2*δ) → ∀ z ∉ ball c (2*δ), grad ψ z = 0 :=
    fun ψ hs z hz => grad_zero_of_eventually
      (not_mem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h))
  have gcont : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → Continuous (grad ψ) := fun ψ hψ =>
    continuous_iff_continuousOn_univ.2 (continuousOn_grad isOpen_univ hψ.contDiffOn)
  have i1 : ∀ k : ℂ → ℂ, Continuous k → Integrable (fun z => ⟪g z, k z⟫_ℝ) μ := by
    intro k hk
    have hK := mem k hk.continuousOn
    refine (L2.integrable_inner (𝕜 := ℝ) g (hK.toLp k)).congr ?_
    filter_upwards [hK.coeFn_toLp] with z h
    rw [h]
  have key : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball c (2*δ) →
      ∫ z, starRingEnd ℂ (g z) * grad ψ z ∂μ = 0 := by
    intro ψ hψ hc hs
    have kc := gcont ψ hψ
    have r1 : ∫ z, ⟪g z, grad ψ z⟫_ℝ ∂μ = 0 :=
      tendsto_nhds_unique (pair _ kc) (heq ψ hψ hc hs)
    have r2 : ∫ z, ⟪g z, -Complex.I * grad ψ z⟫_ℝ ∂μ = 0 := by
      refine tendsto_nhds_unique (pair _ (continuous_const.mul kc)) ?_
      refine (tendsto_const_nhds (x := (0:ℝ))).congr fun n => ?_
      have h := integral_inner_grad_rot hU (hw n) hψ hc
        (hs.trans (ball_subset_closedBall.trans hsub))
      symm
      rw [hμ, setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [gz ψ hs z hz, mul_zero, inner_zero_right]), h]
    simp_rw [conj_mul_eq_inner]
    have a1 : Integrable (fun z => (⟪g z, grad ψ z⟫_ℝ : ℂ)) μ := (i1 _ kc).ofReal
    have a2 : Integrable (fun z => Complex.I * (⟪g z, -Complex.I * grad ψ z⟫_ℝ : ℂ)) μ :=
      (i1 _ (continuous_const.mul kc)).ofReal.const_mul _
    rw [integral_add a1 a2, integral_mul_left, integral_complex_ofReal, integral_complex_ofReal, r1, r2]
    simp
  set g' : ℂ → ℂ := fun z => starRingEnd ℂ (g z) with hg'
  have gint : Integrable g μ := (Lp.memℒp g).integrable one_le_two
  have g'int : Integrable g' μ := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp gint
  have loc : LocallyIntegrableOn g' (ball c (2*δ)) := IntegrableOn.locallyIntegrableOn g'int
  obtain ⟨G, hG, hae⟩ := RiemannWeyl.weylHolomorphic (ball c (2*δ)) isOpen_ball g' loc (by
    intro φ hφ hc hs
    set φ1 : ℂ → ℝ := fun z => (φ z).re with hφ1
    set φ2 : ℂ → ℝ := fun z => (φ z).im with hφ2
    have s1 : ContDiff ℝ ∞ φ1 := Complex.reCLM.contDiff.comp hφ
    have s2 : ContDiff ℝ ∞ φ2 := Complex.imCLM.contDiff.comp hφ
    have c1 : HasCompactSupport φ1 := hc.comp_left (g := Complex.re) Complex.zero_re
    have c2 : HasCompactSupport φ2 := hc.comp_left (g := Complex.im) Complex.zero_im
    have t1 : tsupport φ1 ⊆ ball c (2*δ) :=
      (closure_mono (Function.support_comp_subset Complex.zero_re φ)).trans hs
    have t2 : tsupport φ2 ⊆ ball c (2*δ) :=
      (closure_mono (Function.support_comp_subset Complex.zero_im φ)).trans hs
    have d1 : ∀ z v, fderiv ℝ φ1 z v = (fderiv ℝ φ z v).re := fun z v => by
      have h := Complex.reCLM.hasFDerivAt.comp z
        ((hφ.differentiable (by exact_mod_cast le_top)) z).hasFDerivAt
      rw [show φ1 = Complex.reCLM ∘ φ from rfl, h.fderiv]
      rfl
    have d2 : ∀ z v, fderiv ℝ φ2 z v = (fderiv ℝ φ z v).im := fun z v => by
      have h := Complex.imCLM.hasFDerivAt.comp z
        ((hφ.differentiable (by exact_mod_cast le_top)) z).hasFDerivAt
      rw [show φ2 = Complex.imCLM ∘ φ from rfl, h.fderiv]
      rfl
    have split : ∀ z, g' z * (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I) =
        g' z * grad φ1 z + Complex.I * (g' z * grad φ2 z) := by
      intro z
      have e : fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I =
          grad φ1 z + Complex.I * grad φ2 z := by
        unfold grad
        rw [d1, d1, d2, d2]
        conv_lhs => rw [← Complex.re_add_im (fderiv ℝ φ z 1),
          ← Complex.re_add_im (fderiv ℝ φ z Complex.I)]
        ring
      rw [e]
      ring
    have zero : ∀ z ∉ ball c (2*δ),
        g' z * (fderiv ℝ φ z 1 + Complex.I * fderiv ℝ φ z Complex.I) = 0 := by
      intro z hz
      have h0 : φ =ᶠ[𝓝 z] 0 := not_mem_tsupport_iff_eventuallyEq.1 fun h => hz (hs h)
      rw [h0.fderiv_eq]
      simp [Pi.zero_def]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero zero, ← hμ]
    have j : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        Integrable (fun z => g' z * grad ψ z) μ := by
      intro ψ hψ hcψ
      have kc := gcont ψ hψ
      have hcg : HasCompactSupport (grad ψ) := by
        refine HasCompactSupport.intro hcψ.isCompact fun z hz => ?_
        exact grad_zero_of_eventually (not_mem_tsupport_iff_eventuallyEq.1 hz)
      obtain ⟨C, hC⟩ := hcg.exists_bound_of_continuous kc
      exact (g'int.bdd_mul kc.aestronglyMeasurable ⟨C, hC⟩).congr
        (Eventually.of_forall fun z => mul_comm _ _)
    have a2 : Integrable (fun z => Complex.I * (g' z * grad φ2 z)) μ := (j φ2 s2 c2).const_mul _
    simp_rw [split]
    rw [integral_add (j φ1 s1 c1) a2, integral_mul_left, key φ1 s1 c1 t1, key φ2 s2 c2 t2,
      mul_zero, add_zero])
  obtain ⟨F0, hF0⟩ := exists_primitive_ball (a := c) (r := 3*δ/2) (R := 2*δ) (G := G)
    (by linarith) hG
  have F0d : DifferentiableOn ℂ F0 (ball c (3*δ/2)) := fun z hz =>
    (hF0 z hz).differentiableAt.differentiableWithinAt
  set q : ℕ → ℂ → ℝ := fun n z => w n z - (F0 z).re with hq
  set V : Set ℂ := U ∩ ball c (3*δ/2) with hV
  have Vo : IsOpen V := hU.inter isOpen_ball
  have s32 : closedBall c δ ⊆ ball c (3*δ/2) := closedBall_subset_ball (by linarith)
  have s2δ : closedBall c δ ⊆ closedBall c (2*δ) := closedBall_subset_closedBall (by linarith)
  have sb : ball c δ ⊆ ball c (2*δ) := ball_subset_ball (by linarith)
  have sV : closedBall c δ ⊆ V := fun z hz => ⟨hsub (s2δ hz), s32 hz⟩
  have reF : ContDiffOn ℝ ∞ (fun z => (F0 z).re) (ball c (3*δ/2)) :=
    contDiffOn_re_holomorphic isOpen_ball F0d
  have qs : ∀ n, ContDiffOn ℝ ∞ (q n) V := fun n =>
    ((hw n).mono inter_subset_left).sub (reF.mono inter_subset_right)
  have qd : ∀ n, ∀ z ∈ closedBall c δ, DifferentiableAt ℝ (q n) z := fun n z hz =>
    differentiableAt_of_smooth Vo (qs n) (sV hz)
  have qg : ∀ n, ContinuousOn (grad (q n)) (closedBall c δ) := fun n =>
    (continuousOn_grad Vo (qs n)).mono sV
  set ν : Measure ℂ := volume.restrict (ball c δ) with hν
  set κ : ℕ → ℝ := fun n => ⨍ z in ball c δ, q n z with hκ
  set e : ℕ → ℂ → ℝ := fun n z => q n z - κ n with he
  have gradq : ∀ n, ∀ᵐ z ∂ν, grad (q n) z = grad (w n) z - g z := by
    intro n
    have h1 : ∀ᵐ z ∂ν, g' z = G z := ae_restrict_of_ae_restrict_of_subset sb hae
    filter_upwards [h1, ae_restrict_mem measurableSet_ball] with z hz hmem
    have hzc : z ∈ closedBall c δ := ball_subset_closedBall hmem
    have dw : DifferentiableAt ℝ (w n) z := differentiableAt_of_smooth hU (hw n) (sV hzc).1
    have dr : DifferentiableAt ℝ (fun z => (F0 z).re) z :=
      differentiableAt_of_smooth isOpen_ball reF (s32 hzc)
    rw [hq]
    rw [grad_sub dw dr, grad_re_holomorphic (hF0 z (s32 hzc)), ← hz, hg']
    simp
  have bound : ∀ n, ∫ z, (e n z) ^ 2 ∂ν ≤ 8 * δ ^ 2 * ‖P n - g‖ ^ 2 := by
    intro n
    refine (poincare_disc hδ (qd n) (qg n)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hmem := Lp.memℒp (P n - g)
    have i2 : Integrable (fun z => ‖(P n - g : Lp ℂ 2 μ) z‖ ^ 2) μ := hmem.norm.integrable_sq
    have ae2 : ∀ᵐ z ∂μ, (P n - g : Lp ℂ 2 μ) z = grad (w n) z - g z := by
      filter_upwards [Lp.coeFn_sub (P n) g, (mem _ (gc n)).coeFn_toLp] with z h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [sqP]
    have e1 : ∫ z in ball c δ, ‖grad (q n) z‖ ^ 2 =
        ∫ z, ‖(P n - g : Lp ℂ 2 μ) z‖ ^ 2 ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [gradq n, ae_restrict_of_ae_restrict_of_subset sb ae2] with z h1 h2
      rw [h1, h2]
    rw [e1]
    exact setIntegral_mono_set i2 (Eventually.of_forall fun z => sq_nonneg _)
      sb.eventuallyLE
  have e0 : Tendsto (fun n => ∫ z, (e n z) ^ 2 ∂ν) atTop (𝓝 0) := by
    have t : Tendsto (fun n => 8 * δ ^ 2 * ‖P n - g‖ ^ 2) atTop (𝓝 0) := by
      have := ((tendsto_iff_norm_sub_tendsto_zero.1 hgl).pow 2).const_mul (8 * δ ^ 2)
      simpa using this
    exact squeeze_zero (fun n => integral_nonneg fun z => sq_nonneg _) bound t
  have νfin : IsFiniteMeasure ν :=
    ⟨by rw [hν, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set vol : ℝ := (volume (ball c δ)).toReal with hvol
  have volpos : 0 < vol :=
    ENNReal.toReal_pos (measure_ball_pos volume c hδ).ne' measure_ball_lt_top.ne
  have constint : ∀ k : ℝ, ∫ _ : ℂ, k ∂ν = vol * k := fun k => by
    rw [integral_const, smul_eq_mul, hν, Measure.restrict_apply_univ]
  have econt : ∀ n, ContinuousOn (e n) (closedBall c δ) := fun n =>
    ((qs n).continuousOn.mono sV).sub continuousOn_const
  have wcont : ∀ n, ContinuousOn (w n) (closedBall c (2*δ)) := fun n =>
    (hw n).continuousOn.mono hsub
  set l : ℕ → ℝ := fun n => κ n - b n with hl
  have lbound : ∀ m n, vol * (l m - l n) ^ 2 ≤
      2 * (∫ z in ball c (2*δ), ((w m z - b m) - (w n z - b n)) ^ 2) +
        4 * (∫ z, (e m z) ^ 2 ∂ν) + 4 * (∫ z, (e n z) ^ 2 ∂ν) := by
    intro m n
    have d2 : ContinuousOn (fun z => ((w m z - b m) - (w n z - b n)) ^ 2) (closedBall c (2*δ)) :=
      (((wcont m).sub continuousOn_const).sub ((wcont n).sub continuousOn_const)).pow 2
    have j1 : Integrable (fun z => ((w m z - b m) - (w n z - b n)) ^ 2) ν :=
      integrableOn_ball_of_continuousOn (d2.mono s2δ)
    have j2 : Integrable (fun z => (e m z) ^ 2) ν :=
      integrableOn_ball_of_continuousOn ((econt m).pow 2)
    have j3 : Integrable (fun z => (e n z) ^ 2) ν :=
      integrableOn_ball_of_continuousOn ((econt n).pow 2)
    have a1 : Integrable (fun z => 2 * ((w m z - b m) - (w n z - b n)) ^ 2) ν := j1.const_mul _
    have a2 : Integrable (fun z => 4 * (e m z) ^ 2) ν := j2.const_mul _
    have a3 : Integrable (fun z => 4 * (e n z) ^ 2) ν := j3.const_mul _
    have a12 : Integrable (fun z => 2 * ((w m z - b m) - (w n z - b n)) ^ 2 + 4 * (e m z) ^ 2) ν :=
      a1.add a2
    have h : ∫ _ : ℂ, (l m - l n) ^ 2 ∂ν ≤
        ∫ z, (2 * ((w m z - b m) - (w n z - b n)) ^ 2 + 4 * (e m z) ^ 2 + 4 * (e n z) ^ 2) ∂ν := by
      refine integral_mono (integrable_const _) (a12.add a3) fun z => ?_
      have id : l m - l n = ((w m z - b m) - (w n z - b n)) - (e m z - e n z) := by
        simp only [hl, he, hq]; ring
      rw [id]
      nlinarith [sq_nonneg ((w m z - b m) - (w n z - b n) + (e m z - e n z)),
        sq_nonneg (e m z + e n z)]
    rw [constint, integral_add a12 a3, integral_add a1 a2, integral_mul_left, integral_mul_left,
      integral_mul_left] at h
    refine h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) le_rfl) le_rfl)
    exact setIntegral_mono_set (integrableOn_ball_of_continuousOn d2)
      (Eventually.of_forall fun z => sq_nonneg _) sb.eventuallyLE
  have lcau : CauchySeq l := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have η : 0 < ε ^ 2 * vol / 16 := by positivity
    obtain ⟨N1, h1⟩ := hb _ η
    obtain ⟨N2, h2⟩ := eventually_atTop.1 (e0.eventually_lt_const η)
    refine ⟨max N1 N2, fun m hm n hn => ?_⟩
    have A := h1 m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have B := h2 m (le_of_max_le_right hm)
    have C := h2 n (le_of_max_le_right hn)
    have D := lbound m n
    have pos : 0 < ε ^ 2 * vol := by positivity
    have : vol * (l m - l n) ^ 2 < vol * ε ^ 2 := by nlinarith
    have : (l m - l n) ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left this volpos.le
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq this hε.le
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete lcau
  refine ⟨fun z => F0 z + L, F0d.add_const _, ?_⟩
  have fin : ∀ n, ∫ z, (w n z - b n - (F0 z + L).re) ^ 2 ∂ν ≤
      2 * (∫ z, (e n z) ^ 2 ∂ν) + 2 * vol * (l n - L) ^ 2 := by
    intro n
    have j3 : Integrable (fun z => (e n z) ^ 2) ν :=
      integrableOn_ball_of_continuousOn ((econt n).pow 2)
    have a3 : Integrable (fun z => 2 * (e n z) ^ 2) ν := j3.const_mul _
    have id : ∀ z, w n z - b n - (F0 z + L).re = e n z + (l n - L) := fun z => by
      simp only [hl, he, hq, Complex.add_re, Complex.ofReal_re]; ring
    have j4 : Integrable (fun z => (e n z + (l n - L)) ^ 2) ν :=
      integrableOn_ball_of_continuousOn (((econt n).add continuousOn_const).pow 2)
    simp_rw [id]
    have h : ∫ z, (e n z + (l n - L)) ^ 2 ∂ν ≤
        ∫ z, (2 * (e n z) ^ 2 + 2 * (l n - L) ^ 2) ∂ν := by
      refine integral_mono j4 (a3.add (integrable_const _)) fun z => ?_
      nlinarith [sq_nonneg (e n z - (l n - L))]
    rw [integral_add a3 (integrable_const _), integral_mul_left, constint] at h
    exact h.trans (le_of_eq (by ring))
  refine squeeze_zero (fun n => integral_nonneg fun z => sq_nonneg _) fin ?_
  have t := (e0.const_mul 2).add (((hL.sub_const L).pow 2).const_mul (2 * vol))
  simpa using t

end ImplicitAtlas.Full.DM.Impl.RiemannDipole
end
