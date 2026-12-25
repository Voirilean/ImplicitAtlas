import Mathlib

/-!
# Elementary estimates for univalent functions

A uniform bound for normalised injective holomorphic functions on a disc, obtained from a
Bloch-type covering estimate for `log g` and Gronwall's inequality along a circle.
-/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core

/-- A primitive on a disc. -/
theorem exists_primitive_disc {u : ℂ → ℂ} {c : ℂ} {s : ℝ} (hu : DifferentiableOn ℂ u (ball c s)) :
    ∃ L : ℂ → ℂ, ∀ w ∈ ball c s, HasDerivAt L (u w) w := by
  have hu' : DifferentiableOn ℂ (deriv u) (ball c s) :=
    (hu.analyticOnNhd isOpen_ball).deriv.differentiableOn
  refine ⟨fun w => ∫ t in (0:ℝ)..1, (w - c) * u (c + (t:ℂ) * (w - c)), fun w₁ hw₁ => ?_⟩
  rw [mem_ball_iff_norm] at hw₁
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between hw₁
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ1.le
  have hK : closedBall c ρ ⊆ ball c s := closedBall_subset_ball hρ2
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall c ρ).exists_bound_of_continuousOn
    (hu.continuousOn.mono hK)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall c ρ).exists_bound_of_continuousOn
    (hu'.continuousOn.mono hK)
  have hpt : ∀ x : ℂ, ‖x - c‖ ≤ ρ → ∀ t ∈ Icc (0:ℝ) 1, c + (t:ℂ) * (x - c) ∈ closedBall c ρ := by
    intro x hx t ht
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx
  have hcont : ∀ (v : ℂ → ℂ), DifferentiableOn ℂ v (ball c s) → ∀ x : ℂ, ‖x - c‖ ≤ ρ →
      ContinuousOn (fun t : ℝ => v (c + (t:ℂ) * (x - c))) (Icc 0 1) := by
    intro v hv x hx
    exact hv.continuousOn.comp (by fun_prop) fun t ht => hK (hpt x hx t ht)
  have hIoc : Ι (0:ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  have hsub : Ι (0:ℝ) 1 ⊆ Icc 0 1 := hIoc ▸ Ioc_subset_Icc_self
  set F' : ℂ → ℝ → ℂ := fun x t =>
    u (c + (t:ℂ) * (x - c)) + (x - c) * (deriv u (c + (t:ℂ) * (x - c)) * (t:ℂ)) with hF'
  have hxρ : ∀ x ∈ ball w₁ (ρ - ‖w₁ - c‖), ‖x - c‖ ≤ ρ := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := norm_sub_le_norm_sub_add_norm_sub x w₁ c
    linarith
  have hw₁ρ : ‖w₁ - c‖ ≤ ρ := hρ1.le
  have hF'c : ∀ x : ℂ, ‖x - c‖ ≤ ρ → ContinuousOn (F' x) (Icc 0 1) := by
    intro x hx
    exact (hcont u hu x hx).add (continuousOn_const.mul
      ((hcont (deriv u) hu' x hx).mul Complex.continuous_ofReal.continuousOn))
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := 1)
    (F := fun x t => (x - c) * u (c + (t:ℂ) * (x - c))) (F' := F') (x₀ := w₁)
    (bound := fun _ => M₀ + ρ * M₁) (ε := ρ - ‖w₁ - c‖) (sub_pos.2 hρ1) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · have hint : ∫ t in (0:ℝ)..1, F' w₁ t = u w₁ := by
      have hder : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt
          (fun t : ℝ => (t:ℂ) * u (c + (t:ℂ) * (w₁ - c))) (F' w₁ t) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have h1 : HasDerivAt (fun z : ℂ => c + z * (w₁ - c)) (w₁ - c) (t:ℂ) := by
          simpa using ((hasDerivAt_id (t:ℂ)).mul_const (w₁ - c)).const_add c
        have h2 : HasDerivAt u (deriv u (c + (t:ℂ) * (w₁ - c))) (c + (t:ℂ) * (w₁ - c)) :=
          (hu.differentiableAt (isOpen_ball.mem_nhds (hK (hpt w₁ hw₁ρ t ht)))).hasDerivAt
        have h3 := ((hasDerivAt_id (t:ℂ)).mul (h2.comp (t:ℂ) h1)).comp_ofReal
        refine h3.congr_deriv ?_
        simp only [hF', id_eq, Function.comp_apply]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
      · simp
      · exact (hF'c w₁ hw₁ρ).intervalIntegrable_of_Icc zero_le_one
    rwa [hint] at hd
  · filter_upwards [ball_mem_nhds w₁ (sub_pos.2 hρ1)] with x hx
    exact ((continuousOn_const.mul (hcont u hu x (hxρ x hx))).mono hsub).aestronglyMeasurable
      measurableSet_uIoc
  · exact (continuousOn_const.mul (hcont u hu w₁ hw₁ρ)).intervalIntegrable_of_Icc zero_le_one
  · exact ((hF'c w₁ hw₁ρ).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun t ht x hx => ?_
    have hm := hpt x (hxρ x hx) t (hsub ht)
    refine (norm_add_le _ _).trans (add_le_add (hM₀ _ hm) ?_)
    have ht1 : ‖(t:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hsub ht).1]
      exact (hsub ht).2
    rw [norm_mul, norm_mul]
    refine mul_le_mul (hxρ x hx) ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hρ0
    calc ‖deriv u (c + (t:ℂ) * (x - c))‖ * ‖(t:ℂ)‖ ≤ M₁ * 1 :=
          mul_le_mul (hM₁ _ hm) ht1 (norm_nonneg _) ((norm_nonneg _).trans (hM₁ _ hm))
      _ = M₁ := mul_one _
  · refine Eventually.of_forall fun t ht x hx => ?_
    have hm := hpt x (hxρ x hx) t (hsub ht)
    have h1 : HasDerivAt (fun y : ℂ => c + (t:ℂ) * (y - c)) (t:ℂ) x := by
      simpa using (((hasDerivAt_id x).sub_const c).const_mul (t:ℂ)).const_add c
    have h2 : HasDerivAt u (deriv u (c + (t:ℂ) * (x - c))) (c + (t:ℂ) * (x - c)) :=
      (hu.differentiableAt (isOpen_ball.mem_nhds (hK hm))).hasDerivAt
    have h3 := ((hasDerivAt_id x).sub_const c).mul (h2.comp x h1)
    refine h3.congr_deriv ?_
    simp only [hF', id_eq, Function.comp_apply, one_mul]

/-- Bloch–Landau covering estimate. -/
theorem covering_disc {L u : ℂ → ℂ} {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hL : ∀ w ∈ ball z s, HasDerivAt L (u w) w) (hu : DifferentiableOn ℂ u (ball z s))
    (h0 : u z ≠ 0) : ∃ w₀, ball (L w₀) (s * ‖u z‖ / 128) ⊆ L '' ball z s := by
  set r := s / 2 with hr
  have hr0 : 0 < r := half_pos hs
  have hsub : closedBall z r ⊆ ball z s := closedBall_subset_ball (by rw [hr]; linarith)
  obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z, mem_closedBall_self hr0.le⟩ (f := fun w => (r - ‖w - z‖) * ‖u w‖)
    ((continuousOn_const.sub (by fun_prop)).mul (hu.continuousOn.mono hsub).norm)
  have hz0 : r * ‖u z‖ ≤ (r - ‖w₀ - z‖) * ‖u w₀‖ := by
    have := hmax (mem_closedBall_self hr0.le)
    simpa using this
  have hpos : 0 < (r - ‖w₀ - z‖) * ‖u w₀‖ :=
    lt_of_lt_of_le (mul_pos hr0 (norm_pos_iff.2 h0)) hz0
  rw [mem_closedBall_iff_norm] at hw₀
  have hA : 0 < ‖u w₀‖ :=
    (norm_nonneg _).lt_of_ne fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl _ hpos
  have hd : 0 < r - ‖w₀ - z‖ := pos_of_mul_pos_left hpos hA.le
  set A := ‖u w₀‖ with hAd
  set t := (r - ‖w₀ - z‖) / 2 with ht
  have ht0 : 0 < t := half_pos hd
  have htsub : ∀ w ∈ closedBall w₀ t, w ∈ closedBall z r ∧ ‖u w‖ ≤ 2 * A := by
    intro w hw
    rw [mem_closedBall_iff_norm] at hw
    have h1 := norm_sub_le_norm_sub_add_norm_sub w w₀ z
    have h2 : ‖w - z‖ ≤ r := by rw [ht] at hw; linarith
    have h3 : w ∈ closedBall z r := mem_closedBall_iff_norm.2 h2
    refine ⟨h3, ?_⟩
    have h4 : (r - ‖w - z‖) * ‖u w‖ ≤ (r - ‖w₀ - z‖) * A := hmax h3
    have h5 : t ≤ r - ‖w - z‖ := by linarith
    have h6 : t * ‖u w‖ ≤ t * (2 * A) := by
      refine (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans (h4.trans (le_of_eq ?_))
      rw [ht]; ring
    exact le_of_mul_le_mul_left h6 ht0
  have hballs : ball w₀ t ⊆ ball z s := fun w hw => hsub (htsub w (ball_subset_closedBall hw)).1
  have hschwarz : ∀ w ∈ ball w₀ t, ‖u w - u w₀‖ ≤ 4 * A / t * ‖w - w₀‖ := by
    intro w hw
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := u) (c := w₀) (R₁ := t)
      (R₂ := 4 * A) (z := w) (hu.mono hballs) (fun v hv => by
        rw [mem_ball_iff_norm]
        have h1 := (htsub v (ball_subset_closedBall hv)).2
        have h2 := norm_sub_le (u v) (u w₀)
        rw [← hAd] at h2
        linarith) hw
    rwa [dist_eq_norm, dist_eq_norm] at h
  set ρ := t / 8 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρt : closedBall w₀ ρ ⊆ ball w₀ t := closedBall_subset_ball (by rw [hρ]; linarith)
  have hρs : closedBall w₀ ρ ⊆ ball z s := hρt.trans hballs
  have hder : ∀ w ∈ closedBall w₀ ρ, HasDerivWithinAt (fun v => L v - u w₀ * v) (u w - u w₀)
      (closedBall w₀ ρ) w := by
    intro w hw
    refine ((hL w (hρs hw)).sub ?_).hasDerivWithinAt
    simpa using (hasDerivAt_id w).const_mul (u w₀)
  have hbound : ∀ w ∈ closedBall w₀ ρ, ‖u w - u w₀‖ ≤ A / 2 := by
    intro w hw
    refine (hschwarz w (hρt hw)).trans ?_
    have h1 : ‖w - w₀‖ ≤ ρ := mem_closedBall_iff_norm.1 hw
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [hρ]; field_simp; ring
  have hsphere : ∀ w ∈ sphere w₀ ρ, A * ρ / 2 ≤ ‖L w - L w₀‖ := by
    intro w hw
    have hwc : w ∈ closedBall w₀ ρ := sphere_subset_closedBall hw
    have h1 := (convex_closedBall w₀ ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
      (mem_closedBall_self hρ0.le) hwc
    rw [mem_sphere_iff_norm] at hw
    have h2 : L w - u w₀ * w - (L w₀ - u w₀ * w₀) = (L w - L w₀) - u w₀ * (w - w₀) := by ring
    rw [h2, hw] at h1
    have h3 := norm_sub_norm_le (u w₀ * (w - w₀)) (L w - L w₀)
    rw [norm_mul, hw, ← hAd, norm_sub_rev (u w₀ * (w - w₀))] at h3
    linarith
  have hcl : DiffContOnCl ℂ L (ball w₀ ρ) := by
    refine DifferentiableOn.diffContOnCl fun w hw => ?_
    rw [closure_ball w₀ hρ0.ne'] at hw
    exact (hL w (hρs hw)).differentiableAt.differentiableWithinAt
  have hne : ∃ᶠ w in 𝓝 w₀, L w ≠ L w₀ := by
    have h1 := (hL w₀ (hρs (mem_closedBall_self hρ0.le))).eventually_ne
      (norm_pos_iff.1 hA)
    exact (h1.frequently).filter_mono nhdsWithin_le_nhds
  have himg := hcl.ball_subset_image_closedBall hρ0 hsphere hne
  refine ⟨w₀, (ball_subset_ball ?_).trans (himg.trans (image_subset _ hρs))⟩
  have h1 : s * ‖u z‖ / 4 ≤ t * A := by
    have h2 : r * ‖u z‖ ≤ 2 * (t * A) := by
      refine hz0.trans (le_of_eq ?_)
      rw [ht]; ring
    rw [hr] at h2
    linarith
  have h3 : A * ρ / 2 / 2 = t * A / 32 := by rw [hρ]; ring
  rw [h3]
  linarith

/-- The logarithmic derivative of a univalent function omitting zero. -/
theorem norm_logDeriv_le {g : ℂ → ℂ} {z : ℂ} {s : ℝ} (hs : 0 < s)
    (hg : DifferentiableOn ℂ g (ball z s)) (hinj : InjOn g (ball z s))
    (h0 : ∀ w ∈ ball z s, g w ≠ 0) : ‖deriv g z‖ ≤ 128 * Real.pi / s * ‖g z‖ := by
  have hzm : z ∈ ball z s := mem_ball_self hs
  set u : ℂ → ℂ := fun w => deriv g w / g w with hud
  have hu : DifferentiableOn ℂ u (ball z s) := (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn.div hg h0
  have hle : ‖u z‖ ≤ 128 * Real.pi / s := by
    by_contra hcon
    push_neg at hcon
    have huz : u z ≠ 0 :=
      norm_pos_iff.1 (lt_of_le_of_lt (by positivity) hcon)
    obtain ⟨L, hL⟩ := exists_primitive_disc hu
    obtain ⟨w₀, hw₀⟩ := covering_disc hs hL hu huz
    have hR : Real.pi < s * ‖u z‖ / 128 := by
      rw [div_lt_iff₀ hs] at hcon
      linarith
    have hmem : ∀ v : ℂ, ‖v‖ = Real.pi → L w₀ + v ∈ L '' ball z s := by
      intro v hv
      refine hw₀ (mem_ball_iff_norm.2 ?_)
      rwa [add_sub_cancel_left, hv]
    have hI : ‖(Real.pi : ℂ) * Complex.I‖ = Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    obtain ⟨a, ha, hLa⟩ := hmem _ hI
    obtain ⟨b, hb, hLb⟩ := hmem _ (by rw [norm_neg, hI])
    set φ : ℂ → ℂ := fun w => g w * Complex.exp (-L w) with hφ
    have hφd : ∀ w ∈ ball z s, HasDerivAt φ 0 w := by
      intro w hw
      have h1 := (hg.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have h2 := h1.mul ((hL w hw).neg.cexp)
      refine h2.congr_deriv ?_
      have h3 : deriv g w = u w * g w := (div_mul_cancel₀ _ (h0 w hw)).symm
      rw [h3]
      ring
    have hconst : ∀ w ∈ ball z s, φ w = φ z := by
      intro w hw
      have h1 := (convex_ball z s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := fun _ => (0:ℂ)) (C := 0)
        (fun v hv => (hφd v hv).hasDerivWithinAt) (fun _ _ => by simp) hzm hw
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
      exact h1
    have hg' : ∀ w ∈ ball z s, g w = φ z * Complex.exp (L w) := by
      intro w hw
      rw [← hconst w hw, hφ]
      dsimp only
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hab : a = b := by
      refine hinj ha hb ?_
      rw [hg' a ha, hg' b hb, hLa, hLb, Complex.exp_add, Complex.exp_add, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg_one]
    rw [hab, hLb] at hLa
    have h1 := add_left_cancel hLa
    rw [neg_eq_iff_add_eq_zero, ← two_mul] at h1
    exact (mul_ne_zero two_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
      Complex.I_ne_zero)) h1
  have h := mul_le_mul_of_nonneg_right hle (norm_nonneg (g z))
  rwa [← norm_mul, hud, div_mul_cancel₀ _ (h0 z hzm)] at h

/-- Uniform bound for normalised univalent functions. -/
theorem normalised_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
    InjOn f (ball 0 1) → f 0 = 0 → deriv f 0 = 1 → ∀ w ∈ closedBall (0:ℂ) (1/2), ‖f w‖ ≤ C := by
  refine ⟨Real.exp (256 * Real.pi * (2 * Real.pi)), (Real.exp_pos _).le,
    fun f hf hinj h0 h1 w hw => ?_⟩
  have h01 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hsub : closedBall (0:ℂ) (1/2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  set h : ℂ → ℂ := dslope f 0 with hh
  have hhd : DifferentiableOn ℂ h (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h01)).2 hf
  have hfh : ∀ v, f v = v * h v := by
    intro v
    have := sub_smul_dslope f 0 v
    rw [sub_zero, smul_eq_mul, h0, sub_zero] at this
    exact this.symm
  have hf0 : ∀ v ∈ ball (0:ℂ) 1, v ≠ 0 → f v ≠ 0 := by
    intro v hv hv0 e
    exact hv0 (hinj hv h01 (e.trans h0.symm))
  have hhne : ∀ v ∈ ball (0:ℂ) 1, h v ≠ 0 := by
    intro v hv e
    by_cases hv0 : v = 0
    · rw [hv0, hh, dslope_same, h1] at e
      exact one_ne_zero e
    · exact hf0 v hv hv0 (by rw [hfh, e, mul_zero])
  have hfr : frontier (ball (0:ℂ) (1/2)) = sphere 0 (1/2) := frontier_ball _ (by norm_num)
  have hcl : closure (ball (0:ℂ) (1/2)) = closedBall 0 (1/2) := closure_ball _ (by norm_num)
  have hmin : ∃ v ∈ sphere (0:ℂ) (1/2), ‖h v‖ ≤ 1 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨v₀, hv₀, hmax⟩ := (isCompact_sphere (0:ℂ) (1/2)).exists_isMaxOn
      (NormedSpace.sphere_nonempty.2 (by norm_num)) (f := fun v => ‖(h v)⁻¹‖)
      ((hhd.continuousOn.mono (sphere_subset_closedBall.trans hsub)).inv₀
        (fun v hv => hhne v (hsub (sphere_subset_closedBall hv)))).norm
    have hM : ‖(h v₀)⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ (hcon v₀ hv₀)
    have hd : DiffContOnCl ℂ (fun v => (h v)⁻¹) (ball (0:ℂ) (1/2)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [hcl]
      exact (hhd.mono hsub).inv fun v hv => hhne v (hsub hv)
    have := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
      (C := ‖(h v₀)⁻¹‖) (fun v hv => hmax (hfr ▸ hv))
      (show (0:ℂ) ∈ closure (ball (0:ℂ) (1/2)) from subset_closure (mem_ball_self (by norm_num)))
    rw [show (h 0)⁻¹ = 1 by rw [hh, dslope_same, h1, inv_one], norm_one] at this
    linarith
  obtain ⟨v₂, hv₂, hv₂1⟩ := hmin
  rw [mem_sphere_zero_iff_norm] at hv₂
  have hv₂0 : v₂ ≠ 0 := by
    rw [← norm_pos_iff, hv₂]; norm_num
  have hcirc : ∀ v ∈ sphere (0:ℂ) (1/2), ‖f v‖ ≤ Real.exp (256 * Real.pi * (2 * Real.pi)) := by
    intro v hv
    rw [mem_sphere_zero_iff_norm] at hv
    set γ : ℝ → ℂ := fun θ => v₂ * Complex.exp (θ * Complex.I) with hγ
    have hγn : ∀ θ, ‖γ θ‖ = 1/2 := by
      intro θ
      rw [hγ]
      dsimp only
      rw [norm_mul, Complex.norm_eq_abs (Complex.exp _), Complex.abs_exp_ofReal_mul_I, mul_one, hv₂]
    have hγm : ∀ θ, γ θ ∈ ball (0:ℂ) 1 := fun θ => by
      rw [mem_ball_zero_iff, hγn]; norm_num
    have hγd : ∀ θ, HasDerivAt γ (γ θ * Complex.I) θ := by
      intro θ
      have h2 : HasDerivAt (fun z : ℂ => v₂ * Complex.exp (z * Complex.I))
          (v₂ * (Complex.exp (θ * Complex.I) * Complex.I)) (θ:ℂ) := by
        simpa using (((hasDerivAt_id (θ:ℂ)).mul_const Complex.I).cexp).const_mul v₂
      rw [hγ]
      dsimp only
      rw [mul_assoc]
      exact h2.comp_ofReal
    have hFd : ∀ θ, HasDerivAt (fun t => f (γ t)) (deriv f (γ θ) * (γ θ * Complex.I)) θ := by
      intro θ
      have h2 := (hf.differentiableAt (isOpen_ball.mem_nhds (hγm θ))).hasDerivAt
      exact h2.comp θ (hγd θ)
    have hest : ∀ θ, ‖deriv f (γ θ) * (γ θ * Complex.I)‖ ≤ 256 * Real.pi * ‖f (γ θ)‖ + 0 := by
      intro θ
      have hb : ball (γ θ) (1/4) ⊆ ball (0:ℂ) 1 := by
        intro y hy
        rw [mem_ball_iff_norm] at hy
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' y (γ θ)
        rw [hγn] at this
        linarith
      have h2 := norm_logDeriv_le (g := f) (z := γ θ) (s := 1/4) (by norm_num) (hf.mono hb)
        (hinj.mono hb) (fun y hy => hf0 y (hb hy) (by
          rintro rfl
          rw [mem_ball_iff_norm, zero_sub, norm_neg, hγn] at hy
          norm_num at hy))
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, hγn, add_zero]
      have h3 : 128 * Real.pi / (1/4) * ‖f (γ θ)‖ = 2 * (256 * Real.pi * ‖f (γ θ)‖) := by ring
      rw [h3] at h2
      linarith
    have hv1 : ‖v / v₂‖ = 1 := by
      rw [norm_div, hv, hv₂]; norm_num
    obtain ⟨θ, hθ, hθv⟩ : ∃ θ ∈ Icc (0:ℝ) (2 * Real.pi), γ θ = v := by
      have h2 : Complex.exp ((v / v₂).arg * Complex.I) = v / v₂ := by
        have := Complex.abs_mul_exp_arg_mul_I (v / v₂)
        rwa [← Complex.norm_eq_abs, hv1, Complex.ofReal_one, one_mul] at this
      have h3 : γ (v / v₂).arg = v := by
        rw [hγ]
        dsimp only
        rw [h2, mul_div_cancel₀ _ hv₂0]
      have h4 := Complex.neg_pi_lt_arg (v / v₂)
      have h5 := Complex.arg_le_pi (v / v₂)
      have hπ := Real.pi_pos
      by_cases ha : 0 ≤ (v / v₂).arg
      · exact ⟨_, ⟨ha, by linarith⟩, h3⟩
      · refine ⟨(v / v₂).arg + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
        have h6 : γ ((v / v₂).arg + 2 * Real.pi) = γ (v / v₂).arg := by
          simp only [hγ, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
        rw [h6, h3]
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => f (γ t))
      (f' := fun t => deriv f (γ t) * (γ t * Complex.I)) (δ := 1) (K := 256 * Real.pi) (ε := 0)
      (a := 0) (b := 2 * Real.pi)
      (fun t _ => (hFd t).continuousAt.continuousWithinAt)
      (fun t _ => (hFd t).hasDerivWithinAt)
      (by
        have h2 : γ 0 = v₂ := by simp [hγ]
        show ‖f (γ 0)‖ ≤ 1
        rw [h2, hfh, norm_mul, hv₂]
        linarith)
      (fun t _ => hest t) θ hθ
    dsimp only at hg
    rw [hθv, gronwallBound_ε0, one_mul, sub_zero] at hg
    refine hg.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hθ.2 (by positivity)))
  have hd : DiffContOnCl ℂ f (ball (0:ℂ) (1/2)) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [hcl]
    exact hf.mono hsub
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
    (fun v hv => hcirc v (hfr ▸ hv)) (hcl ▸ hw)

/-- An injective holomorphic function has nowhere vanishing derivative. -/
theorem deriv_ne_zero_of_injOn {g : ℂ → ℂ} {U : Set ℂ} {c : ℂ} (hU : IsOpen U) (hc : c ∈ U)
    (hg : DifferentiableOn ℂ g U) (hinj : InjOn g U) : deriv g c ≠ 0 := by
  intro hd
  have hga : AnalyticAt ℂ g c := hg.analyticAt (hU.mem_nhds hc)
  have hG : AnalyticAt ℂ (fun z => g z - g c) c := hga.sub analyticAt_const
  have hne : ¬ ∀ᶠ z in 𝓝 c, g z - g c = 0 := by
    intro h
    have h1 : ∀ᶠ z in 𝓝[≠] c, z ∈ U ∧ g z = g c :=
      ((Filter.Eventually.and (hU.mem_nhds hc) h).filter_mono nhdsWithin_le_nhds).mono
        fun z hz => ⟨hz.1, sub_eq_zero.1 hz.2⟩
    obtain ⟨z, ⟨hzU, hz⟩, hzc⟩ := (h1.and self_mem_nhdsWithin).exists
    exact hzc (hinj hzU hc hz)
  obtain ⟨n, h, hh, hhc, heq⟩ := (hG.exists_eventuallyEq_pow_smul_nonzero_iff).2 hne
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := heq.self_of_nhds
    simp only [sub_self, pow_zero, one_smul] at this
    exact hhc this.symm
  have hn1 : n ≠ 1 := by
    rintro rfl
    have h1 : HasDerivAt (fun z => (z - c) ^ 1 • h z) (h c) c := by
      have := ((hasDerivAt_id c).sub_const c).mul hh.differentiableAt.hasDerivAt
      simpa [pow_one, smul_eq_mul] using this
    have h2 : HasDerivAt (fun z => g z - g c) (h c) c := h1.congr_of_eventuallyEq heq
    have h3 : HasDerivAt (fun z => g z - g c) 0 c := by
      have := hga.differentiableAt.hasDerivAt.sub_const (g c)
      rwa [hd] at this
    exact hhc (h2.unique h3)
  have hn : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn0
  obtain ⟨d, hdn⟩ := IsAlgClosed.exists_pow_nat_eq (h c) (Nat.pos_of_ne_zero hn0)
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hdn
    exact hhc hdn.symm
  set R : ℂ → ℂ := fun z => d * Complex.exp (Complex.log (h z / h c) / n) with hR
  have hRa : AnalyticAt ℂ R c := by
    refine analyticAt_const.mul (AnalyticAt.cexp ((AnalyticAt.clog (hh.div analyticAt_const hhc)
      ?_).div analyticAt_const hn))
    simp [div_self hhc]
  have hRc : R c = d := by
    simp [hR, div_self hhc]
  set φ : ℂ → ℂ := fun z => (z - c) * R z with hφ
  have hφa : AnalyticAt ℂ φ c := (analyticAt_id.sub analyticAt_const).mul hRa
  have hφd : HasStrictDerivAt φ d c := by
    have h1 : HasDerivAt φ d c := by
      have := ((hasDerivAt_id c).sub_const c).mul hRa.differentiableAt.hasDerivAt
      simpa [hRc] using this
    exact (hφa.contDiffAt (n := 1)).hasStrictDerivAt' h1 le_rfl
  have hpow : ∀ᶠ z in 𝓝 c, φ z ^ n = g z - g c := by
    have h1 : ∀ᶠ z in 𝓝 c, h z / h c ≠ 0 :=
      (hh.continuousAt.div continuousAt_const hhc).eventually_ne (by simp [div_self hhc])
    filter_upwards [heq, h1] with z hz hz1
    rw [hz, smul_eq_mul, hφ]
    dsimp only
    rw [mul_pow, hR]
    dsimp only
    rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hn, Complex.exp_log hz1, hdn,
      mul_div_cancel₀ _ hhc]
  set V := {z | z ∈ U ∧ φ z ^ n = g z - g c} with hV
  have hVn : V ∈ 𝓝 c := Filter.Eventually.and (hU.mem_nhds hc) hpow
  have himg : φ '' V ∈ 𝓝 (0:ℂ) := by
    have h1 : φ c = 0 := by simp [hφ]
    rw [← h1, ← hφd.map_nhds_eq hd0]
    exact image_mem_map hVn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hζ
  have hprim := Complex.isPrimitiveRoot_exp n hn0
  have hζ1 : ζ ≠ 1 := hprim.ne_one (by omega)
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  have hζnorm : ‖ζ‖ = 1 := by
    have h1 : (2 * Real.pi * Complex.I / n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hζ, h1, Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]
  have hhalf : ‖((ε/2 : ℝ) : ℂ)‖ = ε/2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨a, ha, hφa'⟩ := hball (show ((ε/2 : ℝ) : ℂ) ∈ ball (0:ℂ) ε by
    rw [mem_ball_zero_iff, hhalf]; linarith)
  obtain ⟨b, hb, hφb⟩ := hball (show ζ * ((ε/2 : ℝ) : ℂ) ∈ ball (0:ℂ) ε by
    rw [mem_ball_zero_iff, norm_mul, hζnorm, one_mul, hhalf]; linarith)
  have hab : a = b := by
    refine hinj ha.1 hb.1 (sub_left_inj.1 (show g a - g c = g b - g c from ?_))
    rw [← ha.2, ← hb.2, hφa', hφb, mul_pow, hζn, one_mul]
  rw [hab, hφb] at hφa'
  exact hζ1 (mul_left_eq_self₀.1 hφa' |>.resolve_right
    (Complex.ofReal_ne_zero.2 (by positivity)))

/-- Distortion bound for univalent functions on a disc. -/
theorem univalent_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : ℂ → ℂ) (c : ℂ) (s : ℝ), 0 < s →
    DifferentiableOn ℂ g (ball c s) → InjOn g (ball c s) →
    ∀ w ∈ closedBall c (s/2), ‖g w - g c‖ ≤ C * s * ‖deriv g c‖ := by
  obtain ⟨C, hC, h⟩ := normalised_bound
  refine ⟨C, hC, fun g c s hs hg hinj w hw => ?_⟩
  have hd : deriv g c ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball (mem_ball_self hs) hg hinj
  have hsc : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hD : (s:ℂ) * deriv g c ≠ 0 := mul_ne_zero hsc hd
  have hm : ∀ ζ ∈ ball (0:ℂ) 1, c + (s:ℂ) * ζ ∈ ball c s := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    exact mul_lt_of_lt_one_right hs hζ
  set f : ℂ → ℂ := fun ζ => (g (c + (s:ℂ) * ζ) - g c) / ((s:ℂ) * deriv g c) with hf
  have hfd : DifferentiableOn ℂ f (ball 0 1) := by
    refine ((hg.comp ?_ hm).sub_const _).div_const _
    exact ((differentiableOn_const _).add (differentiableOn_id.const_mul _))
  have hfi : InjOn f (ball 0 1) := by
    intro x hx y hy e
    have h1 := (div_left_inj' hD).1 e
    have h2 := hinj (hm x hx) (hm y hy) (sub_left_inj.1 h1)
    exact mul_left_cancel₀ hsc (add_left_cancel h2)
  have hf0 : f 0 = 0 := by simp [hf]
  have hf1 : deriv f 0 = 1 := by
    have h1 : HasDerivAt (fun ζ : ℂ => c + (s:ℂ) * ζ) (s:ℂ) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul (s:ℂ)).const_add c
    have h2 : HasDerivAt g (deriv g c) (c + (s:ℂ) * 0) := by
      rw [mul_zero, add_zero]
      exact (hg.differentiableAt (ball_mem_nhds c hs)).hasDerivAt
    have h3 := ((h2.comp 0 h1).sub_const (g c)).div_const ((s:ℂ) * deriv g c)
    have h4 : HasDerivAt f (deriv g c * s / ((s:ℂ) * deriv g c)) 0 := h3
    rw [h4.deriv, mul_comm (deriv g c), div_self hD]
  set ζ : ℂ := (w - c) / s with hζ
  have hζm : ζ ∈ closedBall (0:ℂ) (1/2) := by
    rw [mem_closedBall_iff_norm] at hw
    rw [mem_closedBall_zero_iff, hζ, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le,
      div_le_iff₀ hs]
    linarith
  have h1 := h f hfd hfi hf0 hf1 ζ hζm
  have h2 : c + (s:ℂ) * ζ = w := by
    rw [hζ, mul_div_cancel₀ _ hsc, add_sub_cancel]
  rw [hf] at h1
  dsimp only at h1
  rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hD)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core
