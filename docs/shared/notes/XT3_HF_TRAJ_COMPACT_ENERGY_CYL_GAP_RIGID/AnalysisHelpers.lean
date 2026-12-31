import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid.RectangleStokes

/-!
# Pure real-analysis helpers for tubular rigidity

Contains the Tonelli, vanishing-slice, L²-to-L¹, unique-fixed-point compactness, and
positivity-of-integrals lemmas used by `Rigidity.lean`, kept separate from manifold imports
for fast typeclass synthesis.
-/

noncomputable section

open scoped Classical Topology ENNReal
open Set Filter MeasureTheory

set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid

/-- From `∫⁻ s : ℝ, ENNReal.ofReal (g s) < ⊤` with `0 ≤ g s`, extract sequences `a k ≤ -k` and
`b k ≥ k` along which `g → 0`. -/
theorem exists_vanishing_slices {g : ℝ → ℝ} (hnn : ∀ s, 0 ≤ g s)
    (hfin : (∫⁻ s : ℝ, ENNReal.ofReal (g s)) < ⊤) :
    ∃ a b : ℕ → ℝ,
      (∀ k : ℕ, a k ≤ -(k : ℝ)) ∧ (∀ k : ℕ, (k : ℝ) ≤ b k) ∧
      Tendsto (fun k => g (a k)) atTop (𝓝 0) ∧
      Tendsto (fun k => g (b k)) atTop (𝓝 0) := by
  have hex_pos : ∀ k : ℕ, ∃ s : ℝ, (k : ℝ) ≤ s ∧ g s < 1 / ((k : ℝ) + 1) := by
    intro k
    by_contra h
    push_neg at h
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hle : ∫⁻ _ in Ici (k : ℝ), ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal (g s) := by
      calc ∫⁻ _ in Ici (k : ℝ), ENNReal.ofReal (1 / ((k : ℝ) + 1))
          ≤ ∫⁻ s in Ici (k : ℝ), ENNReal.ofReal (g s) :=
            setLIntegral_mono' measurableSet_Ici fun s hs => ENNReal.ofReal_le_ofReal (h s hs)
        _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (g s) := setLIntegral_le_lintegral _ _
    rw [setLIntegral_const, Real.volume_Ici,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne'] at hle
    exact not_lt_of_ge hle hfin
  have hex_neg : ∀ k : ℕ, ∃ s : ℝ, s ≤ -(k : ℝ) ∧ g s < 1 / ((k : ℝ) + 1) := by
    intro k
    by_contra h
    push_neg at h
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hle : ∫⁻ _ in Iic (-(k : ℝ)), ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤
        ∫⁻ s : ℝ, ENNReal.ofReal (g s) := by
      calc ∫⁻ _ in Iic (-(k : ℝ)), ENNReal.ofReal (1 / ((k : ℝ) + 1))
          ≤ ∫⁻ s in Iic (-(k : ℝ)), ENNReal.ofReal (g s) :=
            setLIntegral_mono' measurableSet_Iic fun s hs => ENNReal.ofReal_le_ofReal (h s hs)
        _ ≤ ∫⁻ s : ℝ, ENNReal.ofReal (g s) := setLIntegral_le_lintegral _ _
    rw [setLIntegral_const, Real.volume_Iic,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hε).ne'] at hle
    exact not_lt_of_ge hle hfin
  choose a ha_le ha_lt using hex_neg
  choose b hb_ge hb_lt using hex_pos
  have h1over : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨a, b, ha_le, hb_ge, ?_, ?_⟩
  · exact squeeze_zero (fun k => hnn (a k)) (fun k => (ha_lt k).le) h1over
  · exact squeeze_zero (fun k => hnn (b k)) (fun k => (hb_lt k).le) h1over

/-- Tonelli swap on `Ico 0 (2π) ×ˢ univ`. -/
theorem lintegral_Ico_prod_univ_swap (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (Ico (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set ℝ))) :
    (∫⁻ s : ℝ, ∫⁻ t in Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (f (t, s))) =
    ∫⁻ q in Ico (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set ℝ), ENNReal.ofReal (f q) := by
  have hmeas_eq :
      ((volume : Measure ℝ).restrict (Ico (0 : ℝ) (2 * Real.pi))).prod (volume : Measure ℝ) =
      (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set ℝ)) := by
    calc ((volume : Measure ℝ).restrict (Ico (0 : ℝ) (2 * Real.pi))).prod (volume : Measure ℝ)
        = ((volume : Measure ℝ).restrict (Ico (0 : ℝ) (2 * Real.pi))).prod
            ((volume : Measure ℝ).restrict (univ : Set ℝ)) := by rw [Measure.restrict_univ]
      _ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Ico (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set ℝ)) :=
          Measure.prod_restrict _ _
      _ = (volume : Measure (ℝ × ℝ)).restrict (Ico (0 : ℝ) (2 * Real.pi) ×ˢ (univ : Set ℝ)) := by
          rw [Measure.volume_eq_prod]
  have hae : AEMeasurable (fun q : ℝ × ℝ => ENNReal.ofReal (f q))
      (((volume : Measure ℝ).restrict (Ico (0 : ℝ) (2 * Real.pi))).prod (volume : Measure ℝ)) := by
    rw [hmeas_eq]
    exact (ENNReal.continuous_ofReal.comp_continuousOn hf).aemeasurable
      (measurableSet_Ico.prod MeasurableSet.univ)
  rw [← hmeas_eq]
  exact (lintegral_prod_symm (fun q : ℝ × ℝ => ENNReal.ofReal (f q)) hae).symm

/-- Identification of the `Ico 0 a` lintegral with `ENNReal.ofReal` of the interval integral. -/
theorem lintegral_Ico_eq_ofReal_intervalIntegral {f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hc : ContinuousOn f (Icc 0 a)) (hnn : ∀ t ∈ Icc 0 a, 0 ≤ f t) :
    (∫⁻ t in Ico (0 : ℝ) a, ENNReal.ofReal (f t)) = ENNReal.ofReal (∫ t in (0 : ℝ)..a, f t) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hnn t (Ioc_subset_Icc_self ht)),
    intervalIntegral.integral_of_le ha]

theorem tendsto_const_mul_zero {f : ℕ → ℝ} (c : ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k => c * f k) atTop (𝓝 0) := by
  simpa using hf.const_mul c

theorem tendsto_add_zero {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun k => f k + g k) atTop (𝓝 0) := by
  simpa using hf.add hg

theorem tendsto_sub_zero {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun k => f k - g k) atTop (𝓝 0) := by
  simpa using hf.sub hg

theorem le_zero_of_tendsto_zero {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hle : ∀ᶠ k in atTop, c ≤ f k) : c ≤ 0 :=
  ge_of_tendsto hf hle

/-- If `∫_0^1 F(τ, k)^2 dτ → 0` for continuous nonnegative `F`, then `∫_0^1 F(τ, k) dτ → 0`. -/
theorem tendsto_L1_of_L2_zero {F : ℝ → ℕ → ℝ}
    (hcont : ∀ k, ContinuousOn (fun τ => F τ k) (Icc 0 1))
    (hnn : ∀ τ k, 0 ≤ F τ k)
    (hL2 : Tendsto (fun k => ∫ τ in (0 : ℝ)..1, (F τ k) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ τ in (0 : ℝ)..1, F τ k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hL2) (ε ^ 2 / 2) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have hgk : (∫ τ in (0 : ℝ)..1, (F τ k) ^ 2) < ε ^ 2 / 2 := by
    have h := hN k hk
    have hnn2 : 0 ≤ ∫ τ in (0 : ℝ)..1, (F τ k) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun τ _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn2] at h
    exact h
  have hint1 : IntervalIntegrable (fun τ => F τ k) volume 0 1 :=
    (hcont k).intervalIntegrable_of_Icc zero_le_one
  have hint_sq : IntervalIntegrable (fun τ => (F τ k) ^ 2 / (2 * ε)) volume 0 1 :=
    (((hcont k).pow 2).div_const (2 * ε)).intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun τ => ε / 2 + (F τ k) ^ 2 / (2 * ε)) volume 0 1 :=
    intervalIntegrable_const.add hint_sq
  have hnn1 : 0 ≤ ∫ τ in (0 : ℝ)..1, F τ k :=
    intervalIntegral.integral_nonneg zero_le_one fun τ _ => hnn τ k
  have hle : (∫ τ in (0 : ℝ)..1, F τ k) ≤ ∫ τ in (0 : ℝ)..1, (ε / 2 + (F τ k) ^ 2 / (2 * ε)) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun τ _ => ?_
    have hsq : 0 ≤ (F τ k - ε) ^ 2 := sq_nonneg _
    have h1 : 2 * ε * F τ k ≤ ε ^ 2 + (F τ k) ^ 2 := by nlinarith
    have h2 := div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * ε by positivity)
    have hne : ε ≠ 0 := hε.ne'
    have hL : 2 * ε * F τ k / (2 * ε) = F τ k := by field_simp
    have hR : (ε ^ 2 + (F τ k) ^ 2) / (2 * ε) = ε / 2 + (F τ k) ^ 2 / (2 * ε) := by
      field_simp; ring
    linarith
  have heval : (∫ τ in (0 : ℝ)..1, (ε / 2 + (F τ k) ^ 2 / (2 * ε))) =
      ε / 2 + (∫ τ in (0 : ℝ)..1, (F τ k) ^ 2) / (2 * ε) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const hint_sq,
      intervalIntegral.integral_const, intervalIntegral.integral_div]
    simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn1]
  have hdiv : (∫ τ in (0 : ℝ)..1, (F τ k) ^ 2) / (2 * ε) < ε / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- A continuous nonnegative function on `[a, b]` (`a < b`) with zero integral vanishes everywhere
on `[a, b]`. -/
theorem eq_zero_of_intervalIntegral_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hnn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hzero : (∫ x in a..b, f x) = 0) {x0 : ℝ} (hx0 : x0 ∈ Icc a b) : f x0 = 0 := by
  by_contra hne
  have hpos : 0 < f x0 := lt_of_le_of_ne (hnn x0 hx0) (Ne.symm hne)
  have hpos_int : 0 < ∫ x in a..b, f x :=
    intervalIntegral.integral_pos hab hc (fun x hx => hnn x (Ioc_subset_Icc_self hx)) ⟨x0, hx0, hpos⟩
  linarith

/-- If a continuous nonnegative function `D2 : ℝ × ℝ → ℝ` on `[0, 1] × ℝ` satisfies
`∫_x^y ∫_0^1 D2(τ, s) dτ ds = Act y - Act x` with `Act(a k) → 0` (`a k ≤ -k`) and
`Act(b k) → 0` (`b k ≥ k`), then `D2(τ, s) = 0` everywhere on `[0, 1] × ℝ`. -/
theorem eq_zero_of_rectangle_action_vanishing {D2 : ℝ × ℝ → ℝ} {Act : ℝ → ℝ}
    {a b : ℕ → ℝ}
    (hD2_cont : ContinuousOn D2 (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hD2_nn : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, 0 ≤ D2 (τ, s))
    (ha_le : ∀ k : ℕ, a k ≤ -(k : ℝ)) (hb_ge : ∀ k : ℕ, (k : ℝ) ≤ b k)
    (hAct_a : Tendsto (fun k => Act (a k)) atTop (𝓝 0))
    (hAct_b : Tendsto (fun k => Act (b k)) atTop (𝓝 0))
    (hstokes : ∀ x y : ℝ, x ≤ y → (∫ s in x..y, ∫ τ in (0 : ℝ)..1, D2 (τ, s)) = Act y - Act x) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, D2 (τ, s) = 0 := by
  intro τ0 hτ0 s0
  let A0 : ℝ := s0 - 1
  let B0 : ℝ := s0 + 1
  have hAB : A0 ≤ B0 := by dsimp [A0, B0]; linarith
  have hslice_nn : ∀ s : ℝ, 0 ≤ ∫ τ in (0 : ℝ)..1, D2 (τ, s) :=
    fun s => intervalIntegral.integral_nonneg zero_le_one fun τ hτ => hD2_nn τ hτ s
  have hslice_cont : Continuous (fun s : ℝ => ∫ τ in (0 : ℝ)..1, D2 (τ, s)) := by
    rw [continuous_iff_continuousAt]
    intro s
    have hrect : ContinuousOn (fun p : ℝ × ℝ => D2 (p.2, p.1))
        (Icc (s - 1) (s + 1) ×ˢ Icc 0 1) :=
      hD2_cont.comp (continuousOn_snd.prod continuousOn_fst) fun p hp => ⟨hp.2, mem_univ p.1⟩
    exact (continuousOn_intervalIntegral_of_continuousOn zero_le_one hrect).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have hI_zero : (∫ s in A0..B0, ∫ τ in (0 : ℝ)..1, D2 (τ, s)) = 0 := by
    have hI_nn : 0 ≤ ∫ s in A0..B0, ∫ τ in (0 : ℝ)..1, D2 (τ, s) :=
      intervalIntegral.integral_nonneg hAB fun s _ => hslice_nn s
    have hI_le : ∀ᶠ k in atTop,
        (∫ s in A0..B0, ∫ τ in (0 : ℝ)..1, D2 (τ, s)) ≤ Act (b k) - Act (a k) := by
      obtain ⟨K0, hK0⟩ := exists_nat_ge (max (-A0) B0)
      filter_upwards [eventually_ge_atTop K0] with k hk
      have haA : a k ≤ A0 := by
        have h1 : (K0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2 : -A0 ≤ (K0 : ℝ) := le_trans (le_max_left _ _) hK0
        linarith [ha_le k]
      have hBb : B0 ≤ b k := by
        have h1 : (K0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2 : B0 ≤ (K0 : ℝ) := le_trans (le_max_right _ _) hK0
        linarith [hb_ge k]
      have hab_k : a k ≤ b k := haA.trans (hAB.trans hBb)
      have hmono : (∫ s in A0..B0, ∫ τ in (0 : ℝ)..1, D2 (τ, s)) ≤
          ∫ s in (a k)..(b k), ∫ τ in (0 : ℝ)..1, D2 (τ, s) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hslice_cont.intervalIntegrable (μ := volume) (a k) A0)
          (hslice_cont.intervalIntegrable (μ := volume) A0 B0)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hslice_cont.intervalIntegrable (μ := volume) (a k) B0)
          (hslice_cont.intervalIntegrable (μ := volume) B0 (b k))
        have hnn1 : 0 ≤ ∫ s in (a k)..A0, ∫ τ in (0 : ℝ)..1, D2 (τ, s) :=
          intervalIntegral.integral_nonneg haA fun s _ => hslice_nn s
        have hnn2 : 0 ≤ ∫ s in B0..(b k), ∫ τ in (0 : ℝ)..1, D2 (τ, s) :=
          intervalIntegral.integral_nonneg hBb fun s _ => hslice_nn s
        linarith
      rwa [hstokes (a k) (b k) hab_k] at hmono
    exact le_antisymm (le_zero_of_tendsto_zero (tendsto_sub_zero hAct_b hAct_a) hI_le) hI_nn
  have hslice_s0 : (∫ τ in (0 : ℝ)..1, D2 (τ, s0)) = 0 :=
    eq_zero_of_intervalIntegral_eq_zero (by dsimp [A0, B0]; linarith) hslice_cont.continuousOn
      (fun s _ => hslice_nn s) hI_zero ⟨by dsimp [A0]; linarith, by dsimp [B0]; linarith⟩
  have hτ_cont : ContinuousOn (fun τ => D2 (τ, s0)) (Icc 0 1) :=
    hD2_cont.comp (continuousOn_id.prod continuousOn_const) fun τ hτ => ⟨hτ, mem_univ s0⟩
  exact eq_zero_of_intervalIntegral_eq_zero zero_lt_one hτ_cont
    (fun τ hτ => hD2_nn τ hτ s0) hslice_s0 hτ0

/-- If `y_k ∈ Metric.closedBall y0 r1` and `‖Ψ (y_k) - y_k‖ → 0`, where `y0` is the unique fixed
point of continuous `Ψ` on `Metric.closedBall y0 r1`, then `y_k → y0`. -/
theorem tendsto_unique_fixed_of_disp_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {y0 : E} {r1 : ℝ} {Ψ : E → E}
    (hΨ_cont : ContinuousOn Ψ (Metric.closedBall y0 r1))
    (hΨ_unique : ∀ y ∈ Metric.closedBall y0 r1, Ψ y = y → y = y0)
    {seq : ℕ → E} (hseq_mem : ∀ k, seq k ∈ Metric.closedBall y0 r1)
    (hdisp : Tendsto (fun k => ‖Ψ (seq k) - seq k‖) atTop (𝓝 0)) :
    Tendsto seq atTop (𝓝 y0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : Set E := Metric.closedBall y0 r1 ∩ (Metric.ball y0 ε)ᶜ
  by_cases hK : K.Nonempty
  · have hK_compact : IsCompact K :=
      (isCompact_closedBall y0 r1).inter_right Metric.isOpen_ball.isClosed_compl
    have hcont : ContinuousOn (fun y => ‖Ψ y - y‖) K :=
      ((hΨ_cont.mono inter_subset_left).sub continuousOn_id).norm
    obtain ⟨y_min, hy_min, hmin⟩ := hK_compact.exists_isMinOn hK hcont
    have hδ : 0 < ‖Ψ y_min - y_min‖ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      have hfix : Ψ y_min = y_min := sub_eq_zero.mp h0
      have hy0 : y_min = y0 := hΨ_unique y_min hy_min.1 hfix
      exact hy_min.2 (by rw [hy0]; exact Metric.mem_ball_self hε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdisp) (‖Ψ y_min - y_min‖) hδ
    refine ⟨N, fun k hk => ?_⟩
    have hlt : ‖Ψ (seq k) - seq k‖ < ‖Ψ y_min - y_min‖ := by
      have h := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
      exact h
    by_contra hnot
    have hmemK : seq k ∈ K := ⟨hseq_mem k, by rwa [mem_compl_iff, Metric.mem_ball]⟩
    exact not_le_of_gt hlt (hmin hmemK)
  · refine ⟨0, fun k _ => ?_⟩
    by_contra hnot
    exact hK ⟨seq k, hseq_mem k, by rwa [mem_compl_iff, Metric.mem_ball]⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyCylGapRigid
end
