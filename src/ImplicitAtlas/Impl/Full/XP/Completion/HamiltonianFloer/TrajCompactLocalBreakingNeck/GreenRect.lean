import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms

/-!
# Rectangle Green's formula and Fubini swap helper

Isolated from manifold/Floer imports so Mathlib's `ℝ` topology/measure instances
synthesize without heartbeat overhead.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Topology ContDiff
open Set Filter MeasureTheory intervalIntegral

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.GreenRect

/-- Finite-dimensional real normed spaces are proper (isolated from heavy manifold imports). -/
theorem properSpace_of_fd (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ProperSpace E :=
  FiniteDimensional.proper ℝ E

/-- Fubini swap for a continuous function on a rectangle `[s₁, s₂] × [t₁, t₂]`. -/
theorem intervalIntegral_swap_of_continuousOn {P : ℝ × ℝ → ℝ}
    {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    (hP_cont : ContinuousOn P (Icc s₁ s₂ ×ˢ Icc t₁ t₂)) :
    (∫ s in s₁..s₂, ∫ t in t₁..t₂, P (s, t)) =
    ∫ t in t₁..t₂, ∫ s in s₁..s₂, P (s, t) := by
  have hP_int : IntegrableOn P (Ioc s₁ s₂ ×ˢ Ioc t₁ t₂) volume :=
    (hP_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le ht]
  have hP_prod : Integrable P
      ((volume.restrict (Ioc s₁ s₂)).prod (volume.restrict (Ioc t₁ t₂))) := by
    have h : Integrable P ((volume.prod volume).restrict (Ioc s₁ s₂ ×ˢ Ioc t₁ t₂)) := hP_int
    rwa [← Measure.prod_restrict] at h
  exact MeasureTheory.integral_integral_swap hP_prod

/-- Green's formula on a rectangle `[s₁, s₂] × [t₁, t₂]` for a `C¹` 1-form `a` and `C²` map `F`. -/
theorem green_rect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} (hW : IsOpen W)
    {a : E → E →L[ℝ] ℝ} (ha : ∀ x ∈ W, ContDiffAt ℝ 1 a x)
    {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    {F : ℝ × ℝ → E}
    (hF_mem : ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc t₁ t₂, F (s, t) ∈ W)
    (hF_sm : ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc t₁ t₂, ContDiffAt ℝ 2 F (s, t)) :
    (∫ s in s₁..s₂, ∫ t in t₁..t₂,
      (fderiv ℝ a (F (s, t)) (deriv (fun s' => F (s', t)) s) (deriv (fun t' => F (s, t')) t) -
       fderiv ℝ a (F (s, t)) (deriv (fun t' => F (s, t')) t) (deriv (fun s' => F (s', t)) s))) =
    ((∫ t in t₁..t₂, a (F (s₂, t)) (deriv (fun t' => F (s₂, t')) t)) -
     (∫ t in t₁..t₂, a (F (s₁, t)) (deriv (fun t' => F (s₁, t')) t))) -
    ((∫ s in s₁..s₂, a (F (s, t₂)) (deriv (fun s' => F (s', t₂)) s)) -
     (∫ s in s₁..s₂, a (F (s, t₁)) (deriv (fun s' => F (s', t₁)) s))) := by
  let R : Set (ℝ × ℝ) := Icc s₁ s₂ ×ˢ Icc t₁ t₂
  let Ds : ℝ × ℝ → E := fun p => fderiv ℝ F p (1, 0)
  let Dt : ℝ × ℝ → E := fun p => fderiv ℝ F p (0, 1)
  have hDs_eq : ∀ p ∈ R, deriv (fun s' => F (s', p.2)) p.1 = Ds p := by
    intro ⟨s, t⟩ ⟨hs', ht'⟩
    have hF_d : DifferentiableAt ℝ F (s, t) := (hF_sm s hs' t ht').differentiableAt (by norm_num)
    have hι : HasDerivAt (fun s' : ℝ => (s', t)) (1, 0) s :=
      (hasDerivAt_id s).prod (hasDerivAt_const s t)
    exact (hF_d.hasFDerivAt.comp_hasDerivAt s hι).deriv
  have hDt_eq : ∀ p ∈ R, deriv (fun t' => F (p.1, t')) p.2 = Dt p := by
    intro ⟨s, t⟩ ⟨hs', ht'⟩
    have hF_d : DifferentiableAt ℝ F (s, t) := (hF_sm s hs' t ht').differentiableAt (by norm_num)
    have hι : HasDerivAt (fun t' : ℝ => (s, t')) (0, 1) t :=
      (hasDerivAt_const t s).prod (hasDerivAt_id t)
    exact (hF_d.hasFDerivAt.comp_hasDerivAt t hι).deriv
  let D2 : ℝ × ℝ → E := fun p => fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1)
  have hsymm : ∀ p ∈ R, fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) = D2 p := by
    intro ⟨s, t⟩ ⟨hs', ht'⟩
    exact ((hF_sm s hs' t ht').isSymmSndFDerivAt (by norm_num) (0, 1) (1, 0))
  let P : ℝ × ℝ → ℝ := fun p =>
    fderiv ℝ a (F p) (Ds p) (Dt p) + a (F p) (D2 p)
  let Q : ℝ × ℝ → ℝ := fun p =>
    fderiv ℝ a (F p) (Dt p) (Ds p) + a (F p) (D2 p)
  have hP_deriv : ∀ t ∈ Icc t₁ t₂, ∀ s ∈ Icc s₁ s₂,
      HasDerivAt (fun s' => a (F (s', t)) (Dt (s', t))) (P (s, t)) s := by
    intro t ht' s hs'
    have hF2 : ContDiffAt ℝ 2 F (s, t) := hF_sm s hs' t ht'
    have hF_d : DifferentiableAt ℝ F (s, t) := hF2.differentiableAt (by norm_num)
    have ha_d : DifferentiableAt ℝ a (F (s, t)) := (ha _ (hF_mem s hs' t ht')).differentiableAt le_rfl
    have hι : HasDerivAt (fun s' : ℝ => (s', t)) (1, 0) s :=
      (hasDerivAt_id s).prod (hasDerivAt_const s t)
    have h1 : HasDerivAt (fun s' => F (s', t)) (Ds (s, t)) s :=
      hF_d.hasFDerivAt.comp_hasDerivAt s hι
    have h2 : HasDerivAt (fun s' => a (F (s', t))) (fderiv ℝ a (F (s, t)) (Ds (s, t))) s :=
      ha_d.hasFDerivAt.comp_hasDerivAt s h1
    have hdf_d : DifferentiableAt ℝ (fderiv ℝ F) (s, t) :=
      (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    have h3 : HasDerivAt (fun s' => fderiv ℝ F (s', t)) (fderiv ℝ (fderiv ℝ F) (s, t) (1, 0)) s :=
      hdf_d.hasFDerivAt.comp_hasDerivAt s hι
    have h4 : HasDerivAt (fun s' => Dt (s', t)) (D2 (s, t)) s :=
      h3.clm_apply (hasDerivAt_const s ((0, 1) : ℝ × ℝ)) |>.congr_deriv (by simp [D2])
    exact (h2.clm_apply h4)
  have hQ_deriv : ∀ s ∈ Icc s₁ s₂, ∀ t ∈ Icc t₁ t₂,
      HasDerivAt (fun t' => a (F (s, t')) (Ds (s, t'))) (Q (s, t)) t := by
    intro s hs' t ht'
    have hF2 : ContDiffAt ℝ 2 F (s, t) := hF_sm s hs' t ht'
    have hF_d : DifferentiableAt ℝ F (s, t) := hF2.differentiableAt (by norm_num)
    have ha_d : DifferentiableAt ℝ a (F (s, t)) := (ha _ (hF_mem s hs' t ht')).differentiableAt le_rfl
    have hι : HasDerivAt (fun t' : ℝ => (s, t')) (0, 1) t :=
      (hasDerivAt_const t s).prod (hasDerivAt_id t)
    have h1 : HasDerivAt (fun t' => F (s, t')) (Dt (s, t)) t :=
      hF_d.hasFDerivAt.comp_hasDerivAt t hι
    have h2 : HasDerivAt (fun t' => a (F (s, t'))) (fderiv ℝ a (F (s, t)) (Dt (s, t))) t :=
      ha_d.hasFDerivAt.comp_hasDerivAt t h1
    have hdf_d : DifferentiableAt ℝ (fderiv ℝ F) (s, t) :=
      (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    have h3 : HasDerivAt (fun t' => fderiv ℝ F (s, t')) (fderiv ℝ (fderiv ℝ F) (s, t) (0, 1)) t :=
      hdf_d.hasFDerivAt.comp_hasDerivAt t hι
    have h4 : HasDerivAt (fun t' => Ds (s, t')) (D2 (s, t)) t := by
      have h := h3.clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))
      refine h.congr_deriv ?_
      simp [hsymm (s, t) ⟨hs', ht'⟩]
    exact (h2.clm_apply h4)
  have hF_cont : ContinuousOn F R :=
    fun p hp => (hF_sm p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  have hfF_cont : ContinuousOn (fderiv ℝ F) R := fun p hp =>
    ((hF_sm p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hDs_cont : ContinuousOn Ds R := hfF_cont.clm_apply continuousOn_const
  have hDt_cont : ContinuousOn Dt R := hfF_cont.clm_apply continuousOn_const
  have hf2F_cont : ContinuousOn (fderiv ℝ (fderiv ℝ F)) R := fun p hp =>
    (((hF_sm p.1 hp.1 p.2 hp.2).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.continuousWithinAt
  have hD2_cont : ContinuousOn D2 R :=
    (hf2F_cont.clm_apply continuousOn_const).clm_apply continuousOn_const
  have ha_cont : ContinuousOn (fun p => a (F p)) R := fun p hp =>
    ((ha _ (hF_mem p.1 hp.1 p.2 hp.2)).continuousAt.comp
      (hF_sm p.1 hp.1 p.2 hp.2).continuousAt).continuousWithinAt
  have hda_cont : ContinuousOn (fun p => fderiv ℝ a (F p)) R := fun p hp =>
    ((((ha _ (hF_mem p.1 hp.1 p.2 hp.2)).fderiv_right (m := 0) (by norm_num)).continuousAt).comp
      (hF_sm p.1 hp.1 p.2 hp.2).continuousAt).continuousWithinAt
  have hP_cont : ContinuousOn P R :=
    ((hda_cont.clm_apply hDs_cont).clm_apply hDt_cont).add (ha_cont.clm_apply hD2_cont)
  have hQ_cont : ContinuousOn Q R :=
    ((hda_cont.clm_apply hDt_cont).clm_apply hDs_cont).add (ha_cont.clm_apply hD2_cont)
  have hP_int_t : ∀ s ∈ Icc s₁ s₂, IntervalIntegrable (fun t => P (s, t)) volume t₁ t₂ := by
    intro s hs'
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hP_cont.comp (continuousOn_const.prod continuousOn_id) (fun t ht' => ⟨hs', ht'⟩)
  have hQ_int_t : ∀ s ∈ Icc s₁ s₂, IntervalIntegrable (fun t => Q (s, t)) volume t₁ t₂ := by
    intro s hs'
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hQ_cont.comp (continuousOn_const.prod continuousOn_id) (fun t ht' => ⟨hs', ht'⟩)
  have hP_int_s : ∀ t ∈ Icc t₁ t₂, IntervalIntegrable (fun s => P (s, t)) volume s₁ s₂ := by
    intro t ht'
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hs]
    exact hP_cont.comp (continuousOn_id.prod continuousOn_const) (fun s hs' => ⟨hs', ht'⟩)
  have hlhs :
      (∫ s in s₁..s₂, ∫ t in t₁..t₂,
        (fderiv ℝ a (F (s, t)) (deriv (fun s' => F (s', t)) s) (deriv (fun t' => F (s, t')) t) -
         fderiv ℝ a (F (s, t)) (deriv (fun t' => F (s, t')) t) (deriv (fun s' => F (s', t)) s))) =
      (∫ s in s₁..s₂, ∫ t in t₁..t₂, P (s, t)) -
      (∫ s in s₁..s₂, ∫ t in t₁..t₂, Q (s, t)) := by
    have hinner : ∀ s ∈ uIcc s₁ s₂,
        (∫ t in t₁..t₂,
          (fderiv ℝ a (F (s, t)) (deriv (fun s' => F (s', t)) s) (deriv (fun t' => F (s, t')) t) -
           fderiv ℝ a (F (s, t)) (deriv (fun t' => F (s, t')) t) (deriv (fun s' => F (s', t)) s))) =
        (∫ t in t₁..t₂, P (s, t)) - (∫ t in t₁..t₂, Q (s, t)) := by
      intro s hs'
      rw [uIcc_of_le hs] at hs'
      rw [← intervalIntegral.integral_sub (hP_int_t s hs') (hQ_int_t s hs')]
      refine intervalIntegral.integral_congr fun t ht' => ?_
      rw [uIcc_of_le ht] at ht'
      rw [hDs_eq (s, t) ⟨hs', ht'⟩, hDt_eq (s, t) ⟨hs', ht'⟩]
      dsimp only [P, Q]
      ring
    rw [intervalIntegral.integral_congr hinner]
    have h1 : IntervalIntegrable (fun s => ∫ t in t₁..t₂, P (s, t)) volume s₁ s₂ := by
      have hcont : ContinuousOn (fun s => ∫ t in t₁..t₂, P (s, t)) (Icc s₁ s₂) := by
        have hP_unif : UniformContinuousOn P R :=
          (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hP_cont
        rw [Metric.continuousOn_iff]
        intro s hs' ε hε
        have hlen : 0 < (t₂ - t₁) + 1 := by linarith
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hP_unif (ε / ((t₂ - t₁) + 1)) (div_pos hε hlen)
        refine ⟨δ, hδ_pos, fun s' hs'' hdist => ?_⟩
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hP_int_t s' hs'') (hP_int_t s hs')]
        have hbd : ‖∫ t in t₁..t₂, (P (s', t) - P (s, t))‖ ≤
            (ε / ((t₂ - t₁) + 1)) * |t₂ - t₁| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht' => ?_
          rw [uIoc_of_le ht] at ht'
          have ht_icc : t ∈ Icc t₁ t₂ := Ioc_subset_Icc_self ht'
          have hpd : dist (s', t) (s, t) < δ := by
            rw [Prod.dist_eq]; simp [hdist, hδ_pos]
          exact (hδ (s', t) ⟨hs'', ht_icc⟩ (s, t) ⟨hs', ht_icc⟩ hpd).le
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hbd
        have hlt : (ε / ((t₂ - t₁) + 1)) * (t₂ - t₁) < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hlen]
          nlinarith
        exact lt_of_le_of_lt hbd hlt
      exact hcont.intervalIntegrable_of_Icc hs
    have h2 : IntervalIntegrable (fun s => ∫ t in t₁..t₂, Q (s, t)) volume s₁ s₂ := by
      have hQ_unif : UniformContinuousOn Q R :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hQ_cont
      have hcont : ContinuousOn (fun s => ∫ t in t₁..t₂, Q (s, t)) (Icc s₁ s₂) := by
        rw [Metric.continuousOn_iff]
        intro s hs' ε hε
        have hlen : 0 < (t₂ - t₁) + 1 := by linarith
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hQ_unif (ε / ((t₂ - t₁) + 1)) (div_pos hε hlen)
        refine ⟨δ, hδ_pos, fun s' hs'' hdist => ?_⟩
        rw [Real.dist_eq, ← intervalIntegral.integral_sub (hQ_int_t s' hs'') (hQ_int_t s hs')]
        have hbd : ‖∫ t in t₁..t₂, (Q (s', t) - Q (s, t))‖ ≤
            (ε / ((t₂ - t₁) + 1)) * |t₂ - t₁| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht' => ?_
          rw [uIoc_of_le ht] at ht'
          have ht_icc : t ∈ Icc t₁ t₂ := Ioc_subset_Icc_self ht'
          have hpd : dist (s', t) (s, t) < δ := by
            rw [Prod.dist_eq]; simp [hdist, hδ_pos]
          exact (hδ (s', t) ⟨hs'', ht_icc⟩ (s, t) ⟨hs', ht_icc⟩ hpd).le
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht)] at hbd
        have hlt : (ε / ((t₂ - t₁) + 1)) * (t₂ - t₁) < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hlen]
          nlinarith
        exact lt_of_le_of_lt hbd hlt
      exact hcont.intervalIntegrable_of_Icc hs
    exact intervalIntegral.integral_sub h1 h2
  have hP_eval :
      (∫ s in s₁..s₂, ∫ t in t₁..t₂, P (s, t)) =
      (∫ t in t₁..t₂, a (F (s₂, t)) (deriv (fun t' => F (s₂, t')) t)) -
      (∫ t in t₁..t₂, a (F (s₁, t)) (deriv (fun t' => F (s₁, t')) t)) := by
    rw [intervalIntegral_swap_of_continuousOn hs ht hP_cont]
    have hftc : ∀ t ∈ uIcc t₁ t₂,
        (∫ s in s₁..s₂, P (s, t)) =
        a (F (s₂, t)) (Dt (s₂, t)) - a (F (s₁, t)) (Dt (s₁, t)) := by
      intro t ht'
      rw [uIcc_of_le ht] at ht'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs' => hP_deriv t ht' s (by rwa [uIcc_of_le hs] at hs')) (hP_int_s t ht')
    rw [intervalIntegral.integral_congr hftc]
    have ha2 : IntervalIntegrable (fun t => a (F (s₂, t)) (Dt (s₂, t))) volume t₁ t₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      exact (ha_cont.clm_apply hDt_cont).comp (continuousOn_const.prod continuousOn_id)
        (fun t ht' => ⟨right_mem_Icc.mpr hs, ht'⟩)
    have ha1 : IntervalIntegrable (fun t => a (F (s₁, t)) (Dt (s₁, t))) volume t₁ t₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht]
      exact (ha_cont.clm_apply hDt_cont).comp (continuousOn_const.prod continuousOn_id)
        (fun t ht' => ⟨left_mem_Icc.mpr hs, ht'⟩)
    rw [intervalIntegral.integral_sub ha2 ha1]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht' => ?_
      rw [uIcc_of_le ht] at ht'
      rw [hDt_eq (s₂, t) ⟨right_mem_Icc.mpr hs, ht'⟩]
    · refine intervalIntegral.integral_congr fun t ht' => ?_
      rw [uIcc_of_le ht] at ht'
      rw [hDt_eq (s₁, t) ⟨left_mem_Icc.mpr hs, ht'⟩]
  have hQ_eval :
      (∫ s in s₁..s₂, ∫ t in t₁..t₂, Q (s, t)) =
      (∫ s in s₁..s₂, a (F (s, t₂)) (deriv (fun s' => F (s', t₂)) s)) -
      (∫ s in s₁..s₂, a (F (s, t₁)) (deriv (fun s' => F (s', t₁)) s)) := by
    have hftc : ∀ s ∈ uIcc s₁ s₂,
        (∫ t in t₁..t₂, Q (s, t)) =
        a (F (s, t₂)) (Ds (s, t₂)) - a (F (s, t₁)) (Ds (s, t₁)) := by
      intro s hs'
      rw [uIcc_of_le hs] at hs'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht' => hQ_deriv s hs' t (by rwa [uIcc_of_le ht] at ht')) (hQ_int_t s hs')
    rw [intervalIntegral.integral_congr hftc]
    have ha2 : IntervalIntegrable (fun s => a (F (s, t₂)) (Ds (s, t₂))) volume s₁ s₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs]
      exact (ha_cont.clm_apply hDs_cont).comp (continuousOn_id.prod continuousOn_const)
        (fun s hs' => ⟨hs', right_mem_Icc.mpr ht⟩)
    have ha1 : IntervalIntegrable (fun s => a (F (s, t₁)) (Ds (s, t₁))) volume s₁ s₂ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hs]
      exact (ha_cont.clm_apply hDs_cont).comp (continuousOn_id.prod continuousOn_const)
        (fun s hs' => ⟨hs', left_mem_Icc.mpr ht⟩)
    rw [intervalIntegral.integral_sub ha2 ha1]
    congr 1
    · refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [uIcc_of_le hs] at hs'
      rw [hDs_eq (s, t₂) ⟨hs', right_mem_Icc.mpr ht⟩]
    · refine intervalIntegral.integral_congr fun s hs' => ?_
      rw [uIcc_of_le hs] at hs'
      rw [hDs_eq (s, t₁) ⟨hs', left_mem_Icc.mpr ht⟩]
  rw [hlhs, hP_eval, hQ_eval]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBreakingNeck.GreenRect
end
