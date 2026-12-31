import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.DirHilbertFourier

/-!
Uniform `L^p(ℝ²)` multiplier bound (`1 < p < ∞`) for the regularized 2D Riesz transform `rieszMult ε j`
on Fourier-synthesized functions `fourierSynth φ`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

/-- Uniform `L^p(ℝ²)` bound for the Fourier multiplier `rieszMult ε j` on `fourierSynth`. -/
theorem rieszMult_fourierSynth_lp_le {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (j : Fin 2) {φ : ℝ × ℝ → ℂ},
      Integrable φ volume →
      Integrable (fun x : ℝ × ℝ => ‖fourierSynth φ x‖ ^ p) volume →
      Integrable (fun x : ℝ × ℝ => ‖fourierSynth (fun ξ => rieszMult ε j ξ * φ ξ) x‖ ^ p) volume ∧
      ∫ x : ℝ × ℝ, ‖fourierSynth (fun ξ => rieszMult ε j ξ * φ ξ) x‖ ^ p ≤
        C * ∫ x : ℝ × ℝ, ‖fourierSynth φ x‖ ^ p := by
  obtain ⟨C₀, hC₀, hR⟩ := rieszReg_lp_le hp1
  obtain ⟨_, _, h1d⟩ := hilbertReg_lp_le_of_integrable hp1
  refine ⟨2 ^ (p + 1) * C₀, by positivity, fun {ε} hε j {φ} hφ hfp_int => ?_⟩
  let f := fourierSynth φ
  have hf_cont : Continuous f := continuous_fourierSynth hφ
  have hre_le_norm : ∀ z : ℂ, |z.re| ≤ ‖z‖ := fun z => by
    have h : ((2 * z.re : ℝ) : ℂ) = z + star z := by apply Complex.ext <;> simp; ring
    have h2 : 2 * |z.re| ≤ 2 * ‖z‖ := by
      calc 2 * |z.re| = ‖((2 * z.re : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
        _ = ‖z + star z‖ := by rw [h]
        _ ≤ ‖z‖ + ‖star z‖ := norm_add_le _ _
        _ = 2 * ‖z‖ := by rw [norm_star]; ring
    linarith
  have him_le_norm : ∀ z : ℂ, |z.im| ≤ ‖z‖ := fun z => by
    have h : ((2 * z.im : ℝ) : ℂ) * Complex.I = z - star z := by apply Complex.ext <;> simp; ring
    have h2 : 2 * |z.im| ≤ 2 * ‖z‖ := by
      calc 2 * |z.im| = ‖((2 * z.im : ℝ) : ℂ) * Complex.I‖ := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
        _ = ‖z - star z‖ := by rw [h]
        _ ≤ ‖z‖ + ‖star z‖ := norm_sub_le _ _
        _ = 2 * ‖z‖ := by rw [norm_star]; ring
    linarith
  have hre_int : Integrable (fun x : ℝ × ℝ => |(f x).re| ^ p) volume :=
    hfp_int.mono' ((continuous_abs.comp (Complex.continuous_re.comp hf_cont)).rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
        exact rpow_le_rpow (abs_nonneg _) (hre_le_norm (f x)) (by linarith))
  have him_int : Integrable (fun x : ℝ × ℝ => |(f x).im| ^ p) volume :=
    hfp_int.mono' ((continuous_abs.comp (Complex.continuous_im.comp hf_cont)).rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
        exact rpow_le_rpow (abs_nonneg _) (him_le_norm (f x)) (by linarith))
  obtain ⟨hRre_int, hRre_le⟩ := hR hε j (show Continuous (fun y => (f y).re) from Complex.continuous_re.comp hf_cont) hre_int
  obtain ⟨hRim_int, hRim_le⟩ := hR hε j (show Continuous (fun y => (f y).im) from Complex.continuous_im.comp hf_cont) him_int
  let μθ : Measure ℝ := volume.restrict (Icc 0 Real.pi)
  have hMφ_int : Integrable (fun ξ : ℝ × ℝ => rieszMult ε j ξ * φ ξ) volume :=
    (hφ.norm.const_mul (Real.pi / 2)).mono' ((measurable_rieszMult ε j).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (rieszMult_norm_le hε j ξ) (norm_nonneg _))
  have hgood_ae : ∀ᵐ x : ℝ × ℝ ∂volume, ∀ᵐ θ : ℝ ∂μθ,
      Integrable (fun u : ℝ => (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
        f (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ)) volume := by
    let G : (ℝ × ℝ) × ℝ → ℝ → ENNReal := fun q u =>
      ENNReal.ofReal (|Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))| * ‖f (q.1.1 - u * Real.cos q.2, q.1.2 - u * Real.sin q.2)‖)
    have hG_meas : Measurable (Function.uncurry G) := by
      refine ENNReal.continuous_ofReal.measurable.comp (Continuous.measurable ?_)
      refine (continuous_abs.comp (continuous_const.mul
        (continuous_snd.div ((continuous_snd.pow 2).add continuous_const) (fun _ => by positivity)))).mul ?_
      exact hf_cont.norm.comp
        ((((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub
            (continuous_snd.mul (Real.continuous_cos.comp (continuous_snd.comp continuous_fst))))).prod_mk
          (((continuous_snd.comp (continuous_fst.comp continuous_fst)).sub
            (continuous_snd.mul (Real.continuous_sin.comp (continuous_snd.comp continuous_fst))))))
    let S : Set ((ℝ × ℝ) × ℝ) := {q | ∫⁻ u : ℝ, G q u < ⊤}
    have hS_meas : MeasurableSet S := measurableSet_lt hG_meas.lintegral_prod_right' measurable_const
    have hS_sec : ∀ θ : ℝ, ∀ᵐ x : ℝ × ℝ ∂volume, (x, θ) ∈ S := fun θ => by
      have hrot_int : Integrable (fun q : ℝ × ℝ => ‖f (rot2 θ q)‖ ^ p) volume :=
        (measurePreserving_rot2 θ).integrable_comp_emb
          (rot2 θ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding |>.mpr hfp_int
      have hslice_r : ∀ᵐ r : ℝ ∂volume, Integrable (fun t : ℝ => |‖f (rot2 θ (t, r))‖| ^ p) volume := by
        filter_upwards [hrot_int.prod_left_ae] with r hr
        simpa only [abs_norm] using hr
      have hslice_q : ∀ᵐ q : ℝ × ℝ ∂volume, (rot2 θ q, θ) ∈ S := by
        have hprod : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume),
            Integrable (fun t : ℝ => |‖f (rot2 θ (t, q.2))‖| ^ p) volume :=
          Measure.quasiMeasurePreserving_snd.ae hslice_r
        filter_upwards [hprod] with ⟨s, r⟩ hr
        obtain ⟨hint_t, _, _⟩ := h1d hε (hf_cont.norm.comp ((rot2 θ).toContinuousLinearEquiv.continuous.comp
          (continuous_id.prod_mk continuous_const))) hr
        have hsub : Integrable (fun u : ℝ =>
            |Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))| * ‖f (rot2 θ (s - u, r))‖) volume := by
          have h1 := ((hint_t s).norm.const_mul Real.pi⁻¹).comp_sub_left s
          refine h1.congr (ae_of_all _ fun u => ?_)
          simp only [sub_sub_cancel, Real.norm_eq_abs, abs_mul, abs_norm, abs_of_pos (inv_pos.mpr Real.pi_pos),
            Function.comp_apply, id_eq, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
          ring_nf; rfl
        have hrot_s : ∀ u : ℝ, rot2 θ (s - u, r) =
            ((rot2 θ (s, r)).1 - u * Real.cos θ, (rot2 θ (s, r)).2 - u * Real.sin θ) := fun u => by
          have := rot2_sub_first θ (rot2 θ (s, r)) u
          rwa [← rot2_symm, (rot2 θ).symm_apply_apply] at this
        simp only [S, mem_setOf_eq, G]
        simp_rw [← hrot_s]
        exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
          hsub.hasFiniteIntegral
      have hpre := (measurePreserving_rot2 (-θ)).quasiMeasurePreserving.ae hslice_q
      filter_upwards [hpre] with x hx
      rwa [← rot2_symm, (rot2 θ).apply_symm_apply] at hx
    have hprod_ae : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂(volume.prod μθ), q ∈ S := by
      rw [ae_iff]
      change (volume.prod μθ) Sᶜ = 0
      rw [Measure.prod_apply_symm hS_meas.compl]
      rw [lintegral_congr_ae (ae_of_all _ fun θ => by simpa [ae_iff] using hS_sec θ), lintegral_zero]
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_ae] with x hx
    filter_upwards [hx] with θ hθ
    have hcont_u : Continuous (fun u : ℝ => (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
        f (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ)) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_id.div ((continuous_id.pow 2).add continuous_const) (fun _ => by positivity)))).mul
        (hf_cont.comp ((continuous_const.sub (continuous_id.mul continuous_const)).prod_mk
          (continuous_const.sub (continuous_id.mul continuous_const))))
    refine ⟨hcont_u.aestronglyMeasurable, ?_⟩
    have hnorm : ∀ u : ℝ, ‖(((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
        f (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ)‖ₑ = G (x, θ) u := fun u => by
      rw [← ofReal_norm_eq_enorm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [HasFiniteIntegral, hnorm]; exact hθ
  have hEq_ae : ∀ᵐ x : ℝ × ℝ ∂volume,
      fourierSynth (fun ξ => rieszMult ε j ξ * φ ξ) x = rieszRegC ε j f x := by
    filter_upwards [hgood_ae] with x hx
    let F : ℝ → ℝ × ℝ → ℂ := fun θ ξ =>
      ((rieszWeight j θ : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
          hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) * φ ξ)
    have hF_int : Integrable (Function.uncurry F) (μθ.prod volume) := by
      have h1_int : Integrable (fun _ : ℝ => (1 : ℝ)) μθ :=
        (integrableOn_const (C := (1 : ℝ)) (s := Icc 0 Real.pi) (μ := (volume : Measure ℝ))).mpr
          (Or.inr measure_Icc_lt_top)
      refine (h1_int.prod_mul hφ.norm).mono' ?_ (ae_of_all _ fun ⟨θ, ξ⟩ => ?_)
      · have hw_m : Measurable (fun q : ℝ × (ℝ × ℝ) => ((rieszWeight j q.1 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.comp (continuous_rieszWeight j)).measurable.comp measurable_fst
        have hexp_m : Measurable (fun q : ℝ × (ℝ × ℝ) =>
            Complex.exp (2 * Real.pi * Complex.I * ((x.1 * q.2.1 + x.2 * q.2.2 : ℝ) : ℂ))) :=
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.mul (continuous_fst.comp continuous_snd)).add
             (continuous_const.mul (continuous_snd.comp continuous_snd)))))).measurable
        have hhm_m : Measurable (fun q : ℝ × (ℝ × ℝ) =>
            hilbertMult ε (q.2.1 * Real.cos q.1 + q.2.2 * Real.sin q.1)) :=
          (measurable_hilbertMult ε).comp
            (((continuous_fst.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)).add
             ((continuous_snd.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst))).measurable
        exact hw_m.aestronglyMeasurable.mul
          ((hexp_m.aestronglyMeasurable.mul hhm_m.aestronglyMeasurable).mul
            (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      · simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_two_pi_I, one_mul]
        have hw : |rieszWeight j θ| ≤ 1 := by
          unfold rieszWeight; split_ifs <;> [exact Real.abs_cos_le_one θ; exact Real.abs_sin_le_one θ]
        have hhm := hilbertMult_norm_le hε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)
        exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hw).trans
          (mul_le_of_le_one_left (norm_nonneg _) hhm)
    have hswap := integral_integral_swap hF_int
    have hLHS : fourierSynth (fun ξ => rieszMult ε j ξ * φ ξ) x =
        (2 : ℂ)⁻¹ * ∫ ξ : ℝ × ℝ, ∫ θ : ℝ, F θ ξ ∂μθ := by
      unfold fourierSynth rieszMult
      rw [← integral_mul_left]; congr 1; ext ξ; dsimp only
      have h1 : Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
          ((2 : ℂ)⁻¹ * (∫ θ in Icc 0 Real.pi, ((rieszWeight j θ : ℝ) : ℂ) *
            hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)) * φ ξ) =
          ((2 : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ))) *
          ((∫ θ : ℝ, ((rieszWeight j θ : ℝ) : ℂ) *
            hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) ∂μθ) * φ ξ) := by ring
      rw [h1, ← integral_mul_right, ← integral_mul_left, ← integral_mul_left]
      congr 1; ext θ; dsimp only [F]; ring
    rw [hLHS, ← hswap]
    have hcongr : ∫ θ : ℝ, (∫ ξ : ℝ × ℝ, F θ ξ) ∂μθ =
        ∫ θ : ℝ, ((rieszWeight j θ : ℝ) : ℂ) * dirHilbertC ε θ f x ∂μθ := by
      refine integral_congr_ae ?_
      filter_upwards [hx] with θ hθ
      dsimp only [F]; rw [integral_mul_left, dirHilbertC_fourierSynth_of_integrable hε θ hφ x hθ]
    rw [hcongr]
    have hθ_int : Integrable (fun θ : ℝ => ((rieszWeight j θ : ℝ) : ℂ) * dirHilbertC ε θ f x) μθ := by
      refine (hF_int.integral_prod_left).congr ?_
      filter_upwards [hx] with θ hθ
      dsimp only [Function.uncurry, F]; rw [integral_mul_left, dirHilbertC_fourierSynth_of_integrable hε θ hφ x hθ]
    have h2inv : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h2inv]
    apply Complex.ext
    · have hre := (Complex.reCLM.integral_comp_comm hθ_int).symm
      simp only [Complex.reCLM_apply] at hre
      simp only [rieszRegC, rieszReg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre]
      congr 1
    · have him := (Complex.imCLM.integral_comp_comm hθ_int).symm
      simp only [Complex.imCLM_apply] at him
      simp only [rieszRegC, rieszReg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
      congr 1
  have hdom : Integrable (fun x : ℝ × ℝ =>
      2 ^ p * (|rieszReg ε j (fun y => (f y).re) x| ^ p + |rieszReg ε j (fun y => (f y).im) x| ^ p)) volume :=
    (hRre_int.add hRim_int).const_mul (2 ^ p)
  have hg_cont : Continuous (fourierSynth (fun ξ => rieszMult ε j ξ * φ ξ)) :=
    continuous_fourierSynth hMφ_int
  have hgp_int : Integrable (fun x : ℝ × ℝ => ‖fourierSynth (fun ξ => rieszMult ε j ξ * φ ξ) x‖ ^ p) volume := by
    refine hdom.mono' ((hg_cont.norm.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable) ?_
    filter_upwards [hEq_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _), hx]
    exact complex_norm_rpow_le hp1.le (rieszRegC ε j f x)
  refine ⟨hgp_int, ?_⟩
  have hre_le : ∫ x : ℝ × ℝ, |(f x).re| ^ p ≤ ∫ x : ℝ × ℝ, ‖f x‖ ^ p :=
    integral_mono hre_int hfp_int fun x => rpow_le_rpow (abs_nonneg _) (hre_le_norm (f x)) (by linarith)
  have him_le : ∫ x : ℝ × ℝ, |(f x).im| ^ p ≤ ∫ x : ℝ × ℝ, ‖f x‖ ^ p :=
    integral_mono him_int hfp_int fun x => rpow_le_rpow (abs_nonneg _) (him_le_norm (f x)) (by linarith)
  calc ∫ x : ℝ × ℝ, ‖fourierSynth (fun ξ => rieszMult ε j ξ * φ ξ) x‖ ^ p
      ≤ ∫ x : ℝ × ℝ, 2 ^ p * (|rieszReg ε j (fun y => (f y).re) x| ^ p +
          |rieszReg ε j (fun y => (f y).im) x| ^ p) := by
            refine integral_mono_ae hgp_int hdom ?_
            filter_upwards [hEq_ae] with x hx
            rw [hx]; exact complex_norm_rpow_le hp1.le (rieszRegC ε j f x)
    _ = 2 ^ p * ((∫ x : ℝ × ℝ, |rieszReg ε j (fun y => (f y).re) x| ^ p) +
          (∫ x : ℝ × ℝ, |rieszReg ε j (fun y => (f y).im) x| ^ p)) := by
            rw [integral_mul_left, integral_add hRre_int hRim_int]
    _ ≤ 2 ^ p * (C₀ * (∫ x : ℝ × ℝ, ‖f x‖ ^ p) + C₀ * (∫ x : ℝ × ℝ, ‖f x‖ ^ p)) := by
            have h1 := hRre_le.trans (mul_le_mul_of_nonneg_left hre_le hC₀.le)
            have h2 := hRim_le.trans (mul_le_mul_of_nonneg_left him_le hC₀.le)
            gcongr
    _ = 2 ^ (p + 1) * C₀ * ∫ x : ℝ × ℝ, ‖f x‖ ^ p := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
