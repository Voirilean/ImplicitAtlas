import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.FourierHilbert

/-!
2D Fourier synthesis and pointwise multiplier identity for the directional regularized Hilbert transform.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open MeasureTheory Set Filter Topology Real

def fourierSynth (φ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ∫ ξ : ℝ × ℝ, Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * φ ξ
def dirHilbertC (ε θ : ℝ) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ⟨dirHilbert ε θ (fun y => (f y).re) x, dirHilbert ε θ (fun y => (f y).im) x⟩
def rieszRegC (ε : ℝ) (j : Fin 2) (f : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  ⟨rieszReg ε j (fun y => (f y).re) x, rieszReg ε j (fun y => (f y).im) x⟩
lemma norm_exp_two_pi_I (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  have h : (2 * Real.pi * Complex.I * (r : ℂ)) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
lemma continuous_rieszWeight (j : Fin 2) : Continuous (rieszWeight j) := by
  unfold rieszWeight; split_ifs
  · exact Real.continuous_cos
  · exact Real.continuous_sin

lemma measurable_rieszMult (ε : ℝ) (j : Fin 2) : Measurable (rieszMult ε j) := by
  have hker : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      (rieszWeight j q.2 : ℂ) * hilbertMult ε (q.1.1 * Real.cos q.2 + q.1.2 * Real.sin q.2)) :=
    ((Complex.continuous_ofReal.comp (continuous_rieszWeight j)).measurable.comp measurable_snd).mul
      ((measurable_hilbertMult ε).comp
        (((continuous_fst.comp continuous_fst).mul (Real.continuous_cos.comp continuous_snd)).add
         ((continuous_snd.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd))).measurable)
  exact measurable_const.mul hker.stronglyMeasurable.integral_prod_right'.measurable

lemma continuous_fourierSynth {φ : ℝ × ℝ → ℂ} (hφ : Integrable φ volume) :
    Continuous (fourierSynth φ) := by
  refine continuous_of_dominated (bound := fun ξ => ‖φ ξ‖) ?_ ?_ hφ.norm ?_
  · intro x
    exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))).aestronglyMeasurable).mul
      hφ.aestronglyMeasurable
  · intro x; exact ae_of_all _ fun ξ => by rw [norm_mul, norm_exp_two_pi_I, one_mul]
  · exact ae_of_all _ fun ξ =>
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))))).mul continuous_const

lemma fourierSynth_add {φ ψ : ℝ × ℝ → ℂ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (x : ℝ × ℝ) :
    fourierSynth (fun ξ => φ ξ + ψ ξ) x = fourierSynth φ x + fourierSynth ψ x := by
  unfold fourierSynth; simp_rw [mul_add]
  have hi : ∀ {g : ℝ × ℝ → ℂ}, Integrable g volume → Integrable (fun ξ : ℝ × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * g ξ) volume :=
    fun hg => hg.norm.mono'
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))).aestronglyMeasurable).mul
        hg.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by rw [norm_mul, norm_exp_two_pi_I, one_mul])
  exact integral_add (hi hφ) (hi hψ)

lemma fourierSynth_const_mul (c : ℂ) (φ : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    fourierSynth (fun ξ => c * φ ξ) x = c * fourierSynth φ x := by
  unfold fourierSynth; rw [← integral_mul_left]; congr 1; ext ξ; ring

lemma complex_norm_rpow_le {p : ℝ} (hp : 1 ≤ p) (z : ℂ) :
    ‖z‖ ^ p ≤ 2 ^ p * (|z.re| ^ p + |z.im| ^ p) := by
  have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
  have h2 : |z.re| + |z.im| ≤ 2 * max |z.re| |z.im| := by linarith [le_max_left |z.re| |z.im|, le_max_right |z.re| |z.im|]
  calc ‖z‖ ^ p ≤ (2 * max |z.re| |z.im|) ^ p := rpow_le_rpow (norm_nonneg _) (h1.trans h2) (by linarith)
    _ = 2 ^ p * (max |z.re| |z.im|) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))
    _ ≤ 2 ^ p * (|z.re| ^ p + |z.im| ^ p) := by
        gcongr; rcases max_cases |z.re| |z.im| with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith [rpow_nonneg (abs_nonneg z.im) p]
        · rw [hm]; linarith [rpow_nonneg (abs_nonneg z.re) p]

lemma rot2_sub_first (θ : ℝ) (x : ℝ × ℝ) (u : ℝ) :
    rot2 θ ((rot2 (-θ) x).1 - u, (rot2 (-θ) x).2) = (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ) := by
  have h := Real.sin_sq_add_cos_sq θ
  ext <;> simp [rot2, Real.cos_neg, Real.sin_neg]
  · calc (x.1 * Real.cos θ + x.2 * Real.sin θ - u) * Real.cos θ -
          (-(x.1 * Real.sin θ) + x.2 * Real.cos θ) * Real.sin θ
        = x.1 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - u * Real.cos θ := by ring
      _ = x.1 - u * Real.cos θ := by rw [h, mul_one]
  · calc (x.1 * Real.cos θ + x.2 * Real.sin θ - u) * Real.sin θ +
          (-(x.1 * Real.sin θ) + x.2 * Real.cos θ) * Real.cos θ
        = x.2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) - u * Real.sin θ := by ring
      _ = x.2 - u * Real.sin θ := by rw [h, mul_one]

/-- Pointwise Fourier multiplier identity for `dirHilbertC` when the 1D kernel product is integrable. -/
lemma dirHilbertC_fourierSynth_of_integrable {ε : ℝ} (hε : 0 < ε) (θ : ℝ)
    {φ : ℝ × ℝ → ℂ} (hφ : Integrable φ volume) (x : ℝ × ℝ)
    (hint : Integrable (fun u : ℝ =>
      (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
        fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ)) volume) :
    dirHilbertC ε θ (fourierSynth φ) x =
      ∫ ξ : ℝ × ℝ, Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
        hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) * φ ξ := by
  have hdir_eq : dirHilbertC ε θ (fourierSynth φ) x =
      ∫ u : ℝ, (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
        fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ) := by
    apply Complex.ext
    · have hre := (Complex.reCLM.integral_comp_comm hint).symm
      simp only [Complex.reCLM_apply] at hre
      rw [hre]; simp only [dirHilbertC, dirHilbert, hilbertReg]
      rw [← integral_mul_left]
      have hsub := integral_sub_left_eq_self
        (fun t : ℝ => Real.pi⁻¹ * (((rot2 (-θ) x).1 - t) / (((rot2 (-θ) x).1 - t) ^ 2 + ε ^ 2) *
          (fourierSynth φ (rot2 θ (t, (rot2 (-θ) x).2))).re)) volume (rot2 (-θ) x).1
      rw [← hsub]; congr 1; ext u
      simp only [sub_sub_cancel, rot2_sub_first, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; ring
    · have him := (Complex.imCLM.integral_comp_comm hint).symm
      simp only [Complex.imCLM_apply] at him
      rw [him]; simp only [dirHilbertC, dirHilbert, hilbertReg]
      rw [← integral_mul_left]
      have hsub := integral_sub_left_eq_self
        (fun t : ℝ => Real.pi⁻¹ * (((rot2 (-θ) x).1 - t) / (((rot2 (-θ) x).1 - t) ^ 2 + ε ^ 2) *
          (fourierSynth φ (rot2 θ (t, (rot2 (-θ) x).2))).im)) volume (rot2 (-θ) x).1
      rw [← hsub]; congr 1; ext u
      simp only [sub_sub_cancel, rot2_sub_first, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]; ring
  rw [hdir_eq]
  let R : ℕ → ℝ := fun n => ((n : ℝ) + 2) * ε
  have hR_gt : ∀ n, ε < R n := fun n => by dsimp [R]; nlinarith
  have hR_pos : ∀ n, 0 < R n := fun n => lt_trans hε (hR_gt n)
  let seq : ℕ → ℂ := fun n => ∫ u : ℝ,
    (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2)) * ((R n) ^ 2 / (u ^ 2 + (R n) ^ 2))) : ℝ) : ℂ) *
      fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ)
  have hlim1 : Tendsto seq atTop (𝓝 (∫ u : ℝ,
      (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
        fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ))) := by
    refine tendsto_integral_of_dominated_convergence (fun u => ‖(((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
        fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ)‖) ?_ hint.norm ?_ ?_
    · intro n
      have hcont : Continuous (fun u : ℝ => (((R n) ^ 2 / (u ^ 2 + (R n) ^ 2) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.div ((continuous_id.pow 2).add continuous_const)
          (fun u => by have := hR_pos n; positivity))
      exact (hcont.aestronglyMeasurable.mul hint.aestronglyMeasurable).congr
        (ae_of_all _ fun u => by dsimp only [Pi.mul_apply]; push_cast; ring)
    · intro n; refine ae_of_all _ fun u => ?_
      have hfac : ((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2)) * ((R n) ^ 2 / (u ^ 2 + (R n) ^ 2)) : ℝ) : ℂ) *
          fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ) =
          (((R n) ^ 2 / (u ^ 2 + (R n) ^ 2) : ℝ) : ℂ) *
          ((((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
            fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ)) := by push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hle1 : |(R n) ^ 2 / (u ^ 2 + (R n) ^ 2)| ≤ 1 := by
        rw [abs_of_pos (div_pos (sq_pos_of_pos (hR_pos n)) (by have := hR_pos n; positivity)),
          div_le_one (by have := hR_pos n; positivity)]; linarith [sq_nonneg u]
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
    · refine ae_of_all _ fun u => ?_
      have hfac : ∀ n, ((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2)) * ((R n) ^ 2 / (u ^ 2 + (R n) ^ 2)) : ℝ) : ℂ) *
          fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ) =
          (((R n) ^ 2 / (u ^ 2 + (R n) ^ 2) : ℝ) : ℂ) *
          ((((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
            fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ)) := fun n => by push_cast; ring
      simp_rw [hfac]
      have ht : Tendsto (fun n : ℕ => (R n) ^ 2 / (u ^ 2 + (R n) ^ 2)) atTop (𝓝 1) := by
        have hEq : ∀ n : ℕ, (R n) ^ 2 / (u ^ 2 + (R n) ^ 2) = (1 + u ^ 2 / (R n) ^ 2)⁻¹ := fun n => by
          have hr0 : (R n) ^ 2 ≠ 0 := (sq_pos_of_pos (hR_pos n)).ne'
          have hd : u ^ 2 + (R n) ^ 2 ≠ 0 := by have := hR_pos n; positivity
          field_simp [hr0, hd]; ring
        simp_rw [hEq]
        have hR_inf : Tendsto (fun n : ℕ => (R n) ^ 2) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max b 0 / ε ^ 2), fun n hn => by
            have h1 : max b 0 / ε ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
            have h2 : max b 0 ≤ (n : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp h1
            have h3 : b ≤ max b 0 := le_max_left _ _
            have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            dsimp [R]; nlinarith [sq_pos_of_pos hε]⟩
        have hsum : Tendsto (fun n : ℕ => 1 + u ^ 2 / (R n) ^ 2) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hR_inf)
        rw [add_zero] at hsum
        have hinv := hsum.inv₀ one_ne_zero
        rw [inv_one] at hinv; exact hinv
      have hmul := ((Complex.continuous_ofReal.tendsto 1).comp ht).mul
        (tendsto_const_nhds (x := (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2))) : ℝ) : ℂ) *
          fourierSynth φ (x.1 - u * Real.cos θ, x.2 - u * Real.sin θ)))
      rw [Complex.ofReal_one, one_mul] at hmul; exact hmul
  have hseq_eq : ∀ n : ℕ, seq n = ∫ ξ : ℝ × ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * φ ξ *
        ((((R n) ^ 2 / ((R n) ^ 2 - ε ^ 2) : ℝ) : ℂ) *
          (hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) -
           hilbertMult (R n) (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ))) := fun n => by
    let K : ℝ → ℂ := fun u => (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2)) * ((R n) ^ 2 / (u ^ 2 + (R n) ^ 2))) : ℝ) : ℂ)
    have hK_int : Integrable K volume := by
      have hdom : Integrable (fun u : ℝ => (R n / (2 * ε)) * poissonKernel (R n) u) volume :=
        (integrable_poissonKernel (hR_pos n)).const_mul _
      refine hdom.mono' ?_ (ae_of_all _ fun u => ?_)
      · exact (Complex.continuous_ofReal.comp ((continuous_const.mul
          (continuous_id.div ((continuous_id.pow 2).add continuous_const) (fun _ => by positivity))).mul
          (continuous_const.div ((continuous_id.pow 2).add continuous_const)
            (fun _ => by have := hR_pos n; positivity)))).aestronglyMeasurable
      · simp only [K, Complex.norm_real, Real.norm_eq_abs]
        have halg : Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2)) * ((R n) ^ 2 / (u ^ 2 + (R n) ^ 2)) =
            R n * (u / (u ^ 2 + ε ^ 2)) * poissonKernel (R n) u := by
          unfold poissonKernel
          have hd1 : u ^ 2 + ε ^ 2 ≠ 0 := by positivity
          have hd2 : u ^ 2 + (R n) ^ 2 ≠ 0 := by have := hR_pos n; positivity
          field_simp [hd1, hd2, (hR_pos n).ne', Real.pi_pos.ne']; ring
        rw [halg, abs_mul, abs_mul, abs_of_pos (hR_pos n), abs_of_pos (poissonKernel_pos (hR_pos n) u)]
        have hub : |u / (u ^ 2 + ε ^ 2)| ≤ (2 * ε)⁻¹ := by
          rw [abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2),
            div_le_iff₀ (by positivity : 0 < u ^ 2 + ε ^ 2),
            inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * ε)]
          nlinarith [sq_nonneg (|u| - ε), sq_abs u]
        have h1 : 0 ≤ R n := (hR_pos n).le
        have h2 : 0 ≤ poissonKernel (R n) u := poissonKernel_nonneg (hR_pos n) u
        calc R n * |u / (u ^ 2 + ε ^ 2)| * poissonKernel (R n) u
            ≤ R n * (2 * ε)⁻¹ * poissonKernel (R n) u := by gcongr
          _ = R n / (2 * ε) * poissonKernel (R n) u := by ring
    let F : ℝ → ℝ × ℝ → ℂ := fun u ξ =>
      K u * (Complex.exp (2 * Real.pi * Complex.I *
        (((x.1 - u * Real.cos θ) * ξ.1 + (x.2 - u * Real.sin θ) * ξ.2 : ℝ) : ℂ)) * φ ξ)
    have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
      refine (hK_int.norm.prod_mul hφ.norm).mono' ?_ (ae_of_all _ fun ⟨u, ξ⟩ => ?_)
      · have hc : Continuous (fun q : ℝ × (ℝ × ℝ) => Complex.exp (2 * Real.pi * Complex.I *
            (((x.1 - q.1 * Real.cos θ) * q.2.1 + (x.2 - q.1 * Real.sin θ) * q.2.2 : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (((continuous_const.sub (continuous_fst.mul continuous_const)).mul (continuous_fst.comp continuous_snd)).add
             ((continuous_const.sub (continuous_fst.mul continuous_const)).mul (continuous_snd.comp continuous_snd)))))
        exact (hK_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
          (hc.aestronglyMeasurable.mul
            (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
      · simp only [Function.uncurry, F, norm_mul, norm_exp_two_pi_I, one_mul]; exact le_rfl
    have hswap := integral_integral_swap hF_int
    have hL : seq n = ∫ u : ℝ, ∫ ξ : ℝ × ℝ, F u ξ := by
      dsimp only [seq, F, K, fourierSynth]
      congr 1; ext u; rw [integral_mul_left]
    rw [hL, hswap]
    congr 1; ext ξ
    have hsplit : ∀ u : ℝ, F u ξ =
        (Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * φ ξ) *
        (Complex.exp (-(2 * Real.pi * Complex.I * ((u * (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) : ℝ) : ℂ))) * K u) := fun u => by
      dsimp only [F]
      have hexp : Complex.exp (2 * Real.pi * Complex.I *
          (((x.1 - u * Real.cos θ) * ξ.1 + (x.2 - u * Real.sin θ) * ξ.2 : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((u * (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) : ℝ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    simp_rw [hsplit, integral_mul_left]
    rw [fourierIntegral_hilbertKernel_damped hε (hR_gt n)]
  have hlim2 : Tendsto seq atTop (𝓝 (∫ ξ : ℝ × ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) *
        hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) * φ ξ)) := by
    rw [show seq = fun n : ℕ => ∫ ξ : ℝ × ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * φ ξ *
        ((((R n) ^ 2 / ((R n) ^ 2 - ε ^ 2) : ℝ) : ℂ) *
          (hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) -
           hilbertMult (R n) (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ))) from funext hseq_eq]
    refine tendsto_integral_of_dominated_convergence (fun ξ => 4 * ‖φ ξ‖) ?_ (hφ.norm.const_mul 4) ?_ ?_
    · intro n
      have h1 : AEStronglyMeasurable (fun ξ : ℝ × ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * φ ξ) volume :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))).aestronglyMeasurable.mul
          hφ.aestronglyMeasurable
      have hdot_m : Measurable (fun ξ : ℝ × ℝ => ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) :=
        ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)).measurable
      exact h1.mul (aestronglyMeasurable_const.mul
        (((measurable_hilbertMult ε).comp hdot_m).sub ((measurable_hilbertMult (R n)).comp hdot_m)).aestronglyMeasurable)
    · intro n; refine ae_of_all _ fun ξ => ?_
      rw [norm_mul, norm_mul, norm_exp_two_pi_I, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hratio : |(R n) ^ 2 / ((R n) ^ 2 - ε ^ 2)| ≤ 2 := by
        have hge : 2 * ε ≤ R n := by dsimp [R]; nlinarith
        have hd : 0 < (R n) ^ 2 - ε ^ 2 := by nlinarith
        rw [abs_of_pos (div_pos (sq_pos_of_pos (hR_pos n)) hd), div_le_iff₀ hd]; nlinarith
      have hdiff : ‖hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) -
          hilbertMult (R n) (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)‖ ≤ 2 := by
        have h1 := hilbertMult_norm_le hε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)
        have h2 := hilbertMult_norm_le (hR_pos n) (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)
        exact (norm_sub_le _ _).trans (by linarith)
      have hprod : |(R n) ^ 2 / ((R n) ^ 2 - ε ^ 2)| *
          ‖hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) -
            hilbertMult (R n) (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)‖ ≤ 4 := by
        nlinarith [abs_nonneg ((R n) ^ 2 / ((R n) ^ 2 - ε ^ 2)),
          norm_nonneg (hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ) -
            hilbertMult (R n) (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ))]
      nlinarith [norm_nonneg (φ ξ)]
    · refine ae_of_all _ fun ξ => ?_
      have hrat_lim : Tendsto (fun n : ℕ => (((R n) ^ 2 / ((R n) ^ 2 - ε ^ 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
        have hreal : Tendsto (fun n : ℕ => (R n) ^ 2 / ((R n) ^ 2 - ε ^ 2)) atTop (𝓝 1) := by
          have hEq : ∀ n : ℕ, (R n) ^ 2 / ((R n) ^ 2 - ε ^ 2) = (1 - ε ^ 2 / (R n) ^ 2)⁻¹ := fun n => by
            have hr0 : (R n) ^ 2 ≠ 0 := (sq_pos_of_pos (hR_pos n)).ne'
            have hd : (R n) ^ 2 - ε ^ 2 ≠ 0 := by have := hR_gt n; nlinarith
            field_simp [hr0, hd]
          simp_rw [hEq]
          have hR_inf : Tendsto (fun n : ℕ => (R n) ^ 2) atTop atTop :=
            tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max b 0 / ε ^ 2), fun n hn => by
              have h1 : max b 0 / ε ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
              have h2 : max b 0 ≤ (n : ℝ) * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp h1
              have h3 : b ≤ max b 0 := le_max_left _ _
              have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              dsimp [R]; nlinarith [sq_pos_of_pos hε]⟩
          have hsub : Tendsto (fun n : ℕ => 1 - ε ^ 2 / (R n) ^ 2) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hR_inf)
          rw [sub_zero] at hsub
          have hinv := hsub.inv₀ one_ne_zero
          rw [inv_one] at hinv; exact hinv
        exact (Complex.continuous_ofReal.tendsto 1).comp hreal
      have hm_lim : Tendsto (fun n : ℕ => hilbertMult (R n) (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)) atTop (𝓝 0) := by
        set τ := ξ.1 * Real.cos θ + ξ.2 * Real.sin θ
        by_cases hτ : τ = 0
        · simp [hilbertMult, hτ]
        · have hpos : 0 < 2 * Real.pi * |τ| := by have := abs_pos.mpr hτ; positivity
          have hR_inf : Tendsto R atTop atTop :=
            tendsto_atTop_atTop.mpr fun b => ⟨Nat.ceil (max b 0 / ε), fun n hn => by
              have h1 : max b 0 / ε ≤ (n : ℝ) := Nat.ceil_le.mp hn
              have h2 : max b 0 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp h1
              have h3 : b ≤ max b 0 := le_max_left _ _
              dsimp [R]; nlinarith⟩
          have hexp : Tendsto (fun n : ℕ => Real.exp (-(2 * Real.pi * R n * |τ|))) atTop (𝓝 0) := by
            have hneg : Tendsto (fun n : ℕ => -(2 * Real.pi * R n * |τ|)) atTop atBot := by
              have hmul : Tendsto (fun n : ℕ => R n * (2 * Real.pi * |τ|)) atTop atTop :=
                hR_inf.atTop_mul_const hpos
              have hneg0 : Tendsto (fun n : ℕ => -(R n * (2 * Real.pi * |τ|))) atTop atBot :=
                tendsto_neg_atTop_atBot.comp hmul
              convert hneg0 using 1; ext n; ring
            exact Real.tendsto_exp_atBot.comp hneg
          have hcexp : Tendsto (fun n : ℕ => Complex.exp ((-(2 * Real.pi * R n * |τ|) : ℝ) : ℂ)) atTop (𝓝 0) := by
            have hEq : ∀ n, Complex.exp ((-(2 * Real.pi * R n * |τ|) : ℝ) : ℂ) =
                ((Real.exp (-(2 * Real.pi * R n * |τ|)) : ℝ) : ℂ) := fun n => (Complex.ofReal_exp _).symm
            simp_rw [hEq]
            have h0 := (Complex.continuous_ofReal.tendsto 0).comp hexp
            rw [Complex.ofReal_zero] at h0; exact h0
          have hhm := (tendsto_const_nhds (x := -Complex.I *
            (if 0 < τ then (1 : ℂ) else if τ < 0 then -1 else 0))).mul hcexp
          rw [mul_zero] at hhm
          refine hhm.congr fun n => ?_; unfold hilbertMult; rfl
      have hsub_lim := (tendsto_const_nhds (x := hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ))).sub hm_lim
      rw [sub_zero] at hsub_lim
      have hmul1 := hrat_lim.mul hsub_lim; rw [one_mul] at hmul1
      have hmul2 := (tendsto_const_nhds (x := Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * φ ξ)).mul hmul1
      convert hmul2 using 1; rw [mul_right_comm]
  exact tendsto_nhds_unique hlim1 hlim2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
