import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Courant–Lebesgue Oscillation Bound for Injective Holomorphic Maps

We prove a completely elementary Courant–Lebesgue oscillation bound for injective holomorphic maps
`h : U → ℂ` on discs and annuli, using only:
- the stereographic embedding `st : ℂ → ℝ³` into the unit sphere `S²`,
- change of variables (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`),
- Cauchy–Schwarz on `[0, 2π]`,
- the open mapping theorem for non-constant holomorphic maps, and
- connectedness of `S²` minus two small spherical caps.
-/

noncomputable section
open scoped ENNReal NNReal Topology Real
open Set Filter Metric MeasureTheory Complex

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue

abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Stereographic map `st : ℂ → ℝ³` and chordal geometry -/

/-- Stereographic projection from `ℂ` to the unit sphere `S² ⊂ ℝ³`. -/
def st (z : ℂ) : R3 :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm
    ![2 * z.re / (1 + ‖z‖ ^ 2), 2 * z.im / (1 + ‖z‖ ^ 2), (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)]

lemma one_add_norm_sq_pos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  ring

lemma st_norm_sq (z : ℂ) : ‖st z‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [st, Fin.sum_univ_three, WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Real.norm_eq_abs, sq_abs]
  have hpos : (1 + ‖z‖ ^ 2) ≠ 0 := (one_add_norm_sq_pos z).ne'
  have hre := norm_sq_eq_re_im z
  rw [Complex.norm_eq_abs] at hre hpos ⊢
  field_simp [hpos]
  nlinarith [hre]

lemma st_norm (z : ℂ) : ‖st z‖ = 1 := by
  have h := st_norm_sq z
  nlinarith [norm_nonneg (st z)]

/-- Explicit chordal distance formula: `‖st z - st w‖^2 = 4 ‖z - w‖^2 / ((1 + ‖z‖^2)(1 + ‖w‖^2))`. -/
lemma st_dist_sq (z w : ℂ) :
    ‖st z - st w‖ ^ 2 = 4 * ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [st, PiLp.sub_apply, Fin.sum_univ_three, WithLp.equiv_symm_pi_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hz : 1 + ‖z‖ ^ 2 ≠ 0 := (one_add_norm_sq_pos z).ne'
  have hw : 1 + ‖w‖ ^ 2 ≠ 0 := (one_add_norm_sq_pos w).ne'
  have h1 := norm_sq_eq_re_im z
  have h2 := norm_sq_eq_re_im w
  have h3 : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
    simpa [Complex.sub_re, Complex.sub_im] using norm_sq_eq_re_im (z - w)
  rw [h3]
  rw [Complex.norm_eq_abs] at h1 h2 hz hw ⊢
  field_simp [hz, hw]
  rw [h1, h2]
  ring

lemma st_dist (z w : ℂ) :
    ‖st z - st w‖ = 2 * ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := by
  have hsq := st_dist_sq z w
  have hlhs : 0 ≤ ‖st z - st w‖ := norm_nonneg _
  have hrhs : 0 ≤ 2 * ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := by
    positivity
  have hsq2 : (2 * ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))) ^ 2 =
      4 * ‖z - w‖ ^ 2 / ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (one_add_norm_sq_pos z).le,
      Real.sq_sqrt (one_add_norm_sq_pos w).le]
    ring
  nlinarith [sq_nonneg (‖st z - st w‖ -
    2 * ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)))]

lemma continuous_st : Continuous st := by
  unfold st
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (continuous_const.mul Complex.continuous_re).div
      (continuous_const.add (continuous_norm.pow 2)) fun z => (one_add_norm_sq_pos z).ne'
  · exact (continuous_const.mul Complex.continuous_im).div
      (continuous_const.add (continuous_norm.pow 2)) fun z => (one_add_norm_sq_pos z).ne'
  · exact ((continuous_norm.pow 2).sub continuous_const).div
      (continuous_const.add (continuous_norm.pow 2)) fun z => (one_add_norm_sq_pos z).ne'

/-- Chordal metric bound along a `C¹` curve `γ : ℝ → ℂ`:
`‖st (γ b) - st (γ a)‖ ≤ 2 * ∫ t in a..b, ‖deriv γ t‖ / (1 + ‖γ t‖^2)`. -/
lemma st_dist_le_integral {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivAt γ (deriv γ t) t)
    (hcont : ContinuousOn (fun t => ‖deriv γ t‖ / (1 + ‖γ t‖ ^ 2)) (Set.Icc a b)) :
    ‖st (γ b) - st (γ a)‖ ≤ 2 * ∫ t in a..b, ‖deriv γ t‖ / (1 + ‖γ t‖ ^ 2) := by
  -- Use `norm_image_sub_le_of_norm_deriv_le` via antiderivative `F t = 2 * ∫ s in a..t, ...`
  let f : ℝ → ℝ := fun t => 2 * (‖deriv γ t‖ / (1 + ‖γ t‖ ^ 2))
  have hf_cont : ContinuousOn f (Set.Icc a b) := continuousOn_const.mul hcont
  let F : ℝ → ℝ := fun t => ∫ s in a..t, f s
  -- Check `‖deriv (st ∘ γ) t‖ ≤ f t` via chordal distance quotient
  have hbound : ∀ t ∈ Set.Ico a b,
      ∀ ε > 0, ∀ᶠ s in 𝓝[>] t, ‖st (γ s) - st (γ t)‖ ≤ (f t + ε) * (s - t) := by
    intro t ht ε hε
    have hγt := hγ t (Set.Ico_subset_Icc_self ht)
    have hcont_γ : ContinuousAt γ t := hγt.continuousAt
    have hlim_q : Tendsto (fun s => ‖γ s - γ t‖ / (s - t)) (𝓝[>] t) (𝓝 ‖deriv γ t‖) := by
      have h1 : Tendsto (slope γ t) (𝓝[>] t) (𝓝 (deriv γ t)) :=
        (hasDerivAt_iff_tendsto_slope.mp hγt).mono_left (nhdsWithin_mono t fun x hx => ne_of_gt hx)
      have h2 := h1.norm
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hpos : 0 < s - t := sub_pos.mpr hs
      rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div]
    have hlim_den : Tendsto (fun s => Real.sqrt (1 + ‖γ s‖ ^ 2) * Real.sqrt (1 + ‖γ t‖ ^ 2))
        (𝓝[>] t) (𝓝 (1 + ‖γ t‖ ^ 2)) := by
      have h1 : Tendsto (fun s => Real.sqrt (1 + ‖γ s‖ ^ 2)) (𝓝[>] t)
          (𝓝 (Real.sqrt (1 + ‖γ t‖ ^ 2))) :=
        ((continuous_const.add (continuous_norm.pow 2)).sqrt.continuousAt.comp hcont_γ).tendsto.mono_left
          nhdsWithin_le_nhds
      have hsq : Real.sqrt (1 + ‖γ t‖ ^ 2) * Real.sqrt (1 + ‖γ t‖ ^ 2) = 1 + ‖γ t‖ ^ 2 :=
        Real.mul_self_sqrt (one_add_norm_sq_pos (γ t)).le
      have hmul : Tendsto (fun s => Real.sqrt (1 + ‖γ s‖ ^ 2) * Real.sqrt (1 + ‖γ t‖ ^ 2))
          (𝓝[>] t) (𝓝 (Real.sqrt (1 + ‖γ t‖ ^ 2) * Real.sqrt (1 + ‖γ t‖ ^ 2))) :=
        h1.mul tendsto_const_nhds
      rwa [hsq] at hmul
    have hlim_all : Tendsto (fun s => ‖st (γ s) - st (γ t)‖ / (s - t)) (𝓝[>] t) (𝓝 (f t)) := by
      have h1 := (tendsto_const_nhds (x := (2 : ℝ)).mul hlim_q).div hlim_den
        (one_add_norm_sq_pos (γ t)).ne'
      have h2 : 2 * ‖deriv γ t‖ / (1 + ‖γ t‖ ^ 2) = f t := by simp [f, mul_div_assoc]
      rw [h2] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Pi.div_apply]
      rw [st_dist]
      ring
    filter_upwards [hlim_all (Iio_mem_nhds (lt_add_of_pos_right (f t) hε)),
      self_mem_nhdsWithin] with s hs hst
    have hpos : 0 < s - t := sub_pos.mpr hst
    exact (div_le_iff₀ hpos).mp hs.le
  -- Apply standard 1D mean value / Gronwall inequality on `[a, b]`
  have hle_eps : ∀ ε > 0, ‖st (γ b) - st (γ a)‖ ≤ F b + ε * (b - a) := by
    intro ε hε
    let P : ℝ → Prop := fun t => ‖st (γ t) - st (γ a)‖ ≤ F t + ε * (t - a)
    let S : Set ℝ := {t ∈ Set.Icc a b | P t}
    have hSa : a ∈ S := ⟨⟨le_rfl, hab⟩, by simp [P, F]⟩
    have hS_bdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
    let c := sSup S
    have hca : a ≤ c := le_csSup hS_bdd hSa
    have hcb : c ≤ b := csSup_le ⟨a, hSa⟩ fun t ht => ht.1.2
    have hcont_stγ : ContinuousOn (fun t => st (γ t)) (Set.Icc a b) :=
      continuous_st.comp_continuousOn fun t ht => (hγ t ht).continuousAt.continuousWithinAt
    have hcont_F : ContinuousOn F (Set.Icc a b) := by
      rw [← Set.uIcc_of_le hab]
      exact intervalIntegral.continuousOn_primitive_interval'
        (hf_cont.intervalIntegrable_of_Icc hab) (Set.left_mem_uIcc)
    have hS_closed : IsClosed S := by
      have h1 : IsClosed (Set.Icc a b) := isClosed_Icc
      have h2 : ContinuousOn (fun t => ‖st (γ t) - st (γ a)‖ - (F t + ε * (t - a))) (Set.Icc a b) :=
        ((hcont_stγ.sub continuousOn_const).norm).sub
          (hcont_F.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
      have h3 : S = Set.Icc a b ∩ (fun t => ‖st (γ t) - st (γ a)‖ - (F t + ε * (t - a))) ⁻¹' Set.Iic 0 := by
        ext t
        simp [S, P, sub_nonpos]
      rw [h3]
      exact h2.preimage_isClosed_of_isClosed h1 isClosed_Iic
    have hcS : c ∈ S := hS_closed.csSup_mem ⟨a, hSa⟩ hS_bdd
    have hcb_eq : c = b := by
      by_contra hne
      have hclt : c < b := lt_of_le_of_ne hcb hne
      have h1 := hbound c ⟨hca, hclt⟩ (ε / 2) (half_pos hε)
      have h2 : ∀ᶠ s in 𝓝[>] c, (f c - ε / 2) * (s - c) ≤ F s - F c := by
        have hcont_c : ContinuousWithinAt f (Set.Icc a b) c := hf_cont.continuousWithinAt ⟨hca, hcb⟩
        have hf_near : ∀ᶠ t in 𝓝[Set.Icc a b] c, f c - ε / 2 < f t :=
          hcont_c.tendsto (Ioi_mem_nhds (sub_lt_self (f c) (half_pos hε)))
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hf_near
        obtain ⟨δ, hδ, hδ_prop⟩ := hf_near
        filter_upwards [Ioo_mem_nhdsGT (lt_min hclt (lt_add_of_pos_right c hδ))] with s hs
        have hsc : c < s := hs.1
        have hsb : s < b := hs.2.trans_le (min_le_left _ _)
        have hsδ : s < c + δ := hs.2.trans_le (min_le_right _ _)
        have hF_diff : F s - F c = ∫ t in c..s, f t := by
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable_of_Icc (μ := volume) hab |>.mono_set (Set.uIcc_subset_uIcc
              (by rw [Set.uIcc_of_le hab]; exact ⟨le_rfl, hab⟩)
              (by rw [Set.uIcc_of_le hab]; exact ⟨hca, hcb⟩)))
            (hf_cont.intervalIntegrable_of_Icc (μ := volume) hab |>.mono_set (Set.uIcc_subset_uIcc
              (by rw [Set.uIcc_of_le hab]; exact ⟨hca, hcb⟩)
              (by rw [Set.uIcc_of_le hab]; exact ⟨hca.trans hsc.le, hsb.le⟩)))
          dsimp only [F]
          linarith
        rw [hF_diff]
        have hint_cs : IntervalIntegrable f volume c s :=
          (hf_cont.mono fun t ht => ⟨hca.trans ht.1, ht.2.trans hsb.le⟩).intervalIntegrable_of_Icc hsc.le
        have hmono := intervalIntegral.integral_mono_on hsc.le intervalIntegrable_const hint_cs
          (fun t ht => by
            have ht_Icc : t ∈ Set.Icc a b := ⟨hca.trans ht.1, ht.2.trans hsb.le⟩
            have ht_ball : dist t c < δ := by
              rw [Real.dist_eq, _root_.abs_of_nonneg (sub_nonneg.mpr ht.1)]
              linarith [ht.2]
            exact (hδ_prop ht_ball ht_Icc).le)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        linarith
      have h3 : ∀ᶠ s in 𝓝[>] c, s ∈ Set.Icc a b := by
        filter_upwards [Ioo_mem_nhdsGT hclt] with s hs using ⟨hca.trans hs.1.le, hs.2.le⟩
      obtain ⟨s, hs1, hs2, hs3, hsc⟩ :=
        (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
      have hsS : s ∈ S := by
        refine ⟨hs3, ?_⟩
        have htri : ‖st (γ s) - st (γ a)‖ ≤ ‖st (γ s) - st (γ c)‖ + ‖st (γ c) - st (γ a)‖ := by
          simpa using norm_add_le (st (γ s) - st (γ c)) (st (γ c) - st (γ a))
        have hcP : ‖st (γ c) - st (γ a)‖ ≤ F c + ε * (c - a) := hcS.2
        linarith
      exact not_lt.mpr (le_csSup hS_bdd hsS) hsc
    rw [← hcb_eq]
    exact hcS.2
  have hFb : F b = 2 * ∫ t in a..b, ‖deriv γ t‖ / (1 + ‖γ t‖ ^ 2) := by
    simp only [F, f, intervalIntegral.integral_const_mul]
  rw [← hFb]
  by_contra hlt
  push_neg at hlt
  rcases eq_or_lt_of_le hab with rfl | hlt_ab
  · simp [F] at hlt
  · have hpos : 0 < b - a := sub_pos.mpr hlt_ab
    have hnum : 0 < ‖st (γ b) - st (γ a)‖ - F b := sub_pos.mpr hlt
    have hε : 0 < (‖st (γ b) - st (γ a)‖ - F b) / (2 * (b - a)) := by positivity
    have h := hle_eps _ hε
    have hcalc : (‖st (γ b) - st (γ a)‖ - F b) / (2 * (b - a)) * (b - a) =
        (‖st (γ b) - st (γ a)‖ - F b) / 2 := by
      field_simp [hpos.ne']
      ring
    linarith

/-! ### Section 2: Spherical area bound and Courant–Lebesgue circle selection -/

/-- Lebesgue measure on `ℂ` corresponds to product Lebesgue measure on `ℝ × ℝ` via `equivRealProdCLM`. -/
private lemma volume_preserving_equivRealProdCLM :
    MeasurePreserving Complex.equivRealProdCLM volume volume := by
  have h1 := Complex.orthonormalBasisOneI.repr.measurePreserving
  have h2 := EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  have h3 := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have h4 := h3.comp (h2.comp h1)
  have heq : (⇑(MeasurableEquiv.finTwoArrow (α := ℝ)) ∘
      ⇑(EuclideanSpace.measurableEquiv (Fin 2)) ∘
      ⇑Complex.orthonormalBasisOneI.repr : ℂ → ℝ × ℝ) =
      Complex.equivRealProdCLM := by
    ext z <;> rfl
  rwa [heq] at h4

/-- Total spherical area of `ℂ` is at most `π^2` (via concentric annuli and telescoping). -/
lemma lintegral_spherical_area_le :
    (∫⁻ z : ℂ, ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2)) ≤ ENNReal.ofReal (Real.pi ^ 2) := by
  have hball : ∀ r : ℝ, 0 ≤ r →
      volume (Metric.ball (0 : ℂ) r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
    intro r hr
    rw [Complex.volume_ball, ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_pow hr]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  let A : ℕ → Set ℂ := fun k => Metric.ball (0 : ℂ) (k + 1 : ℝ) \ Metric.ball (0 : ℂ) (k : ℝ)
  have hcover : (Set.univ : Set ℂ) = ⋃ k : ℕ, A k := by
    ext z
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff, A, Set.mem_diff, mem_ball_zero_iff, not_lt]
    refine ⟨Nat.floor ‖z‖, ?_, Nat.floor_le (norm_nonneg z)⟩
    exact Nat.lt_floor_add_one ‖z‖
  have hvolA : ∀ k : ℕ, volume (A k) = ENNReal.ofReal ((2 * (k : ℝ) + 1) * Real.pi) := by
    intro k
    have hsub : Metric.ball (0 : ℂ) (k : ℝ) ⊆ Metric.ball (0 : ℂ) (k + 1 : ℝ) :=
      Metric.ball_subset_ball (by linarith)
    have hfin : volume (Metric.ball (0 : ℂ) (k : ℝ)) ≠ ⊤ := by
      rw [hball k (Nat.cast_nonneg k)]
      exact ENNReal.ofReal_ne_top
    rw [measure_diff hsub measurableSet_ball.nullMeasurableSet hfin,
      hball (k + 1 : ℝ) (by positivity), hball (k : ℝ) (Nat.cast_nonneg k),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    ring
  have hterm : ∀ k : ℕ,
      (∫⁻ z in A k, ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2)) ≤
        ENNReal.ofReal (3 * Real.pi * (1 / (1 + (k : ℝ) ^ 2) - 1 / (1 + ((k + 1 : ℕ) : ℝ) ^ 2))) := by
    intro k
    have hbd : ∀ z ∈ A k,
        ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2) ≤ ENNReal.ofReal (1 / (1 + (k : ℝ) ^ 2) ^ 2) := by
      intro z hz
      have hkz : (k : ℝ) ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hz.2)
      refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
      exact pow_le_pow_left₀ (by positivity) (add_le_add_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hkz 2) 1) 2
    calc (∫⁻ z in A k, ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2))
        ≤ ∫⁻ _ in A k, ENNReal.ofReal (1 / (1 + (k : ℝ) ^ 2) ^ 2) :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hbd
      _ = ENNReal.ofReal (1 / (1 + (k : ℝ) ^ 2) ^ 2) * volume (A k) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal ((2 * (k : ℝ) + 1) / (1 + (k : ℝ) ^ 2) ^ 2 * Real.pi) := by
          rw [hvolA k, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (3 * Real.pi * (1 / (1 + (k : ℝ) ^ 2) - 1 / (1 + ((k + 1 : ℕ) : ℝ) ^ 2))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hd1 : (0 : ℝ) < 1 + (k : ℝ) ^ 2 := by positivity
          have hd2 : (0 : ℝ) < 1 + ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
          have hdiff : 1 / (1 + (k : ℝ) ^ 2) - 1 / (1 + ((k + 1 : ℕ) : ℝ) ^ 2) =
              (2 * (k : ℝ) + 1) / ((1 + (k : ℝ) ^ 2) * (1 + ((k + 1 : ℕ) : ℝ) ^ 2)) := by
            push_cast
            field_simp [hd1.ne', hd2.ne']
            ring
          rw [hdiff]
          have hcmp : 1 + ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 3 * (1 + (k : ℝ) ^ 2) := by
            push_cast
            nlinarith [sq_nonneg ((k : ℝ) - 1)]
          have hfrac : (2 * (k : ℝ) + 1) / (1 + (k : ℝ) ^ 2) ^ 2 ≤
              3 * ((2 * (k : ℝ) + 1) / ((1 + (k : ℝ) ^ 2) * (1 + ((k + 1 : ℕ) : ℝ) ^ 2))) := by
            rw [div_le_iff₀ (pow_pos hd1 2)]
            have hmul : 3 * ((2 * (k : ℝ) + 1) / ((1 + (k : ℝ) ^ 2) * (1 + ((k + 1 : ℕ) : ℝ) ^ 2))) *
                (1 + (k : ℝ) ^ 2) ^ 2 =
                (2 * (k : ℝ) + 1) * (3 * (1 + (k : ℝ) ^ 2) / (1 + ((k + 1 : ℕ) : ℝ) ^ 2)) := by
              field_simp [hd1.ne', hd2.ne']
              ring
            rw [hmul]
            exact le_mul_of_one_le_right (by positivity) ((one_le_div hd2).mpr hcmp)
          nlinarith [Real.pi_pos]
  calc (∫⁻ z : ℂ, ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2))
      = ∫⁻ z in (⋃ k : ℕ, A k), ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2) := by
        rw [← hcover, Measure.restrict_univ]
    _ ≤ ∑' k : ℕ, ∫⁻ z in A k, ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2) :=
        lintegral_iUnion_le A _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal
          (3 * Real.pi * (1 / (1 + (k : ℝ) ^ 2) - 1 / (1 + ((k + 1 : ℕ) : ℝ) ^ 2))) :=
        ENNReal.tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal (Real.pi ^ 2) := by
        rw [ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        set N := s.sup id + 1
        have hsN : s ⊆ Finset.range N := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
        have hnn : ∀ k : ℕ, 0 ≤ 3 * Real.pi * (1 / (1 + (k : ℝ) ^ 2) - 1 / (1 + ((k + 1 : ℕ) : ℝ) ^ 2)) := by
          intro k
          refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
          refine one_div_le_one_div_of_le (by positivity) ?_
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        calc ∑ k ∈ s, ENNReal.ofReal
              (3 * Real.pi * (1 / (1 + (k : ℝ) ^ 2) - 1 / (1 + ((k + 1 : ℕ) : ℝ) ^ 2)))
            ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal
              (3 * Real.pi * (1 / (1 + (k : ℝ) ^ 2) - 1 / (1 + ((k + 1 : ℕ) : ℝ) ^ 2))) :=
              Finset.sum_le_sum_of_subset hsN
          _ = ENNReal.ofReal (∑ k ∈ Finset.range N,
              3 * Real.pi * (1 / (1 + (k : ℝ) ^ 2) - 1 / (1 + ((k + 1 : ℕ) : ℝ) ^ 2))) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
          _ ≤ ENNReal.ofReal (Real.pi ^ 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [← Finset.mul_sum]
              have htele : ∑ k ∈ Finset.range N,
                  (1 / (1 + (k : ℝ) ^ 2) - 1 / (1 + ((k + 1 : ℕ) : ℝ) ^ 2)) =
                  1 / (1 + (0 : ℝ) ^ 2) - 1 / (1 + (N : ℝ) ^ 2) := by
                induction N with
                | zero => simp
                | succ m ih =>
                  rw [Finset.sum_range_succ, ih]
                  ring
              rw [htele]
              have h1 : 1 / (1 + (0 : ℝ) ^ 2) - 1 / (1 + (N : ℝ) ^ 2) ≤ 1 := by
                have : (0 : ℝ) < 1 / (1 + (N : ℝ) ^ 2) := by positivity
                linarith
              have hpi3 : (3 : ℝ) ≤ Real.pi := by
                have hpos : (0 : ℝ) < Real.pi / 6 := by positivity
                obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hpos
                  Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
                have h1 : Real.sin (Real.pi / 6) - Real.sin 0 = Real.cos c * (Real.pi / 6 - 0) := by
                  rw [hc, div_mul_cancel₀ _ (by linarith)]
                rw [Real.sin_pi_div_six, Real.sin_zero, sub_zero, sub_zero] at h1
                have hcos : Real.cos c ≤ 1 := Real.cos_le_one c
                nlinarith
              nlinarith [Real.pi_pos]

/-- Spherical area of the image of an open set under an injective holomorphic map is at most `π^2`. -/
lemma lintegral_spherical_pullback_le {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : Set.InjOn h U) :
    (∫⁻ w in U, ENNReal.ofReal ((‖deriv h w‖ / (1 + ‖h w‖ ^ 2)) ^ 2)) ≤
      ENNReal.ofReal (Real.pi ^ 2) := by
  have hd : ∀ w ∈ U, HasDerivAt h (deriv h w) w := fun w hw =>
    (hh.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  have hdet : ∀ d : ℂ,
      (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ).det = ‖d‖ ^ 2 := by
    intro d
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
      Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU.measurableSet
    (f := h)
    (f' := fun w => ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv h w)).restrictScalars ℝ)
    (fun w hw => ((hd w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    hinj (fun z => ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2))
  have hLHS : (∫⁻ w in U, ENNReal.ofReal ((‖deriv h w‖ / (1 + ‖h w‖ ^ 2)) ^ 2)) =
      ∫⁻ z in h '' U, ENNReal.ofReal (1 / (1 + ‖z‖ ^ 2) ^ 2) := by
    rw [hchg]
    refine setLIntegral_congr_fun hU.measurableSet (Eventually.of_forall fun w _ => ?_)
    rw [hdet, _root_.abs_of_nonneg (sq_nonneg ‖deriv h w‖), ← ENNReal.ofReal_mul (sq_nonneg ‖deriv h w‖)]
    congr 1
    field_simp [(one_add_norm_sq_pos (h w)).ne']
  rw [hLHS]
  exact (setLIntegral_le_lintegral _ _).trans lintegral_spherical_area_le

/-- Courant–Lebesgue lemma on an annulus `{r₁ < ‖w‖ ∧ ‖w‖ < r₂}`:
for any injective holomorphic map `h`, there exists a radius `ρ ∈ (r₁, r₂)` whose image circle has
chordal diameter at most `4 * √(π^3 / log(r₂ / r₁))`. -/
theorem exists_small_circle_of_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂})
    (hinj : Set.InjOn h {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂}) :
    ∃ ρ ∈ Set.Ioo r₁ r₂, ∀ θ₁ θ₂ : ℝ,
      ‖st (h ((ρ : ℂ) * Complex.exp (θ₁ * Complex.I))) -
        st (h ((ρ : ℂ) * Complex.exp (θ₂ * Complex.I)))‖ ≤
        4 * Real.sqrt (Real.pi ^ 3 / Real.log (r₂ / r₁)) := by
  set A : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} with hA
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have harea := lintegral_spherical_pullback_le hAo hh hinj
  -- Polar map `Φ (r, θ) = r * exp (θ * I)` on `R := (r₁, r₂) × (0, 2π)` and its complex form `Φc : ℂ → ℂ`
  set R : Set (ℝ × ℝ) := Set.Ioo r₁ r₂ ×ˢ Set.Ioo 0 (2 * Real.pi) with hR
  have hRo : IsOpen R := isOpen_Ioo.prod isOpen_Ioo
  let Φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  let Φc : ℂ → ℂ := fun z => (z.re : ℂ) * Complex.exp ((z.im : ℂ) * Complex.I)
  set Rc : Set ℂ := Complex.equivRealProdCLM.symm '' R with hRc
  have hRco : IsOpen Rc := Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap R hRo
  have hΦ_maps : Set.MapsTo Φ R A := by
    intro p hp
    have hr_pos : 0 < p.1 := hr₁.trans hp.1.1
    have hnorm : ‖Φ p‖ = p.1 := by
      simp [Φ, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr_pos]
    exact ⟨hnorm.symm ▸ hp.1.1, hnorm.symm ▸ hp.1.2⟩
  have hΦ_inj : Set.InjOn Φ R := by
    intro p hp q hq hpq
    have hrp : 0 < p.1 := hr₁.trans hp.1.1
    have hrq : 0 < q.1 := hr₁.trans hq.1.1
    have h1 : p.1 = q.1 := by
      have hn := congrArg norm hpq
      simpa [Φ, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hrp, abs_of_pos hrq]
        using hn
    have h2 : Complex.exp ((p.2 : ℂ) * Complex.I) = Complex.exp ((q.2 : ℂ) * Complex.I) := by
      have hp0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrp.ne'
      exact mul_left_cancel₀ hp0 (by simpa [Φ, h1] using hpq)
    rw [Complex.exp_eq_exp_iff_exists_int] at h2
    obtain ⟨k, hk⟩ := h2
    have hk_real : p.2 = q.2 + k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simpa [mul_assoc] using this
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hkneg | hkpos
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
        nlinarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2, Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
        nlinarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2, Real.pi_pos]
    exact Prod.ext h1 (by simp [hk_real, hk0])
  -- Compute real derivative and Jacobian determinant of `Φc : ℂ → ℂ` on `Rc`
  let dΦc : ℂ → (ℂ →L[ℝ] ℂ) := fun z =>
    Complex.reCLM.smulRight (Complex.exp ((z.im : ℂ) * Complex.I)) +
    Complex.imCLM.smulRight ((z.re : ℂ) * (Complex.exp ((z.im : ℂ) * Complex.I) * Complex.I))
  have hdΦc : ∀ z ∈ Rc, HasFDerivWithinAt Φc (dΦc z) Rc z := by
    intro z _
    have hre : HasFDerivAt (fun w : ℂ => (w.re : ℂ)) (Complex.ofRealCLM.comp Complex.reCLM) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun w : ℂ => (w.im : ℂ) * Complex.I)
        (Complex.imCLM.smulRight Complex.I) z := by
      have hEq : (fun w : ℂ => (w.im : ℂ) * Complex.I) = ⇑(Complex.imCLM.smulRight Complex.I) := by
        ext w; simp [Complex.real_smul]
      rw [hEq]
      exact (Complex.imCLM.smulRight Complex.I).hasFDerivAt
    have hexp := HasFDerivAt.comp z
      ((Complex.hasDerivAt_exp ((z.im : ℂ) * Complex.I)).hasFDerivAt.restrictScalars ℝ) him
    refine (hre.mul hexp).hasFDerivWithinAt.congr_fderiv ?_
    ext w
    simp [dΦc]
    ring
  have hdetΦc : ∀ z : ℂ, (dΦc z).det = z.re := by
    intro z
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (dΦc z) 0 0 = Real.cos z.im := by
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, dΦc,
        Complex.exp_ofReal_mul_I_re]
    have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (dΦc z) 1 0 = Real.sin z.im := by
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, dΦc,
        Complex.exp_ofReal_mul_I_im]
    have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (dΦc z) 0 1 = -z.re * Real.sin z.im := by
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, dΦc,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (dΦc z) 1 1 = z.re * Real.cos z.im := by
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, dΦc,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [h00, h10, h01, h11]
    have hcs := Real.cos_sq_add_sin_sq z.im
    have hfac : Real.cos z.im * (z.re * Real.cos z.im) - -z.re * Real.sin z.im * Real.sin z.im =
        z.re * (Real.cos z.im ^ 2 + Real.sin z.im ^ 2) := by ring
    rw [hfac, hcs, mul_one]
  let g : ℂ → ℝ := fun w => (‖deriv h w‖ / (1 + ‖h w‖ ^ 2)) ^ 2
  have hpol_le : (∫⁻ p in R, ENNReal.ofReal p.1 * ENNReal.ofReal (g (Φ p))) ≤
      ENNReal.ofReal (Real.pi ^ 2) := by
    have hΦc_inj : Set.InjOn Φc Rc := by
      rintro z₁ ⟨p₁, hp₁, rfl⟩ z₂ ⟨p₂, hp₂, rfl⟩ heq
      have hp : p₁ = p₂ := hΦ_inj hp₁ hp₂ (by simpa [Φc, Φ] using heq)
      rw [hp]
    have hΦc_maps : Φc '' Rc ⊆ A := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      simpa [Φc, Φ] using hΦ_maps hp
    have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hRco.measurableSet
      hdΦc hΦc_inj (fun w => ENNReal.ofReal (g w))
    have hpres := volume_preserving_equivRealProdCLM
    have htrans : (∫⁻ p in R, ENNReal.ofReal p.1 * ENNReal.ofReal (g (Φ p))) =
        ∫⁻ z in Rc, ENNReal.ofReal z.re * ENNReal.ofReal (g (Φc z)) := by
      have hpre : Complex.equivRealProdCLM ⁻¹' R = Rc := by
        ext z
        constructor
        · intro hz
          exact ⟨(z.re, z.im), hz, Complex.equivRealProdCLM.symm_apply_apply z⟩
        · rintro ⟨p, hp, rfl⟩
          simpa using hp
      rw [← hpres.setLIntegral_comp_preimage_emb Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding,
        hpre]
      rfl
    have hLHS : (∫⁻ z in Rc, ENNReal.ofReal z.re * ENNReal.ofReal (g (Φc z))) =
        ∫⁻ w in Φc '' Rc, ENNReal.ofReal (g w) := by
      rw [hchg]
      refine setLIntegral_congr_fun hRco.measurableSet (Eventually.of_forall fun z hz => ?_)
      obtain ⟨p, hp, rfl⟩ := hz
      have hre_pos : 0 < (Complex.equivRealProdCLM.symm p).re := by
        simpa using hr₁.trans hp.1.1
      rw [hdetΦc, _root_.abs_of_pos hre_pos]
    rw [htrans, hLHS]
    exact (lintegral_mono_set hΦc_maps).trans harea
  -- Apply Tonelli on `R = Ioo r₁ r₂ × Ioo 0 (2π)`
  have htonelli : (∫⁻ r in Set.Ioo r₁ r₂,
      ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal r * ENNReal.ofReal (g (Φ (r, θ)))) ≤
      ENNReal.ofReal (Real.pi ^ 2) := by
    have hcont_h : ContinuousOn h A := hh.continuousOn
    have hcont_dh : ContinuousOn (deriv h) A := (hh.contDiffOn hAo).continuousOn_deriv_of_isOpen hAo le_rfl
    have hcont_g : ContinuousOn g A :=
      ((hcont_dh.norm).div (continuousOn_const.add (hcont_h.norm.pow 2))
        fun w _ => (one_add_norm_sq_pos (h w)).ne').pow 2
    have hcont_Φ : Continuous Φ :=
      Complex.continuous_ofReal.comp continuous_fst |>.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hcont_real : ContinuousOn (fun p : ℝ × ℝ => p.1 * g (Φ p)) R :=
      continuous_fst.continuousOn.mul (hcont_g.comp hcont_Φ.continuousOn hΦ_maps)
    have hprod_eq : (volume.restrict (Set.Ioo r₁ r₂)).prod (volume.restrict (Set.Ioo 0 (2 * Real.pi))) =
        (volume : Measure (ℝ × ℝ)).restrict R := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, hR]
    have hae : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * g (Φ p)))
        ((volume.restrict (Set.Ioo r₁ r₂)).prod (volume.restrict (Set.Ioo 0 (2 * Real.pi)))) := by
      rw [hprod_eq]
      exact (ENNReal.continuous_ofReal.comp_continuousOn hcont_real).aemeasurable hRo.measurableSet
    have h1 : (∫⁻ r in Set.Ioo r₁ r₂,
        ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal r * ENNReal.ofReal (g (Φ (r, θ)))) =
        ∫⁻ r in Set.Ioo r₁ r₂,
          ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (r * g (Φ (r, θ))) := by
      refine setLIntegral_congr_fun measurableSet_Ioo (Eventually.of_forall fun r hr => ?_)
      refine setLIntegral_congr_fun measurableSet_Ioo (Eventually.of_forall fun θ _ => ?_)
      rw [ENNReal.ofReal_mul (hr₁.trans hr.1).le]
    rw [h1, ← MeasureTheory.lintegral_prod _ hae, hprod_eq]
    have h2 : (∫⁻ p in R, ENNReal.ofReal (p.1 * g (Φ p))) =
        ∫⁻ p in R, ENNReal.ofReal p.1 * ENNReal.ofReal (g (Φ p)) := by
      refine setLIntegral_congr_fun hRo.measurableSet (Eventually.of_forall fun p hp => ?_)
      rw [ENNReal.ofReal_mul (hr₁.trans hp.1.1).le]
    rw [h2]
    exact hpol_le
  -- There must exist `ρ ∈ (r₁, r₂)` with `∫_0^{2π} ρ * g(Φ(ρ, θ)) dθ ≤ M / ρ` where `M = 2 π^2 / log(r₂ / r₁)`
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  set M : ℝ := 2 * Real.pi ^ 2 / Real.log (r₂ / r₁) with hM
  have hM_pos : 0 < M := div_pos (by positivity) hlog_pos
  have hex : ∃ ρ ∈ Set.Ioo r₁ r₂,
      (∫⁻ θ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal ρ * ENNReal.ofReal (g (Φ (ρ, θ)))) ≤
        ENNReal.ofReal (M / ρ) := by
    by_contra hno
    push_neg at hno
    have hlt_int : (∫⁻ r in Set.Ioo r₁ r₂, ENNReal.ofReal (M / r)) ≤
        ∫⁻ r in Set.Ioo r₁ r₂,
          ∫⁻ θ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal r * ENNReal.ofReal (g (Φ (r, θ))) :=
      lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => (hno r hr).le)
    have hint_inv : IntervalIntegrable (fun r : ℝ => M / r) volume r₁ r₂ := by
      refine ContinuousOn.intervalIntegrable_of_Icc hr₁₂.le ?_
      exact continuousOn_const.div continuousOn_id fun r hr => (hr₁.trans_le hr.1).ne'
    have hval : (∫⁻ r in Set.Ioo r₁ r₂, ENNReal.ofReal (M / r)) = ENNReal.ofReal (2 * Real.pi ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hr₁₂.le).mp hint_inv)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
          div_nonneg hM_pos.le (hr₁.trans hr.1).le)]
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr₁₂.le,
        intervalIntegral.integral_congr (fun r _ => div_eq_mul_inv M r),
        intervalIntegral.integral_const_mul,
        integral_inv_of_pos hr₁ (hr₁.trans hr₁₂)]
      simp [hM, div_mul_cancel₀ _ hlog_pos.ne']
    have hcontra : ENNReal.ofReal (2 * Real.pi ^ 2) ≤ ENNReal.ofReal (Real.pi ^ 2) :=
      hval ▸ hlt_int.trans htonelli
    have hcontra_real : 2 * Real.pi ^ 2 ≤ Real.pi ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (sq_nonneg Real.pi)).mp hcontra
    nlinarith [sq_pos_of_pos Real.pi_pos]
  obtain ⟨ρ, hρ, hρ_bound⟩ := hex
  have hρ_pos : 0 < ρ := hr₁.trans hρ.1
  refine ⟨ρ, hρ, ?_⟩
  -- For any `θ₁, θ₂`, reduce to `0 ≤ a ≤ b ≤ 2π` by `2π`-periodicity of `θ ↦ exp(θ * I)`.
  let γ : ℝ → ℂ := fun θ => h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hγ_per : ∀ θ : ℝ, γ (θ + 2 * Real.pi) = γ θ := fun θ => by
    simp only [γ]
    congr 2
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hexp : Complex.exp (2 * Real.pi * Complex.I) = 1 := Complex.exp_two_pi_mul_I
    rw [hexp, mul_one]
  have hγ_per_int : ∀ (k : ℤ) (θ : ℝ), γ (θ + k * (2 * Real.pi)) = γ θ := fun k θ => by
    simp only [γ]
    congr 2
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have hexp : Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hmul : ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hmul, hexp, mul_one]
  -- Derivative of `γ` everywhere on `ℝ`
  have hγ_mem : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ A := fun θ => by
    have hnorm : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
      simp [norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ_pos]
    exact ⟨hnorm.symm ▸ hρ.1, hnorm.symm ▸ hρ.2⟩
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ
      (deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        ((ρ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I))) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ :=
      (Complex.hasDerivAt_exp _).comp θ h1
    have h3 : HasDerivAt (fun t : ℝ => (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
        ((ρ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ :=
      h2.const_mul (ρ : ℂ)
    have h4 : HasDerivAt h (deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      (hh.differentiableAt (hAo.mem_nhds (hγ_mem θ))).hasDerivAt
    exact h4.comp θ h3
  have hγ_deriv_norm : ∀ θ : ℝ,
      ‖deriv γ θ‖ = ρ * ‖deriv h (Φ (ρ, θ))‖ := fun θ => by
    rw [(hγ_deriv θ).deriv]
    simp only [Φ, norm_mul, Complex.norm_real, Real.norm_eq_abs, _root_.abs_of_pos hρ_pos,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
    ring
  -- Continuity of the integrand `u θ = ‖deriv γ θ‖ / (1 + ‖γ θ‖^2)`
  let u : ℝ → ℝ := fun θ => ‖deriv γ θ‖ / (1 + ‖γ θ‖ ^ 2)
  have hu_nonneg : ∀ θ, 0 ≤ u θ := fun θ => div_nonneg (norm_nonneg _) (one_add_norm_sq_pos _).le
  have hu_sq : ∀ θ, (u θ) ^ 2 = ρ ^ 2 * g (Φ (ρ, θ)) := fun θ => by
    simp only [u, g, hγ_deriv_norm, γ, Φ]
    ring
  have hu_cont : Continuous u := by
    have hcont_h : ContinuousOn h A := hh.continuousOn
    have hcont_dh : ContinuousOn (deriv h) A := (hh.contDiffOn hAo).continuousOn_deriv_of_isOpen hAo le_rfl
    have hΦρ : Continuous (fun θ : ℝ => Φ (ρ, θ)) := by
      change Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      exact continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
    have h1 : Continuous (fun θ : ℝ => ρ * ‖deriv h (Φ (ρ, θ))‖) :=
      continuous_const.mul ((hcont_dh.norm).comp_continuous hΦρ hγ_mem)
    have h2 : Continuous (fun θ : ℝ => 1 + ‖γ θ‖ ^ 2) :=
      continuous_const.add (((hcont_h.norm).comp_continuous hΦρ hγ_mem).pow 2)
    have hu_eq : u = fun θ => (ρ * ‖deriv h (Φ (ρ, θ))‖) / (1 + ‖γ θ‖ ^ 2) := by
      ext θ; simp [u, hγ_deriv_norm]
    rw [hu_eq]
    exact h1.div h2 fun θ => (one_add_norm_sq_pos _).ne'
  -- Bound `∫_0^{2π} (u θ)^2 dθ ≤ M`
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hu_sq_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2) ≤ M := by
    have hint_g : IntegrableOn (fun θ : ℝ => ρ * g (Φ (ρ, θ))) (Set.Ioo 0 (2 * Real.pi)) volume := by
      have hcont_sq : Continuous (fun θ : ℝ => ρ * g (Φ (ρ, θ))) := by
        have hEq : (fun θ : ℝ => ρ * g (Φ (ρ, θ))) = fun θ => (u θ) ^ 2 / ρ := by
          ext θ; rw [hu_sq]; field_simp [hρ_pos.ne']; ring
        rw [hEq]
        exact (hu_cont.pow 2).div_const ρ
      exact hcont_sq.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hlin : (∫⁻ θ in Set.Ioo 0 (2 * Real.pi), ENNReal.ofReal (ρ * g (Φ (ρ, θ)))) ≤
        ENNReal.ofReal (M / ρ) := by
      convert hρ_bound using 1
      refine setLIntegral_congr_fun measurableSet_Ioo (Eventually.of_forall fun θ _ => ?_)
      rw [ENNReal.ofReal_mul hρ_pos.le]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      (Eventually.of_forall fun θ => mul_nonneg hρ_pos.le (sq_nonneg _))] at hlin
    have hreal : (∫ θ in Set.Ioo 0 (2 * Real.pi), ρ * g (Φ (ρ, θ))) ≤ M / ρ :=
      (ENNReal.ofReal_le_ofReal_iff (div_nonneg hM_pos.le hρ_pos.le)).mp hlin
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h2pi_pos.le] at hreal
    have hcalc : (∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2) =
        ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ρ * g (Φ (ρ, θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hu_sq]; ring
    rw [hcalc]
    calc ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi), ρ * g (Φ (ρ, θ)))
        ≤ ρ * (M / ρ) := mul_le_mul_of_nonneg_left hreal hρ_pos.le
      _ = M := mul_div_cancel₀ M hρ_pos.ne'
  -- Cauchy–Schwarz: `(∫_0^{2π} u θ dθ)^2 ≤ (2π) * ∫_0^{2π} (u θ)^2 dθ ≤ 2π * M`
  have hu_int_le : (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) ≤ 2 * Real.sqrt (Real.pi ^ 3 / Real.log (r₂ / r₁)) := by
    have hcs : (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) ^ 2 ≤
        (2 * Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2) := by
      -- Standard quadratic discriminant proof of Cauchy–Schwarz on `[0, 2π]`
      have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2 * Real.pi) :=
        intervalIntegrable_const
      have hintu : IntervalIntegrable u volume 0 (2 * Real.pi) := hu_cont.intervalIntegrable _ _
      have hintu2 : IntervalIntegrable (fun θ => (u θ) ^ 2) volume 0 (2 * Real.pi) :=
        (hu_cont.pow 2).intervalIntegrable _ _
      have hquad : ∀ t : ℝ, 0 ≤ (2 * Real.pi) * t ^ 2 +
          2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) * t +
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2) := by
        intro t
        have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (t + u θ) ^ 2 :=
          intervalIntegral.integral_nonneg h2pi_pos.le fun θ _ => sq_nonneg _
        have hexp : (∫ θ in (0 : ℝ)..(2 * Real.pi), (t + u θ) ^ 2) =
            (2 * Real.pi) * t ^ 2 + 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) * t +
            (∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2) := by
          have h1 : (fun θ => (t + u θ) ^ 2) = fun θ => (t ^ 2 + (2 * t) * u θ) + (u θ) ^ 2 := by
            ext θ; ring
          rw [h1, intervalIntegral.integral_add
            (intervalIntegrable_const.add (hintu.const_mul (2 * t))) hintu2,
            intervalIntegral.integral_add intervalIntegrable_const (hintu.const_mul (2 * t)),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
          simp only [sub_zero, smul_eq_mul]
          ring
        linarith
      have hspec := hquad (-(∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) / (2 * Real.pi))
      have hcalc : (2 * Real.pi) * (-(∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) / (2 * Real.pi)) ^ 2 +
          2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) *
            (-(∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) / (2 * Real.pi)) +
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2) -
            (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) ^ 2 / (2 * Real.pi) := by
        field_simp [h2pi_pos.ne']
        ring
      rw [hcalc] at hspec
      have hle : (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) ^ 2 / (2 * Real.pi) ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (u θ) ^ 2 := by linarith
      linarith [(div_le_iff₀ h2pi_pos).mp hle]
    have hsq_le : (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ) ^ 2 ≤
        (2 * Real.sqrt (Real.pi ^ 3 / Real.log (r₂ / r₁))) ^ 2 := by
      have h1 : (2 * Real.sqrt (Real.pi ^ 3 / Real.log (r₂ / r₁))) ^ 2 = 2 * Real.pi * M := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hM]
        ring
      rw [h1]
      exact hcs.trans (mul_le_mul_of_nonneg_left hu_sq_int h2pi_pos.le)
    exact le_of_sq_le_sq hsq_le (by positivity)
  -- Finally, for arbitrary `θ₁, θ₂`, reduce to `a, b ∈ [0, 2π]` with `a ≤ b`
  intro θ₁ θ₂
  let reduce : ℝ → ℝ := fun θ => θ - (⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi)
  have hred_mem : ∀ θ, reduce θ ∈ Set.Ico 0 (2 * Real.pi) := fun θ => by
    simp only [reduce, Set.mem_Ico]
    have hfl := Int.floor_le (θ / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
    constructor
    · nlinarith [h2pi_pos, (le_div_iff₀ h2pi_pos).mp hfl]
    · have h1 := (div_lt_iff₀ h2pi_pos).mp hlt
      linarith
  have hred_eq : ∀ θ, γ (reduce θ) = γ θ := fun θ => by
    have h := hγ_per_int (⌊θ / (2 * Real.pi)⌋) (reduce θ)
    simpa [reduce, sub_add_cancel] using h.symm
  have hbound_Icc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 2 * Real.pi →
      ‖st (γ b) - st (γ a)‖ ≤ 4 * Real.sqrt (Real.pi ^ 3 / Real.log (r₂ / r₁)) := by
    intro a b ha hab hb
    have h1 := st_dist_le_integral (γ := γ) hab
      (fun t _ => (hγ_deriv t).deriv ▸ hγ_deriv t)
      hu_cont.continuousOn
    have h2 : (∫ t in a..b, u t) ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), u t := by
      have hint_all : IntervalIntegrable u volume 0 (2 * Real.pi) := hu_cont.intervalIntegrable _ _
      have h0a : 0 ≤ ∫ t in (0 : ℝ)..a, u t :=
        intervalIntegral.integral_nonneg ha fun t _ => hu_nonneg t
      have hb2 : 0 ≤ ∫ t in b..(2 * Real.pi), u t :=
        intervalIntegral.integral_nonneg hb fun t _ => hu_nonneg t
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hu_cont.intervalIntegrable (μ := volume) 0 a) (hu_cont.intervalIntegrable (μ := volume) a b)
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
        (hu_cont.intervalIntegrable (μ := volume) 0 b) (hu_cont.intervalIntegrable (μ := volume) b (2 * Real.pi))
      linarith
    calc ‖st (γ b) - st (γ a)‖
        ≤ 2 * ∫ t in a..b, u t := h1
      _ ≤ 2 * ∫ t in (0 : ℝ)..(2 * Real.pi), u t := by linarith
      _ ≤ 2 * (2 * Real.sqrt (Real.pi ^ 3 / Real.log (r₂ / r₁))) := by linarith
      _ = 4 * Real.sqrt (Real.pi ^ 3 / Real.log (r₂ / r₁)) := by ring
  change ‖st (γ θ₁) - st (γ θ₂)‖ ≤ _
  rw [← hred_eq θ₁, ← hred_eq θ₂]
  rcases le_total (reduce θ₁) (reduce θ₂) with hle | hle
  · rw [norm_sub_rev]
    exact hbound_Icc _ _ (hred_mem θ₁).1 hle (hred_mem θ₂).2.le
  · exact hbound_Icc _ _ (hred_mem θ₂).1 hle (hred_mem θ₁).2.le

/-! ### Section 3: Connectedness of `S²` minus two small balls & Open Mapping oscillation bounds -/

/-- Inverse stereographic projection from `S² \ {(0,0,1)}` to `ℂ`. -/
def stInv (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.ofReal (x 0 / (1 - x 2)) + Complex.ofReal (x 1 / (1 - x 2)) * Complex.I

lemma stInv_st (z : ℂ) : stInv (st z) = z := by
  have hden : 0 < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
  have h1m : 1 - (st z) 2 = 2 / (1 + ‖z‖ ^ 2) := by
    simp only [st, WithLp.equiv_symm_pi_apply, Fin.isValue]
    field_simp [hden.ne']
    ring
  apply Complex.ext
  · simp only [stInv, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, h1m]
    simp only [st, WithLp.equiv_symm_pi_apply, Fin.isValue]
    field_simp [hden.ne']
  · simp only [stInv, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero, h1m]
    simp only [st, WithLp.equiv_symm_pi_apply, Fin.isValue]
    field_simp [hden.ne']

lemma st_stInv {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hx2 : x 2 ≠ 1) :
    st (stInv x) = x := by
  have h1m : 1 - x 2 ≠ 0 := sub_ne_zero.mpr hx2.symm
  have hxsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hx
    dsimp only at h
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hre : (stInv x).re = x 0 / (1 - x 2) := by
    simp only [stInv, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero]
    ring
  have him : (stInv x).im = x 1 / (1 - x 2) := by
    simp only [stInv, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.ofReal_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
  have hnormsq : ‖stInv x‖ ^ 2 = (1 + x 2) / (1 - x 2) := by
    rw [norm_sq_eq_re_im, hre, him]
    field_simp [h1m]
    nlinarith [hxsq]
  have h1p : 1 + ‖stInv x‖ ^ 2 = 2 / (1 - x 2) := by
    rw [hnormsq]
    field_simp [h1m]
    ring
  ext i
  fin_cases i
  · simp only [st, WithLp.equiv_symm_pi_apply, Fin.isValue, Matrix.cons_val_zero, hre, h1p]
    field_simp [h1m]
  · simp only [st, WithLp.equiv_symm_pi_apply, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, him, h1p]
    field_simp [h1m]
  · change (‖stInv x‖ ^ 2 - 1) / (1 + ‖stInv x‖ ^ 2) = x 2
    rw [hnormsq]
    field_simp [h1m]
    ring

lemma st_z_ne_one (z : ℂ) : (st z) 2 ≠ 1 := by
  have hden : 0 < 1 + ‖z‖ ^ 2 := one_add_norm_sq_pos z
  simp only [st, WithLp.equiv_symm_pi_apply, Fin.isValue]
  intro h
  have h1 := (div_eq_iff hden.ne').mp h
  linarith

lemma continuousOn_stInv :
    ContinuousOn stInv {x : EuclideanSpace ℝ (Fin 3) | x 2 ≠ 1} := by
  have hsub : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => 1 - x 2) :=
    continuous_const.sub (EuclideanSpace.proj (2 : Fin 3)).continuous
  have h0 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => x 0 / (1 - x 2))
      {x | x 2 ≠ 1} :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.continuousOn.div hsub.continuousOn
      fun x hx => sub_ne_zero.mpr hx.symm
  have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) => x 1 / (1 - x 2))
      {x | x 2 ≠ 1} :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.continuousOn.div hsub.continuousOn
      fun x hx => sub_ne_zero.mpr hx.symm
  exact (Complex.continuous_ofReal.comp_continuousOn h0).add
    ((Complex.continuous_ofReal.comp_continuousOn h1).mul continuousOn_const)

/-- For any open `W ⊆ ℂ`, `st '' W` is open in the unit sphere `S²`. -/
lemma isOpen_st_image_in_sphere {W : Set ℂ} (hW : IsOpen W) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧
      U ∩ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 = st '' W := by
  refine ⟨{x | x 2 ≠ 1} ∩ stInv ⁻¹' W, ?_, ?_⟩
  · have hopen1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 2 ≠ 1} :=
      isOpen_ne.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact continuousOn_stInv.isOpen_inter_preimage hopen1 hW
  · ext x
    constructor
    · rintro ⟨⟨hx2, hxW⟩, hxsph⟩
      have hxnorm : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hxsph
      exact ⟨stInv x, hxW, st_stInv hxnorm hx2⟩
    · rintro ⟨z, hzW, rfl⟩
      refine ⟨⟨st_z_ne_one z, ?_⟩, ?_⟩
      · simpa [stInv_st] using hzW
      · simp [Metric.mem_sphere, st_norm]

/-- Open Mapping Theorem for injective holomorphic functions on an open set `U ⊆ ℂ`. -/
lemma isOpen_image_of_differentiableOn_injOn {U : Set ℂ} (hU : IsOpen U) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h U) (hinj : Set.InjOn h U) :
    IsOpen (h '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have hana : AnalyticAt ℂ h w := hh.analyticAt (hU.mem_nhds hw)
  rcases hana.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · exfalso
    have hmem : {z | h z = h w} ∩ U ∈ 𝓝 w := Filter.inter_mem hconst (hU.mem_nhds hw)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have hw' : w + (r / 2 : ℂ) ∈ Metric.ball w r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simp [abs_of_pos hr]
      linarith
    have ⟨heq, hw'U⟩ := hball hw'
    have hweq := hinj hw'U hw heq
    have hne : (r / 2 : ℂ) ≠ 0 := by
      exact_mod_cast (half_pos hr).ne'
    exact hne (by linear_combination hweq)
  · exact hopen (Filter.image_mem_map (hU.mem_nhds hw))

/-- Elementary 3D helper: given any two vectors in `ℝ³`, there exists a unit vector orthogonal to both. -/
private lemma exists_unit_orthogonal_two (a b : EuclideanSpace ℝ (Fin 3)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧
      @inner ℝ _ _ v a = 0 ∧ @inner ℝ _ _ v b = 0 := by
  let cross : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x y => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]
  have hinner : ∀ x y : EuclideanSpace ℝ (Fin 3),
      @inner ℝ _ _ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hcross_left : ∀ x y, @inner ℝ _ _ (cross x y) x = 0 := fun x y => by
    rw [hinner]
    simp only [cross, WithLp.equiv_symm_pi_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have hcross_right : ∀ x y, @inner ℝ _ _ (cross x y) y = 0 := fun x y => by
    rw [hinner]
    simp only [cross, WithLp.equiv_symm_pi_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    ring
  have hnorm_of_ne : ∀ w : EuclideanSpace ℝ (Fin 3), w ≠ 0 →
      @inner ℝ _ _ w a = 0 → @inner ℝ _ _ w b = 0 →
      ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧
        @inner ℝ _ _ v a = 0 ∧ @inner ℝ _ _ v b = 0 := by
    intro w hw hwa hwb
    refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    · rw [real_inner_smul_left, hwa, mul_zero]
    · rw [real_inner_smul_left, hwb, mul_zero]
  by_cases hcab : cross a b ≠ 0
  · exact hnorm_of_ne (cross a b) hcab (hcross_left a b) (hcross_right a b)
  · push_neg at hcab
    -- `cross a b = 0`, so `a` and `b` are collinear; find any nonzero `w ⊥ a` (which is also `⊥ b`)
    have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hcab
      simpa [cross] using this
    have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hcab
      simpa [cross] using this
    have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hcab
      simpa [cross] using this
    -- Pick a vector `c` not collinear with both `a` and `b` (or pick explicit orthogonal vector)
    by_cases ha : a = 0
    · -- Only need `v ⊥ b`
      let e0 : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
      let e1 : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
      by_cases h0 : cross b e0 ≠ 0
      · exact hnorm_of_ne (cross b e0) h0 (by simp [ha]) (hcross_left b e0)
      · by_cases h1 : cross b e1 ≠ 0
        · exact hnorm_of_ne (cross b e1) h1 (by simp [ha]) (hcross_left b e1)
        · push_neg at h0 h1
          have hb1 : b 1 = 0 := by
            have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h0
            simpa [cross, e0] using this
          have hb2 : b 2 = 0 := by
            have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h0
            simpa [cross, e0] using this
          have hb0 : b 0 = 0 := by
            have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h1
            simpa [cross, e1] using this
          refine ⟨e0, ?_, by simp [ha], ?_⟩
          · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
            simp [e0]
          · rw [hinner, hb0, hb1, hb2]; ring
    · -- `a ≠ 0` and `cross a b = 0`, so `b = (⟪a, b⟫ / ‖a‖^2) • a`, hence any `w ⊥ a` has `w ⊥ b`!
      have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 ≠ 0 := by
        intro h0
        apply ha
        ext i
        simp only [PiLp.zero_apply]
        fin_cases i
        · change a 0 = 0; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
        · change a 1 = 0; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
        · change a 2 = 0; nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
      have horth_b : ∀ w : EuclideanSpace ℝ (Fin 3), @inner ℝ _ _ w a = 0 → @inner ℝ _ _ w b = 0 := by
        intro w hwa
        rw [hinner] at hwa ⊢
        have hmul : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (w 0 * b 0 + w 1 * b 1 + w 2 * b 2) =
            (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * (w 0 * a 0 + w 1 * a 1 + w 2 * a 2) +
            w 0 * (a 1 * (a 1 * b 0 - a 0 * b 1) + a 2 * (a 2 * b 0 - a 0 * b 2)) +
            w 1 * (a 0 * (a 0 * b 1 - a 1 * b 0) + a 2 * (a 2 * b 1 - a 1 * b 2)) +
            w 2 * (a 0 * (a 0 * b 2 - a 2 * b 0) + a 1 * (a 1 * b 2 - a 2 * b 1)) := by ring
        have hzero : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (w 0 * b 0 + w 1 * b 1 + w 2 * b 2) = 0 := by
          rw [hmul, hwa]
          linear_combination -w 0 * a 1 * hc2 + w 0 * a 2 * hc1 + w 1 * a 0 * hc2 -
            w 1 * a 2 * hc0 - w 2 * a 0 * hc1 + w 2 * a 1 * hc0
        exact (mul_eq_zero.mp hzero).resolve_left ha_sq
      let e0 : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
      let e1 : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
      by_cases h0 : cross a e0 ≠ 0
      · exact hnorm_of_ne (cross a e0) h0 (hcross_left a e0) (horth_b _ (hcross_left a e0))
      · by_cases h1 : cross a e1 ≠ 0
        · exact hnorm_of_ne (cross a e1) h1 (hcross_left a e1) (horth_b _ (hcross_left a e1))
        · exfalso
          push_neg at h0 h1
          have ha1 : a 1 = 0 := by
            have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h0
            simpa [cross, e0] using this
          have ha2 : a 2 = 0 := by
            have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h0
            simpa [cross, e0] using this
          have ha0 : a 0 = 0 := by
            have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h1
            simpa [cross, e1] using this
          exact ha_sq (by simp [ha0, ha1, ha2])

/-- The complement in `S²` of two closed balls of radius `η < 1/4` is connected. -/
lemma sphere_compl_two_balls_isConnected {p₁ p₂ : EuclideanSpace ℝ (Fin 3)}
    (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 4) :
    IsConnected {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ η < ‖x - p₁‖ ∧ η < ‖x - p₂‖} := by
  set Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | ‖x‖ = 1 ∧ η < ‖x - p₁‖ ∧ η < ‖x - p₂‖} with hΩ
  let c : ℝ := 1 - η ^ 2 / 2
  have hc_pos : 0 < c := by dsimp only [c]; nlinarith
  have hiff : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 →
      (η < ‖x - p‖ ↔ @inner ℝ _ _ x p < c) := by
    intro x hx p hp
    have hsq : ‖x - p‖ ^ 2 = 2 - 2 * @inner ℝ _ _ x p := by
      rw [norm_sub_sq_real, hx, hp]; ring
    dsimp only [c]
    constructor
    · intro hlt
      have : η ^ 2 < ‖x - p‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (x - p)]) hlt
      linarith
    · intro hlt
      have h1 : η ^ 2 < ‖x - p‖ ^ 2 := by linarith
      nlinarith [norm_nonneg (x - p)]
  -- Pick a unit vector `v` orthogonal to both `p₁` and `p₂`
  obtain ⟨v, hv_norm, hv1, hv2⟩ := exists_unit_orthogonal_two p₁ p₂
  -- Pick a unit vector `u` orthogonal to `v` and `p₁` with `⟪u, p₂⟫ ≤ 0`
  have hex_u : ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
      @inner ℝ _ _ u v = 0 ∧ @inner ℝ _ _ u p₁ = 0 ∧ @inner ℝ _ _ u p₂ ≤ 0 := by
    obtain ⟨u0, hu0_norm, hu0v, hu01⟩ := exists_unit_orthogonal_two v p₁
    rcases le_total (@inner ℝ _ _ u0 p₂) 0 with hle | hge
    · exact ⟨u0, hu0_norm, hu0v, hu01, hle⟩
    · exact ⟨-u0, by simpa using hu0_norm, by rw [inner_neg_left, hu0v, neg_zero],
        by rw [inner_neg_left, hu01, neg_zero], by rw [inner_neg_left]; linarith⟩
  obtain ⟨u, hu_norm, huv, hu1, hu2⟩ := hex_u
  -- Helper: geodesic arc `t ↦ normalize((1-t)a + t b)` stays in `Ω` whenever `a, b ∈ Ω`, `⟪a, b⟫ ≥ 0`,
  -- and `⟪b, p₁⟫ ≤ 0 ∧ ⟪b, p₂⟫ ≤ 0`.
  have hjoin : ∀ a b : EuclideanSpace ℝ (Fin 3), a ∈ Ω → b ∈ Ω →
      0 ≤ @inner ℝ _ _ a b → @inner ℝ _ _ b p₁ ≤ 0 → @inner ℝ _ _ b p₂ ≤ 0 →
      JoinedIn Ω a b := by
    intro a b ha hb hab hb1 hb2
    let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (1 - t) • a + t • b
    have hf_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖f t‖ ∧ 1 - t ≤ ‖f t‖ := by
      intro t ht
      have hsq : ‖f t‖ ^ 2 = (1 - t) ^ 2 + t ^ 2 + 2 * (1 - t) * t * @inner ℝ _ _ a b := by
        simp only [f]
        rw [norm_add_sq_real, norm_smul, norm_smul, ha.1, hb.1, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_one, mul_one, _root_.sq_abs, _root_.sq_abs, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        ring
      have hge1 : (1 - t) ^ 2 + t ^ 2 ≤ ‖f t‖ ^ 2 := by
        have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have h2 : 0 ≤ t := ht.1
        have hnn : 0 ≤ 2 * (1 - t) * t * @inner ℝ _ _ a b := by positivity
        linarith
      have hpos : 0 < ‖f t‖ := by
        have : 0 < (1 - t) ^ 2 + t ^ 2 := by nlinarith
        nlinarith [norm_nonneg (f t)]
      refine ⟨hpos, ?_⟩
      have h1 : (1 - t) ^ 2 ≤ ‖f t‖ ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith [norm_nonneg (f t), sub_nonneg.mpr ht.2]
    let γ : Path a b :=
      { toFun := fun t => (‖f (t : ℝ)‖⁻¹) • f (t : ℝ)
        continuous_toFun := by
          have hf_cont : Continuous (fun t : unitInterval => f (t : ℝ)) :=
            ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)
          exact (hf_cont.norm.inv₀ fun t => (hf_norm t t.2).1.ne').smul hf_cont
        source' := by simp [f, ha.1]
        target' := by simp [f, hb.1] }
    refine ⟨γ, fun t => ?_⟩
    have hnt := hf_norm t t.2
    have hnorm1 : ‖γ t‖ = 1 := by
      simp only [γ, Path.coe_mk_mk, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hnt.1.ne'
    have hbound : ∀ p : EuclideanSpace ℝ (Fin 3), ‖p‖ = 1 →
        @inner ℝ _ _ a p < c → @inner ℝ _ _ b p ≤ 0 → η < ‖γ t - p‖ := by
      intro p hp hap hbp
      rw [hiff (γ t) hnorm1 p hp]
      have hinner : @inner ℝ _ _ (γ t) p =
          ((1 - (t : ℝ)) * @inner ℝ _ _ a p + (t : ℝ) * @inner ℝ _ _ b p) / ‖f (t : ℝ)‖ := by
        simp only [γ, Path.coe_mk_mk, f, real_inner_smul_left, inner_add_left, div_eq_inv_mul]
      rw [hinner, div_lt_iff₀ hnt.1]
      have htb : (t : ℝ) * @inner ℝ _ _ b p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2.1 hbp
      by_cases hneg : @inner ℝ _ _ a p ≤ 0
      · have h1 : (1 - (t : ℝ)) * @inner ℝ _ _ a p ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.2.2) hneg
        nlinarith [hc_pos, hnt.1]
      · push_neg at hneg
        by_cases ht1 : (t : ℝ) = 1
        · rw [ht1, sub_self, zero_mul, zero_add]
          rw [ht1] at hnt
          nlinarith [hc_pos, hnt.1, hbp]
        · have hpos1 : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht1)
          have h2 : (1 - (t : ℝ)) * @inner ℝ _ _ a p < (1 - (t : ℝ)) * c :=
            mul_lt_mul_of_pos_left hap hpos1
          have h3 : (1 - (t : ℝ)) * c ≤ ‖f (t : ℝ)‖ * c :=
            mul_le_mul_of_nonneg_right hnt.2 hc_pos.le
          linarith
    exact ⟨hnorm1,
      hbound p₁ hp₁ ((hiff a ha.1 p₁ hp₁).mp ha.2.1) hb1,
      hbound p₂ hp₂ ((hiff a ha.1 p₂ hp₂).mp ha.2.2) hb2⟩
  -- `u`, `v`, `-v` all belong to `Ω`, and every `x ∈ Ω` joins to `v` or `-v`, which joins to `u`!
  have hu_mem : u ∈ Ω := ⟨hu_norm,
    (hiff u hu_norm p₁ hp₁).mpr (by linarith),
    (hiff u hu_norm p₂ hp₂).mpr (by linarith)⟩
  have hv_mem : v ∈ Ω := ⟨hv_norm,
    (hiff v hv_norm p₁ hp₁).mpr (by linarith),
    (hiff v hv_norm p₂ hp₂).mpr (by linarith)⟩
  have hnv_mem : -v ∈ Ω := ⟨by simpa using hv_norm,
    (hiff (-v) (by simpa using hv_norm) p₁ hp₁).mpr (by rw [inner_neg_left, hv1, neg_zero]; exact hc_pos),
    (hiff (-v) (by simpa using hv_norm) p₂ hp₂).mpr (by rw [inner_neg_left, hv2, neg_zero]; exact hc_pos)⟩
  have hvu : JoinedIn Ω v u :=
    hjoin v u hv_mem hu_mem (by rw [real_inner_comm, huv]) (by linarith) hu2
  have hnvu : JoinedIn Ω (-v) u :=
    hjoin (-v) u hnv_mem hu_mem (by rw [inner_neg_left, real_inner_comm, huv, neg_zero]) (by linarith) hu2
  have hpath : IsPathConnected Ω := by
    refine ⟨u, hu_mem, ?_⟩
    intro x hx
    rcases le_total 0 (@inner ℝ _ _ x v) with hpos | hneg
    · exact ((hjoin x v hx hv_mem hpos (by linarith) (by linarith)).trans hvu).symm
    · exact ((hjoin x (-v) hx hnv_mem (by rw [inner_neg_right]; linarith)
        (by rw [inner_neg_left, hv1, neg_zero]) (by rw [inner_neg_left, hv2, neg_zero])).trans hnvu).symm
  exact hpath.isConnected

/-- **Disc oscillation theorem**: if `h` is injective holomorphic on `Metric.ball 0 ε`,
omits two points `α₁, α₂` at chordal distance `> 2η` where `η := 4 * √(π^3 / log(ε / δ)) < 1/4`,
then `h '' Metric.ball 0 δ` has chordal diameter at most `2η`. -/
theorem chordal_diam_disc_le {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 ε))
    (hinj : Set.InjOn h (Metric.ball 0 ε))
    {α₁ α₂ : ℂ} (hα₁ : α₁ ∉ h '' Metric.ball 0 ε) (hα₂ : α₂ ∉ h '' Metric.ball 0 ε)
    (hη_small : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ)) < 1 / 4)
    (hsep : 2 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) < ‖st α₁ - st α₂‖) :
    ∀ w₁ ∈ Metric.ball (0 : ℂ) δ, ∀ w₂ ∈ Metric.ball (0 : ℂ) δ,
      ‖st (h w₁) - st (h w₂)‖ ≤ 2 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) := by
  set η : ℝ := 4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ)) with hη
  have hlog_pos : 0 < Real.log (ε / δ) := Real.log_pos ((one_lt_div hδ).mpr hδε)
  have hη_pos : 0 < η := by positivity
  have hA_sub : {w : ℂ | δ < ‖w‖ ∧ ‖w‖ < ε} ⊆ Metric.ball 0 ε := fun w hw => by
    simpa [Metric.mem_ball] using hw.2
  obtain ⟨ρ, hρ, hcirc⟩ :=
    exists_small_circle_of_annulus hδ hδε (hh.mono hA_sub) (hinj.mono hA_sub)
  let p : EuclideanSpace ℝ (Fin 3) := st (h (ρ : ℂ))
  have hp_norm : ‖p‖ = 1 := st_norm _
  -- Every point on `sphere 0 ρ` maps into `closedBall p η` under `st ∘ h`
  have hsphere : ∀ w : ℂ, ‖w‖ = ρ → ‖st (h w) - p‖ ≤ η := by
    intro w hw
    have hw_eq : w = (ρ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
      have h1 := Complex.abs_mul_exp_arg_mul_I w
      rw [← Complex.norm_eq_abs, hw] at h1
      exact h1.symm
    have h0 : (ρ : ℂ) = (ρ : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simp
    rw [hw_eq]
    have hspec := hcirc (Complex.arg w) 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hspec
    exact hspec
  -- Choose `α ∈ {α₁, α₂}` with `η < ‖st α - p‖`
  have hex_α : ∃ α : ℂ, α ∉ h '' Metric.ball 0 ε ∧ η < ‖st α - p‖ := by
    by_cases h1 : η < ‖st α₁ - p‖
    · exact ⟨α₁, hα₁, h1⟩
    · refine ⟨α₂, hα₂, ?_⟩
      have htri : ‖st α₁ - st α₂‖ ≤ ‖st α₁ - p‖ + ‖st α₂ - p‖ := by
        simpa [norm_sub_rev (st α₂) p] using norm_sub_le_norm_sub_add_norm_sub (st α₁) p (st α₂)
      linarith
  obtain ⟨α, hα_out, hα_far⟩ := hex_α
  -- Apply clopenness on `Ω := {x ∈ S² | η < ‖x - p‖}`
  set Ω : Set (EuclideanSpace ℝ (Fin 3)) := {x | ‖x‖ = 1 ∧ η < ‖x - p‖ ∧ η < ‖x - p‖} with hΩ
  have hΩ_conn : IsConnected Ω := sphere_compl_two_balls_isConnected hp_norm hp_norm hη_pos hη_small
  have hBρ_sub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball 0 ε := fun w hw => by
    simp only [Metric.mem_closedBall, dist_zero_right] at hw
    simp only [Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt hρ.2
  have hBρo_sub : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball 0 ε :=
    Metric.ball_subset_closedBall.trans hBρ_sub
  set V : Set (EuclideanSpace ℝ (Fin 3)) := st '' (h '' Metric.ball 0 ρ) with hV
  set K : Set (EuclideanSpace ℝ (Fin 3)) := st '' (h '' Metric.closedBall 0 ρ) with hK
  have hV_sub_K : V ⊆ K := Set.image_mono (Set.image_mono Metric.ball_subset_closedBall)
  have hKV_eq : V ∩ Ω = K ∩ Ω := by
    refine Set.Subset.antisymm (Set.inter_subset_inter_left _ hV_sub_K) ?_
    rintro x ⟨⟨z, ⟨w, hw, rfl⟩, rfl⟩, hxΩ⟩
    refine ⟨⟨h w, ⟨w, ?_, rfl⟩, rfl⟩, hxΩ⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hw
    simp only [Metric.mem_ball, dist_zero_right]
    rcases eq_or_lt_of_le hw with heq | hlt
    · exfalso
      have hle := hsphere w heq
      linarith [hxΩ.2.1]
    · exact hlt
  -- `V` is open in `S²` (hence `V ∩ Ω` is open in `Ω`), `K` is compact (hence closed)
  obtain ⟨U_open, hU_open, hU_eq⟩ :=
    isOpen_st_image_in_sphere (isOpen_image_of_differentiableOn_injOn Metric.isOpen_ball
      (hh.mono hBρo_sub) (hinj.mono hBρo_sub))
  rw [← hV] at hU_eq
  have hK_closed : IsClosed K :=
    (((isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
      (hh.continuousOn.mono hBρ_sub)).image continuous_st).isClosed
  have hV_disj : Disjoint V Ω := by
    rw [Set.disjoint_iff]
    by_contra hne
    have hnonempty : (Ω ∩ V).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      apply hne
      intro x hx
      have : x ∈ Ω ∩ V := ⟨hx.2, hx.1⟩
      rw [hempty] at this
      exact this
    have hΩ_sub : Ω ⊆ U_open ∪ Kᶜ := by
      intro x hx
      by_cases hxK : x ∈ K
      · left
        have hxV : x ∈ V := (hKV_eq.symm.subset ⟨hxK, hx⟩).1
        rw [← hU_eq] at hxV
        exact hxV.1
      · exact Or.inr hxK
    have hdisj : Ω ∩ (U_open ∩ Kᶜ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxΩ hxU hxK
      have hxV : x ∈ V := by
        rw [← hU_eq]
        exact ⟨hxU, by simpa [Metric.mem_sphere] using hxΩ.1⟩
      exact hxK (hV_sub_K hxV)
    have h1 : (Ω ∩ U_open).Nonempty := by
      obtain ⟨x, hxΩ, hxV⟩ := hnonempty
      rw [← hU_eq] at hxV
      exact ⟨x, hxΩ, hxV.1⟩
    have h2 : (Ω ∩ Kᶜ).Nonempty := by
      refine ⟨st α, ⟨st_norm α, hα_far, hα_far⟩, ?_⟩
      intro hmem
      obtain ⟨z, ⟨w, hw, rfl⟩, heq⟩ := hmem
      have hzeq : h w = α := by
        have := congrArg stInv heq
        simpa [stInv_st] using this
      exact hα_out ⟨w, hBρ_sub hw, hzeq⟩
    have hnot := hΩ_conn.isPreconnected U_open Kᶜ hU_open hK_closed.isOpen_compl hΩ_sub h1 h2
    rw [hdisj] at hnot
    exact hnot.ne_empty rfl
  -- Therefore `st (h w) ∈ closedBall p η` for all `w ∈ ball 0 δ ⊆ ball 0 ρ`
  have hball_le : ∀ w ∈ Metric.ball (0 : ℂ) δ, ‖st (h w) - p‖ ≤ η := by
    intro w hw
    have hwρ : w ∈ Metric.ball (0 : ℂ) ρ := Metric.ball_subset_ball hρ.1.le hw
    by_contra hlt
    push_neg at hlt
    have hmemV : st (h w) ∈ V := ⟨h w, ⟨w, hwρ, rfl⟩, rfl⟩
    have hmemΩ : st (h w) ∈ Ω := ⟨st_norm _, hlt, hlt⟩
    exact Set.disjoint_left.mp hV_disj hmemV hmemΩ
  intro w₁ hw₁ w₂ hw₂
  have h1 := hball_le w₁ hw₁
  have h2 := hball_le w₂ hw₂
  have htri : ‖st (h w₁) - st (h w₂)‖ ≤ ‖st (h w₁) - p‖ + ‖st (h w₂) - p‖ := by
    simpa [norm_sub_rev (st (h w₂)) p] using norm_sub_le_norm_sub_add_norm_sub (st (h w₁)) p (st (h w₂))
  linarith

/-- **Annulus oscillation theorem**: if `h` is injective holomorphic on `{c / ε < ‖w‖ ∧ ‖w‖ < ε}`
with `0 < c < δ^2` and `0 < δ < ε`, omits three points `α₁, α₂, α₃` at pairwise chordal distance
`> 2η` where `η := 4 * √(π^3 / log(ε / δ)) < 1/4`, then `h '' {c / δ < ‖w‖ ∧ ‖w‖ < δ}` has
chordal diameter at most `4η`. -/
theorem chordal_diam_annulus_le {c δ ε : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδε : δ < ε)
    (hcδ : c < δ ^ 2)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h {w : ℂ | c / ε < ‖w‖ ∧ ‖w‖ < ε})
    (hinj : Set.InjOn h {w : ℂ | c / ε < ‖w‖ ∧ ‖w‖ < ε})
    {α₁ α₂ α₃ : ℂ}
    (hα₁ : α₁ ∉ h '' {w : ℂ | c / ε < ‖w‖ ∧ ‖w‖ < ε})
    (hα₂ : α₂ ∉ h '' {w : ℂ | c / ε < ‖w‖ ∧ ‖w‖ < ε})
    (hα₃ : α₃ ∉ h '' {w : ℂ | c / ε < ‖w‖ ∧ ‖w‖ < ε})
    (hη_small : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ)) < 1 / 4)
    (hsep₁₂ : 2 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) < ‖st α₁ - st α₂‖)
    (hsep₁₃ : 2 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) < ‖st α₁ - st α₃‖)
    (hsep₂₃ : 2 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) < ‖st α₂ - st α₃‖) :
    ∀ w₁ ∈ {w : ℂ | c / δ < ‖w‖ ∧ ‖w‖ < δ}, ∀ w₂ ∈ {w : ℂ | c / δ < ‖w‖ ∧ ‖w‖ < δ},
      ‖st (h w₁) - st (h w₂)‖ ≤ 4 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) := by
  set η : ℝ := 4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ)) with hη
  have hε : 0 < ε := hδ.trans hδε
  have hlog_pos : 0 < Real.log (ε / δ) := Real.log_pos ((one_lt_div hδ).mpr hδε)
  have hη_pos : 0 < η := by positivity
  set A : Set ℂ := {w : ℂ | c / ε < ‖w‖ ∧ ‖w‖ < ε} with hA
  have hcδ_lt : c / δ < δ := (div_lt_iff₀ hδ).mpr (by simpa [sq] using hcδ)
  have hcε_lt : c / ε < c / δ := div_lt_div_of_pos_left hc hδ hδε
  have hratio : (c / δ) / (c / ε) = ε / δ := by field_simp [hc.ne', hδ.ne', hε.ne']; ring
  -- Outer circle `ρ_out ∈ (δ, ε)`
  have hAout_sub : {w : ℂ | δ < ‖w‖ ∧ ‖w‖ < ε} ⊆ A := fun w hw =>
    ⟨hcε_lt.trans (hcδ_lt.trans hw.1), hw.2⟩
  obtain ⟨ρ_out, hρ_out, hcirc_out⟩ :=
    exists_small_circle_of_annulus hδ hδε (hh.mono hAout_sub) (hinj.mono hAout_sub)
  -- Inner circle `ρ_in ∈ (c / ε, c / δ)`
  have hAin_sub : {w : ℂ | c / ε < ‖w‖ ∧ ‖w‖ < c / δ} ⊆ A := fun w hw =>
    ⟨hw.1, hw.2.trans (hcδ_lt.trans hδε)⟩
  obtain ⟨ρ_in, hρ_in, hcirc_in⟩ :=
    exists_small_circle_of_annulus (div_pos hc hε) hcε_lt (hh.mono hAin_sub) (hinj.mono hAin_sub)
  rw [hratio] at hcirc_in
  let p₁ : EuclideanSpace ℝ (Fin 3) := st (h (ρ_out : ℂ))
  let p₂ : EuclideanSpace ℝ (Fin 3) := st (h (ρ_in : ℂ))
  have hp₁ : ‖p₁‖ = 1 := st_norm _
  have hp₂ : ‖p₂‖ = 1 := st_norm _
  have hsphere_out : ∀ w : ℂ, ‖w‖ = ρ_out → ‖st (h w) - p₁‖ ≤ η := by
    intro w hw
    have hw_eq : w = (ρ_out : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
      have h1 := Complex.abs_mul_exp_arg_mul_I w
      rw [← Complex.norm_eq_abs, hw] at h1
      exact h1.symm
    rw [hw_eq]
    have hspec := hcirc_out (Complex.arg w) 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hspec
    exact hspec
  have hsphere_in : ∀ w : ℂ, ‖w‖ = ρ_in → ‖st (h w) - p₂‖ ≤ η := by
    intro w hw
    have hw_eq : w = (ρ_in : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
      have h1 := Complex.abs_mul_exp_arg_mul_I w
      rw [← Complex.norm_eq_abs, hw] at h1
      exact h1.symm
    rw [hw_eq]
    have hspec := hcirc_in (Complex.arg w) 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hspec
    exact hspec
  -- Pigeonhole: among `α₁, α₂, α₃`, at least one lies outside `closedBall p₁ η ∪ closedBall p₂ η`
  have hex_α : ∃ α : ℂ, α ∉ h '' A ∧ η < ‖st α - p₁‖ ∧ η < ‖st α - p₂‖ := by
    have hnot_both : ∀ a b : ℂ, 2 * η < ‖st a - st b‖ → ∀ p, ¬(‖st a - p‖ ≤ η ∧ ‖st b - p‖ ≤ η) := by
      intro a b hsep p ⟨ha, hb⟩
      have htri : ‖st a - st b‖ ≤ ‖st a - p‖ + ‖st b - p‖ := by
        simpa [norm_sub_rev (st b) p] using norm_sub_le_norm_sub_add_norm_sub (st a) p (st b)
      linarith
    by_cases h1 : η < ‖st α₁ - p₁‖ ∧ η < ‖st α₁ - p₂‖
    · exact ⟨α₁, hα₁, h1⟩
    · by_cases h2 : η < ‖st α₂ - p₁‖ ∧ η < ‖st α₂ - p₂‖
      · exact ⟨α₂, hα₂, h2⟩
      · refine ⟨α₃, hα₃, ?_⟩
        by_contra h3
        -- Each of `α₁, α₂, α₃` is in `B(p₁, η)` or `B(p₂, η)`, so two share a ball — contradiction!
        have hc1 : ‖st α₁ - p₁‖ ≤ η ∨ ‖st α₁ - p₂‖ ≤ η := by
          by_contra hc; push_neg at hc; exact h1 hc
        have hc2 : ‖st α₂ - p₁‖ ≤ η ∨ ‖st α₂ - p₂‖ ≤ η := by
          by_contra hc; push_neg at hc; exact h2 hc
        have hc3 : ‖st α₃ - p₁‖ ≤ η ∨ ‖st α₃ - p₂‖ ≤ η := by
          by_contra hc; push_neg at hc; exact h3 hc
        rcases hc1 with h11 | h12 <;> rcases hc2 with h21 | h22 <;> rcases hc3 with h31 | h32
        · exact hnot_both α₁ α₂ hsep₁₂ p₁ ⟨h11, h21⟩
        · exact hnot_both α₁ α₂ hsep₁₂ p₁ ⟨h11, h21⟩
        · exact hnot_both α₁ α₃ hsep₁₃ p₁ ⟨h11, h31⟩
        · exact hnot_both α₂ α₃ hsep₂₃ p₂ ⟨h22, h32⟩
        · exact hnot_both α₂ α₃ hsep₂₃ p₁ ⟨h21, h31⟩
        · exact hnot_both α₁ α₃ hsep₁₃ p₂ ⟨h12, h32⟩
        · exact hnot_both α₁ α₂ hsep₁₂ p₂ ⟨h12, h22⟩
        · exact hnot_both α₁ α₂ hsep₁₂ p₂ ⟨h12, h22⟩
  obtain ⟨α, hα_out, hα_far1, hα_far2⟩ := hex_α
  -- Apply clopenness on `Ω := {x ∈ S² | η < ‖x - p₁‖ ∧ η < ‖x - p₂‖}`
  set Ω : Set (EuclideanSpace ℝ (Fin 3)) := {x | ‖x‖ = 1 ∧ η < ‖x - p₁‖ ∧ η < ‖x - p₂‖} with hΩ
  have hΩ_conn : IsConnected Ω := sphere_compl_two_balls_isConnected hp₁ hp₂ hη_pos hη_small
  set Ao : Set ℂ := {w : ℂ | ρ_in < ‖w‖ ∧ ‖w‖ < ρ_out} with hAo
  set Ac : Set ℂ := {w : ℂ | ρ_in ≤ ‖w‖ ∧ ‖w‖ ≤ ρ_out} with hAc
  have hAo_open : IsOpen Ao :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAc_sub : Ac ⊆ A := fun w hw => ⟨hρ_in.1.trans_le hw.1, hw.2.trans_lt hρ_out.2⟩
  have hAo_sub_Ac : Ao ⊆ Ac := fun w hw => ⟨hw.1.le, hw.2.le⟩
  have hAc_compact : IsCompact Ac := by
    refine (isCompact_closedBall (0 : ℂ) ρ_out).of_isClosed_subset ?_ (fun w hw => by
      simpa [Metric.mem_closedBall] using hw.2)
    exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  set V : Set (EuclideanSpace ℝ (Fin 3)) := st '' (h '' Ao) with hV
  set K : Set (EuclideanSpace ℝ (Fin 3)) := st '' (h '' Ac) with hK
  have hV_sub_K : V ⊆ K := Set.image_mono (Set.image_mono hAo_sub_Ac)
  have hKV_eq : V ∩ Ω = K ∩ Ω := by
    refine Set.Subset.antisymm (Set.inter_subset_inter_left _ hV_sub_K) ?_
    rintro x ⟨⟨z, ⟨w, hw, rfl⟩, rfl⟩, hxΩ⟩
    refine ⟨⟨h w, ⟨w, ?_, rfl⟩, rfl⟩, hxΩ⟩
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hw.1 with heq | hlt
      · exfalso; linarith [hsphere_in w heq.symm, hxΩ.2.2]
      · exact hlt
    · rcases eq_or_lt_of_le hw.2 with heq | hlt
      · exfalso; linarith [hsphere_out w heq, hxΩ.2.1]
      · exact hlt
  obtain ⟨U_open, hU_open, hU_eq⟩ :=
    isOpen_st_image_in_sphere (isOpen_image_of_differentiableOn_injOn hAo_open
      (hh.mono (hAo_sub_Ac.trans hAc_sub)) (hinj.mono (hAo_sub_Ac.trans hAc_sub)))
  rw [← hV] at hU_eq
  have hK_closed : IsClosed K :=
    ((hAc_compact.image_of_continuousOn (hh.continuousOn.mono hAc_sub)).image continuous_st).isClosed
  have hV_disj : Disjoint V Ω := by
    rw [Set.disjoint_iff]
    by_contra hne
    have hnonempty : (Ω ∩ V).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      apply hne
      intro x hx
      have : x ∈ Ω ∩ V := ⟨hx.2, hx.1⟩
      rw [hempty] at this
      exact this
    have hΩ_sub : Ω ⊆ U_open ∪ Kᶜ := by
      intro x hx
      by_cases hxK : x ∈ K
      · left
        have hxV : x ∈ V := (hKV_eq.symm.subset ⟨hxK, hx⟩).1
        rw [← hU_eq] at hxV
        exact hxV.1
      · exact Or.inr hxK
    have hdisj : Ω ∩ (U_open ∩ Kᶜ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxΩ hxU hxK
      have hxV : x ∈ V := by
        rw [← hU_eq]
        exact ⟨hxU, by simpa [Metric.mem_sphere] using hxΩ.1⟩
      exact hxK (hV_sub_K hxV)
    have h1 : (Ω ∩ U_open).Nonempty := by
      obtain ⟨x, hxΩ, hxV⟩ := hnonempty
      rw [← hU_eq] at hxV
      exact ⟨x, hxΩ, hxV.1⟩
    have h2 : (Ω ∩ Kᶜ).Nonempty := by
      refine ⟨st α, ⟨st_norm α, hα_far1, hα_far2⟩, ?_⟩
      intro hmem
      obtain ⟨z, ⟨w, hw, rfl⟩, heq⟩ := hmem
      have hzeq : h w = α := by
        have := congrArg stInv heq
        simpa [stInv_st] using this
      exact hα_out ⟨w, hAc_sub hw, hzeq⟩
    have hnot := hΩ_conn.isPreconnected U_open Kᶜ hU_open hK_closed.isOpen_compl hΩ_sub h1 h2
    rw [hdisj] at hnot
    exact hnot.ne_empty rfl
  -- Therefore `V ⊆ closedBall p₁ η ∪ closedBall p₂ η`. Since `Ao` is connected, `V` is connected!
  have hAo_conn : IsConnected Ao := by
    have hρ_lt : ρ_in < ρ_out := hρ_in.2.trans (hcδ_lt.trans hρ_out.1)
    let Φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hΦ_cont : Continuous Φ :=
      Complex.continuous_ofReal.comp continuous_fst |>.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hrect : IsConnected (Set.Ioo ρ_in ρ_out ×ˢ (Set.univ : Set ℝ)) :=
      (isConnected_Ioo hρ_lt).prod isConnected_univ
    have himg : Φ '' (Set.Ioo ρ_in ρ_out ×ˢ (Set.univ : Set ℝ)) = Ao := by
      ext w
      constructor
      · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
        have hrpos : 0 < r := (div_pos hc hε).trans (hρ_in.1.trans hr.1)
        have hn : ‖Φ (r, θ)‖ = r := by
          simp [Φ, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hrpos]
        exact ⟨hn.symm ▸ hr.1, hn.symm ▸ hr.2⟩
      · intro hw
        refine ⟨(‖w‖, Complex.arg w), ⟨hw, Set.mem_univ _⟩, ?_⟩
        simp [Φ, Complex.norm_eq_abs, Complex.abs_mul_exp_arg_mul_I]
    rw [← himg]
    exact hrect.image Φ hΦ_cont.continuousOn
  have hV_conn : IsConnected V :=
    (hAo_conn.image h (hh.continuousOn.mono (hAo_sub_Ac.trans hAc_sub))).image st continuous_st.continuousOn
  have hV_sub_union : V ⊆ Metric.closedBall p₁ η ∪ Metric.closedBall p₂ η := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Metric.mem_closedBall, dist_eq_norm, not_or, not_le] at hnot
    obtain ⟨z, ⟨w, hw, rfl⟩, rfl⟩ := hx
    exact Set.disjoint_left.mp hV_disj ⟨h w, ⟨w, hw, rfl⟩, rfl⟩ ⟨st_norm _, hnot.1, hnot.2⟩
  -- Connectedness of `V` forces either `V ⊆ closedBall p₁ η`, `V ⊆ closedBall p₂ η`,
  -- or `closedBall p₁ η ∩ closedBall p₂ η` is nonempty (hence `‖p₁ - p₂‖ ≤ 2η`).
  have hV_diam : ∀ x₁ ∈ V, ∀ x₂ ∈ V, ‖x₁ - x₂‖ ≤ 4 * η := by
    by_cases htouch : ‖p₁ - p₂‖ ≤ 2 * η
    · intro x₁ hx₁ x₂ hx₂
      rcases hV_sub_union hx₁ with h1 | h1 <;> rcases hV_sub_union hx₂ with h2 | h2
      · simp only [Metric.mem_closedBall, dist_eq_norm] at h1 h2
        have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - p₁‖ + ‖x₂ - p₁‖ := by
          simpa [norm_sub_rev x₂ p₁] using norm_sub_le_norm_sub_add_norm_sub x₁ p₁ x₂
        linarith
      · simp only [Metric.mem_closedBall, dist_eq_norm] at h1 h2
        have htri1 : ‖x₁ - x₂‖ ≤ ‖x₁ - p₁‖ + ‖p₁ - x₂‖ := norm_sub_le_norm_sub_add_norm_sub x₁ p₁ x₂
        have htri2 : ‖p₁ - x₂‖ ≤ ‖p₁ - p₂‖ + ‖p₂ - x₂‖ := norm_sub_le_norm_sub_add_norm_sub p₁ p₂ x₂
        rw [norm_sub_rev p₂ x₂] at htri2
        linarith
      · simp only [Metric.mem_closedBall, dist_eq_norm] at h1 h2
        have htri1 : ‖x₁ - x₂‖ ≤ ‖x₁ - p₂‖ + ‖p₂ - x₂‖ := norm_sub_le_norm_sub_add_norm_sub x₁ p₂ x₂
        have htri2 : ‖p₂ - x₂‖ ≤ ‖p₂ - p₁‖ + ‖p₁ - x₂‖ := norm_sub_le_norm_sub_add_norm_sub p₂ p₁ x₂
        rw [norm_sub_rev p₂ p₁, norm_sub_rev p₁ x₂] at htri2
        linarith
      · simp only [Metric.mem_closedBall, dist_eq_norm] at h1 h2
        have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - p₂‖ + ‖x₂ - p₂‖ := by
          simpa [norm_sub_rev x₂ p₂] using norm_sub_le_norm_sub_add_norm_sub x₁ p₂ x₂
        linarith
    · push_neg at htouch
      have hdisj12 : Disjoint (Metric.closedBall p₁ η) (Metric.closedBall p₂ η) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        simp only [Metric.mem_closedBall, dist_eq_norm] at hx1 hx2
        have htri : ‖p₁ - p₂‖ ≤ ‖p₁ - x‖ + ‖x - p₂‖ := norm_sub_le_norm_sub_add_norm_sub p₁ x p₂
        rw [norm_sub_rev p₁ x] at htri
        linarith
      have hsub_one : V ⊆ Metric.closedBall p₁ η ∨ V ⊆ Metric.closedBall p₂ η := by
        by_contra hboth
        obtain ⟨hnot1, hnot2⟩ := not_or.mp hboth
        obtain ⟨x₁, hx₁V, hx₁not⟩ := Set.not_subset.mp hnot1
        obtain ⟨x₂, hx₂V, hx₂not⟩ := Set.not_subset.mp hnot2
        have hx₁_2 : x₁ ∈ Metric.closedBall p₂ η := (hV_sub_union hx₁V).resolve_left hx₁not
        have hx₂_1 : x₂ ∈ Metric.closedBall p₁ η := (hV_sub_union hx₂V).resolve_right hx₂not
        have hnot := hV_conn.isPreconnected
          (Metric.closedBall p₂ η)ᶜ (Metric.closedBall p₁ η)ᶜ
          (Metric.isClosed_ball (x := p₂) (ε := η)).isOpen_compl
          (Metric.isClosed_ball (x := p₁) (ε := η)).isOpen_compl
          (fun x _ => by
            by_cases h1 : x ∈ Metric.closedBall p₁ η
            · exact Or.inl (Set.disjoint_left.mp hdisj12 h1)
            · exact Or.inr h1)
          ⟨x₂, hx₂V, Set.disjoint_left.mp hdisj12 hx₂_1⟩
          ⟨x₁, hx₁V, Set.disjoint_right.mp hdisj12 hx₁_2⟩
        obtain ⟨x, hxV, hxnot2, hxnot1⟩ := hnot
        exact (hV_sub_union hxV).elim hxnot1 hxnot2
      intro x₁ hx₁ x₂ hx₂
      rcases hsub_one with hsub | hsub
      · have h1 := hsub hx₁; have h2 := hsub hx₂
        simp only [Metric.mem_closedBall, dist_eq_norm] at h1 h2
        have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - p₁‖ + ‖x₂ - p₁‖ := by
          simpa [norm_sub_rev x₂ p₁] using norm_sub_le_norm_sub_add_norm_sub x₁ p₁ x₂
        linarith
      · have h1 := hsub hx₁; have h2 := hsub hx₂
        simp only [Metric.mem_closedBall, dist_eq_norm] at h1 h2
        have htri : ‖x₁ - x₂‖ ≤ ‖x₁ - p₂‖ + ‖x₂ - p₂‖ := by
          simpa [norm_sub_rev x₂ p₂] using norm_sub_le_norm_sub_add_norm_sub x₁ p₂ x₂
        linarith
  intro w₁ hw₁ w₂ hw₂
  have hw₁_Ao : w₁ ∈ Ao := ⟨hρ_in.2.trans hw₁.1, hw₁.2.trans hρ_out.1⟩
  have hw₂_Ao : w₂ ∈ Ao := ⟨hρ_in.2.trans hw₂.1, hw₂.2.trans hρ_out.1⟩
  exact hV_diam (st (h w₁)) ⟨h w₁, ⟨w₁, hw₁_Ao, rfl⟩, rfl⟩
    (st (h w₂)) ⟨h w₂, ⟨w₂, hw₂_Ao, rfl⟩, rfl⟩

/-- Converting small chordal distance near the ball `Metric.ball 0 4` into small Euclidean distance:
if `‖z₁‖ < 4` and `‖st z₁ - st z₂‖ < 1 / 1000`, then `‖z₁ - z₂‖ < 1 / 2`. -/
lemma norm_sub_lt_half_of_st_dist {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ < 4)
    (hchord : ‖st z₁ - st z₂‖ < 1 / 1000) : ‖z₁ - z₂‖ < 1 / 2 := by
  -- First show `‖z₂‖ < 5` from `‖st z₁ - st z₂‖ < 1/1000`
  have hz₂ : ‖z₂‖ < 5 := by
    by_contra hge
    push_neg at hge
    have h1 : (st z₁) 2 ≤ 15 / 17 := by
      simp only [st, WithLp.equiv_symm_pi_apply, Fin.isValue, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hden : 0 < 1 + ‖z₁‖ ^ 2 := one_add_norm_sq_pos z₁
      rw [div_le_iff₀ hden]
      nlinarith [norm_nonneg z₁]
    have h2 : 24 / 26 ≤ (st z₂) 2 := by
      simp only [st, WithLp.equiv_symm_pi_apply, Fin.isValue, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have hden : 0 < 1 + ‖z₂‖ ^ 2 := one_add_norm_sq_pos z₂
      rw [le_div_iff₀ hden]
      nlinarith [norm_nonneg z₂]
    have hcomp : |(st z₁ - st z₂) 2| ≤ ‖st z₁ - st z₂‖ := by
      have hsq : ((st z₁ - st z₂) 2) ^ 2 ≤ ‖st z₁ - st z₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, _root_.sq_abs]
        nlinarith [sq_nonneg ((st z₁ - st z₂) 0), sq_nonneg ((st z₁ - st z₂) 1)]
      have hsq' : |(st z₁ - st z₂) 2| ^ 2 ≤ ‖st z₁ - st z₂‖ ^ 2 := by
        simpa [_root_.sq_abs] using hsq
      nlinarith [abs_nonneg ((st z₁ - st z₂) 2), norm_nonneg (st z₁ - st z₂)]
    have hdiff : (st z₂) 2 - (st z₁) 2 ≤ |(st z₁ - st z₂) 2| := by
      have : (st z₁ - st z₂) 2 = (st z₁) 2 - (st z₂) 2 := rfl
      rw [this, abs_sub_comm]
      exact le_abs_self _
    linarith
  rw [st_dist] at hchord
  have hden : Real.sqrt (1 + ‖z₁‖ ^ 2) * Real.sqrt (1 + ‖z₂‖ ^ 2) < 26 := by
    have h1 : Real.sqrt (1 + ‖z₁‖ ^ 2) < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [norm_nonneg z₁]
    have h2 : Real.sqrt (1 + ‖z₂‖ ^ 2) < 26 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      nlinarith [norm_nonneg z₂]
    have hpos1 : 0 ≤ Real.sqrt (1 + ‖z₁‖ ^ 2) := Real.sqrt_nonneg _
    nlinarith
  have hden_pos : 0 < Real.sqrt (1 + ‖z₁‖ ^ 2) * Real.sqrt (1 + ‖z₂‖ ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (one_add_norm_sq_pos z₁)) (Real.sqrt_pos.mpr (one_add_norm_sq_pos z₂))
  have hmul := (div_lt_iff₀ hden_pos).mp hchord
  nlinarith

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
end
