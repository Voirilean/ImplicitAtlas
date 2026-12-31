import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.HilbertLp
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.Determinant

noncomputable section

open MeasureTheory Set Filter Topology Real

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

/-- The 1D regularized Hilbert kernel `k_ε(s) = s / (s^2 + ε^2)` is in `L^q(ℝ)` for all `q > 1`. -/
lemma hilbertKernel_rpow_integrable {ε q : ℝ} (hε : 0 < ε) (hq : 1 < q) :
    Integrable (fun s : ℝ => |s / (s ^ 2 + ε ^ 2)| ^ q) := by
  have hcont : Continuous (fun s : ℝ => |s / (s ^ 2 + ε ^ 2)| ^ q) :=
    ((continuous_id.div ((continuous_id.pow 2).add continuous_const)
      (fun _ => by positivity)).abs).rpow_const (fun _ => Or.inr (by linarith))
  have htail : IntegrableOn (fun s : ℝ => |s / (s ^ 2 + ε ^ 2)| ^ q) (Icc (-1) 1)ᶜ := by
    have hdom : IntegrableOn (fun s : ℝ => |s| ^ (-q)) (Icc (-1) 1)ᶜ := by
      have hpos : IntegrableOn (fun s : ℝ => |s| ^ (-q)) (Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (show -q < -1 by linarith) zero_lt_one).congr_fun
          (fun s hs => by rw [abs_of_pos (lt_trans zero_lt_one hs)]) measurableSet_Ioi
      have hneg : IntegrableOn (fun s : ℝ => |s| ^ (-q)) (Iio (-1 : ℝ)) := by
        have hpre : (fun s : ℝ => -s) ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by
          ext s; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
        have h1 := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
          (f := fun s : ℝ => |s| ^ (-q)) (s := Ioi (1 : ℝ)) (MeasurableEquiv.neg ℝ).measurableEmbedding
        rw [hpre] at h1
        exact (h1.mpr hpos).congr_fun (fun s _ => by simp) measurableSet_Iio
      rw [show (Icc (-1 : ℝ) 1)ᶜ = Iio (-1) ∪ Ioi 1 by
        ext s; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]]
      exact hneg.union hpos
    refine hdom.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with s hs
    have hs1 : 1 < |s| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hs
      rcases hs with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hs_pos : 0 < |s| := lt_trans zero_lt_one hs1
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),
      Real.rpow_neg hs_pos.le, ← Real.inv_rpow hs_pos.le]
    refine rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
    rw [abs_div, abs_of_pos (by positivity : 0 < s ^ 2 + ε ^ 2),
      div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hs_pos]
    have : |s| ^ 2 = s ^ 2 := sq_abs s
    nlinarith [sq_nonneg ε]
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1)]
  exact hcont.continuousOn.integrableOn_Icc.union htail

/-- For `1 < p`, `hilbertReg ε f` is well-defined (integrand integrable) for any continuous `L^p`
function `f`, and satisfies the same uniform `L^p(ℝ)` bound as on `C_c(ℝ)`. -/
theorem hilbertReg_lp_le_of_integrable {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {f : ℝ → ℝ}, Continuous f →
      Integrable (fun t : ℝ => |f t| ^ p) →
      (∀ x : ℝ, Integrable (fun t : ℝ => (x - t) / ((x - t) ^ 2 + ε ^ 2) * f t)) ∧
      Integrable (fun x : ℝ => |hilbertReg ε f x| ^ p) ∧
      ∫ x : ℝ, |hilbertReg ε f x| ^ p ≤ C * ∫ t : ℝ, |f t| ^ p := by
  obtain ⟨C, hC, hbound⟩ := hilbertReg_lp_le hp1
  let q : ℝ := p / (p - 1)
  have hpq : p.IsConjExponent q := by
    refine ⟨hp1, ?_⟩
    dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
  have hq1 : 1 < q := hpq.symm.one_lt
  refine ⟨C, hC, fun {ε} hε {f} hf_cont hfp_int => ?_⟩
  have hker_int : ∀ x : ℝ, Integrable (fun t : ℝ => |(x - t) / ((x - t) ^ 2 + ε ^ 2)| ^ q) := fun x => by
    have h1 := (hilbertKernel_rpow_integrable hε hq1).comp_sub_left x
    exact h1
  have hint_x : ∀ x : ℝ, Integrable (fun t : ℝ => (x - t) / ((x - t) ^ 2 + ε ^ 2) * f t) := fun x => by
    have hdom : Integrable (fun t : ℝ =>
        p⁻¹ * |f t| ^ p + q⁻¹ * |(x - t) / ((x - t) ^ 2 + ε ^ 2)| ^ q) :=
      (hfp_int.const_mul p⁻¹).add ((hker_int x).const_mul q⁻¹)
    have hcont : Continuous (fun t : ℝ => (x - t) / ((x - t) ^ 2 + ε ^ 2) * f t) :=
      ((continuous_const.sub continuous_id).div
        (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        (fun _ => by positivity)).mul hf_cont
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    have hy := Real.geom_mean_le_arith_mean2_weighted
      (p₁ := |f t| ^ p) (p₂ := |(x - t) / ((x - t) ^ 2 + ε ^ 2)| ^ q)
      (inv_nonneg.mpr (by linarith : 0 ≤ p)) (inv_nonneg.mpr (by linarith : 0 ≤ q))
      (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg (abs_nonneg _) _) hpq.inv_add_inv_conj
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
      mul_inv_cancel₀ (by linarith : p ≠ 0), mul_inv_cancel₀ (by linarith : q ≠ 0),
      Real.rpow_one, Real.rpow_one] at hy
    exact hy
  let χ : ℕ → ℝ → ℝ := fun n t => max 0 (min 1 ((n : ℝ) + 1 - |t|))
  let fn : ℕ → ℝ → ℝ := fun n t => χ n t * f t
  have hχ_nn : ∀ n t, 0 ≤ χ n t := fun _ _ => le_max_left _ _
  have hχ_le1 : ∀ n t, χ n t ≤ 1 := fun _ _ => max_le zero_le_one (min_le_left _ _)
  have hfn_cont : ∀ n, Continuous (fn n) := fun n =>
    (continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))).mul hf_cont
  have hfn_supp : ∀ n, HasCompactSupport (fn n) := fun n => by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -((n : ℝ) + 1)) (b := (n : ℝ) + 1)) ?_
    intro t ht
    rw [Function.mem_support] at ht
    have hχne : χ n t ≠ 0 := fun h0 => ht (by simp [fn, h0])
    have hlt : 0 < (n : ℝ) + 1 - |t| := by
      by_contra h; push_neg at h
      exact hχne (max_eq_left (le_trans (min_le_right _ _) h))
    exact ⟨by linarith [(abs_lt.mp (by linarith : |t| < (n : ℝ) + 1)).1],
      by linarith [(abs_lt.mp (by linarith : |t| < (n : ℝ) + 1)).2]⟩
  have hfn_tendsto : ∀ t, Tendsto (fun n => fn n t) atTop (𝓝 (f t)) := fun t => by
    obtain ⟨N, hN⟩ := exists_nat_gt |t|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hge : (1 : ℝ) ≤ (n : ℝ) + 1 - |t| := by
      have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    simp [fn, χ, min_eq_left hge, max_eq_right zero_le_one]
  have hH_tendsto : ∀ x, Tendsto (fun n => hilbertReg ε (fn n) x) atTop (𝓝 (hilbertReg ε f x)) := fun x => by
    unfold hilbertReg
    refine Tendsto.const_mul Real.pi⁻¹ ?_
    refine tendsto_integral_of_dominated_convergence
      (fun t => |(x - t) / ((x - t) ^ 2 + ε ^ 2) * f t|) ?_ (hint_x x).abs ?_ ?_
    · intro n
      exact (((continuous_const.sub continuous_id).div
        (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        (fun _ => by positivity)).mul (hfn_cont n)).aestronglyMeasurable
    · intro n; refine ae_of_all _ fun t => ?_
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hχ_nn n t), mul_comm (χ n t), ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hχ_le1 n t)
    · refine ae_of_all _ fun t => Tendsto.const_mul _ (hfn_tendsto t)
  have hH_meas : AEStronglyMeasurable (hilbertReg ε f) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hilbertReg_continuous hε (hfn_cont n) (hfn_supp n)).aestronglyMeasurable)
      (ae_of_all _ hH_tendsto)
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (|hilbertReg ε f x| ^ p) ≤
      ENNReal.ofReal (C * ∫ t : ℝ, |f t| ^ p) := by
    have hliminf : ∀ x, ENNReal.ofReal (|hilbertReg ε f x| ^ p) =
        liminf (fun n => ENNReal.ofReal (|hilbertReg ε (fn n) x| ^ p)) atTop := fun x => by
      have ht : Tendsto (fun n => ENNReal.ofReal (|hilbertReg ε (fn n) x| ^ p)) atTop
          (𝓝 (ENNReal.ofReal (|hilbertReg ε f x| ^ p))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).continuousAt.tendsto.comp (hH_tendsto x))
      exact ht.liminf_eq.symm
    calc ∫⁻ x : ℝ, ENNReal.ofReal (|hilbertReg ε f x| ^ p)
        = ∫⁻ x : ℝ, liminf (fun n => ENNReal.ofReal (|hilbertReg ε (fn n) x| ^ p)) atTop :=
          lintegral_congr hliminf
      _ ≤ liminf (fun n => ∫⁻ x : ℝ, ENNReal.ofReal (|hilbertReg ε (fn n) x| ^ p)) atTop :=
          lintegral_liminf_le fun n =>
            ((hilbertReg_continuous hε (hfn_cont n) (hfn_supp n)).abs.rpow_const
              (fun _ => Or.inr (by linarith))).measurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal (C * ∫ t : ℝ, |f t| ^ p) := by
          refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun n => ?_))
          obtain ⟨hn_int, hn_le⟩ := hbound hε (hfn_cont n) (hfn_supp n)
          rw [← ofReal_integral_eq_lintegral_ofReal hn_int (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
          refine ENNReal.ofReal_le_ofReal (hn_le.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
          have hfn_p : Integrable (fun t => |fn n t| ^ p) :=
            ((hfn_cont n).abs.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
              ((hfn_supp n).abs.comp_left (g := fun y : ℝ => y ^ p) (Real.zero_rpow (by linarith)))
          refine integral_mono hfn_p hfp_int fun t => rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
          rw [abs_mul, abs_of_nonneg (hχ_nn n t)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hχ_le1 n t)
  have hint_all : Integrable (fun x : ℝ => |hilbertReg ε f x| ^ p) :=
    ⟨(continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).comp_aestronglyMeasurable hH_meas, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
  refine ⟨hint_x, hint_all, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hint_all (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
  exact hlint

/-- Planar rotation by angle `θ` on `ℝ × ℝ`. -/
def rot2 (θ : ℝ) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)
  invFun p := (p.1 * Real.cos θ + p.2 * Real.sin θ, -p.1 * Real.sin θ + p.2 * Real.cos θ)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring
  left_inv p := by
    have h := Real.sin_sq_add_cos_sq θ; ext <;> dsimp
    · calc (p.1 * Real.cos θ - p.2 * Real.sin θ) * Real.cos θ + (p.1 * Real.sin θ + p.2 * Real.cos θ) * Real.sin θ = p.1 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = p.1 := by rw [h, mul_one]
    · calc -(p.1 * Real.cos θ - p.2 * Real.sin θ) * Real.sin θ + (p.1 * Real.sin θ + p.2 * Real.cos θ) * Real.cos θ = p.2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = p.2 := by rw [h, mul_one]
  right_inv p := by
    have h := Real.sin_sq_add_cos_sq θ; ext <;> dsimp
    · calc (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.cos θ - (-p.1 * Real.sin θ + p.2 * Real.cos θ) * Real.sin θ = p.1 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = p.1 := by rw [h, mul_one]
    · calc (p.1 * Real.cos θ + p.2 * Real.sin θ) * Real.sin θ + (-p.1 * Real.sin θ + p.2 * Real.cos θ) * Real.cos θ = p.2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = p.2 := by rw [h, mul_one]
lemma rot2_symm (θ : ℝ) : (rot2 θ).symm = rot2 (-θ) := by ext ⟨x, y⟩ <;> simp [rot2, Real.cos_neg, Real.sin_neg]
lemma rot2_det (θ : ℝ) : (rot2 θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).det = 1 := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
  rw [← LinearMap.det_conj (rot2 θ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) e, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, LinearEquiv.conj_apply, e, LinearEquiv.finTwoArrow, finTwoArrowEquiv, rot2]
  nlinarith [Real.sin_sq_add_cos_sq θ]
lemma measurePreserving_rot2 (θ : ℝ) : MeasurePreserving (rot2 θ) volume volume := by
  have hmeas : Measurable (rot2 θ) := (rot2 θ).toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩; ext s hs; rw [Measure.map_apply hmeas hs]
  have hpre : (rot2 θ) ⁻¹' s = (rot2 (-θ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) '' s := by
    ext x; simp only [mem_preimage, mem_image, LinearEquiv.coe_coe]; constructor
    · intro hx; exact ⟨rot2 θ x, hx, by rw [← rot2_symm]; exact (rot2 θ).symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩; rw [← rot2_symm, (rot2 θ).apply_symm_apply]; exact hy
  rw [hpre, Measure.addHaar_image_linearMap, rot2_det (-θ)]; simp
def dirHilbert (ε θ : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  hilbertReg ε (fun t : ℝ => f (rot2 θ (t, (rot2 (-θ) x).2))) (rot2 (-θ) x).1
def rieszWeight (j : Fin 2) (θ : ℝ) : ℝ := if j = 0 then Real.cos θ else Real.sin θ
def rieszReg (ε : ℝ) (j : Fin 2) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∫ θ in Icc 0 Real.pi, rieszWeight j θ * dirHilbert ε θ f x
lemma dirHilbert_rot2 (ε θ : ℝ) (f : ℝ × ℝ → ℝ) (s r : ℝ) :
    dirHilbert ε θ f (rot2 θ (s, r)) = hilbertReg ε (fun t : ℝ => f (rot2 θ (t, r))) s := by
  unfold dirHilbert; rw [← rot2_symm, (rot2 θ).symm_apply_apply]

/-- Uniform `L^p(ℝ²)` bound for `dirHilbert ε θ` for all `1 < p < ∞`, `ε > 0`, `θ ∈ ℝ`. -/
theorem dirHilbert_lp_le {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (θ : ℝ) {f : ℝ × ℝ → ℝ}, Continuous f →
      Integrable (fun x : ℝ × ℝ => |f x| ^ p) →
      Integrable (fun x : ℝ × ℝ => |dirHilbert ε θ f x| ^ p) ∧
      ∫ x : ℝ × ℝ, |dirHilbert ε θ f x| ^ p ≤ C * ∫ x : ℝ × ℝ, |f x| ^ p := by
  obtain ⟨C, hC, h1d⟩ := hilbertReg_lp_le_of_integrable hp1
  refine ⟨C, hC, fun {ε} hε θ {f} hf_cont hfp_int => ?_⟩
  let g : ℝ × ℝ → ℝ := fun q => f (rot2 θ q)
  have hg_cont : Continuous g := hf_cont.comp (rot2 θ).toContinuousLinearEquiv.continuous
  have hgp_int : Integrable (fun q : ℝ × ℝ => |g q| ^ p) :=
    (measurePreserving_rot2 θ).integrable_comp_emb
      (rot2 θ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding |>.mpr hfp_int
  have hgp_eq : ∫ q : ℝ × ℝ, |g q| ^ p = ∫ x : ℝ × ℝ, |f x| ^ p :=
    (measurePreserving_rot2 θ).integral_comp
      (rot2 θ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding (fun x => |f x| ^ p)
  have hslice_int : ∀ᵐ r : ℝ ∂volume, Integrable (fun t : ℝ => |g (t, r)| ^ p) := hgp_int.prod_left_ae
  have hslice_bound : ∀ᵐ r : ℝ ∂volume,
      Integrable (fun s : ℝ => |hilbertReg ε (fun t => g (t, r)) s| ^ p) ∧
      ∫ s : ℝ, |hilbertReg ε (fun t => g (t, r)) s| ^ p ≤ C * ∫ t : ℝ, |g (t, r)| ^ p := by
    filter_upwards [hslice_int] with r hr
    obtain ⟨_, hi, hle⟩ := h1d hε (hg_cont.comp (continuous_id.prod_mk continuous_const)) hr
    exact ⟨hi, hle⟩
  have hH_meas : AEStronglyMeasurable (fun q : ℝ × ℝ => |dirHilbert ε θ f (rot2 θ q)| ^ p) volume := by
    have h1 : ∀ q : ℝ × ℝ, |dirHilbert ε θ f (rot2 θ q)| ^ p =
        |hilbertReg ε (fun t => g (t, q.2)) q.1| ^ p := fun ⟨s, r⟩ => by rw [dirHilbert_rot2]
    simp_rw [h1]
    let fn : ℕ → ℝ × ℝ → ℝ := fun n q =>
      hilbertReg ε (fun t => max 0 (min 1 ((n : ℝ) + 1 - |t|)) * g (t, q.2)) q.1
    have hfn_cont : ∀ n, Continuous (fn n) := fun n => by
      have hsub : Continuous (fun q : ℝ × ℝ => ∫ t : ℝ,
          ((q.1 - t) / ((q.1 - t) ^ 2 + ε ^ 2)) * (max 0 (min 1 ((n : ℝ) + 1 - |t|)) * g (t, q.2))) := by
        refine continuous_iff_continuousAt.2 fun q₀ => ?_
        have hcomp : IsCompact (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Metric.closedBall q₀.2 1) :=
          isCompact_Icc.prod (isCompact_closedBall _ _)
        obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
        let bd : ℝ → ℝ := (Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator (fun _ => (2 * ε)⁻¹ * max M 0)
        refine continuousAt_of_dominated (bound := bd) ?_ ?_ ?_ ?_
        · exact Eventually.of_forall fun q =>
            (((continuous_const.sub continuous_id).div
              (((continuous_const.sub continuous_id).pow 2).add continuous_const)
              (fun _ => by positivity)).mul
              ((continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))).mul
                (hg_cont.comp (continuous_id.prod_mk continuous_const)))).aestronglyMeasurable
        · filter_upwards [Metric.ball_mem_nhds q₀ zero_lt_one] with q hq
          refine ae_of_all _ fun t => ?_
          dsimp only [bd]
          by_cases ht : t ∈ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
          · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul, abs_mul]
            have hker : |(q.1 - t) / ((q.1 - t) ^ 2 + ε ^ 2)| ≤ (2 * ε)⁻¹ := by
              rw [abs_div, abs_of_pos (by positivity : 0 < (q.1 - t) ^ 2 + ε ^ 2), div_le_iff₀ (by positivity)]
              have h2 : 2 * ε * |q.1 - t| ≤ (q.1 - t) ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (|q.1 - t| - ε), sq_abs (q.1 - t)]
              rw [show |q.1 - t| = (2 * ε)⁻¹ * (2 * ε * |q.1 - t|) by field_simp [hε.ne']]
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
            have hq2 : q.2 ∈ Metric.closedBall q₀.2 1 := le_trans (le_max_right _ _) (Metric.mem_ball.mp hq).le
            have hgM : |g (t, q.2)| ≤ max M 0 := le_trans (by simpa [Real.norm_eq_abs] using hM (t, q.2) ⟨ht, hq2⟩) (le_max_left _ _)
            have hχ1 : |max 0 (min 1 ((n : ℝ) + 1 - |t|))| ≤ 1 := by
              rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)
            calc |(q.1 - t) / ((q.1 - t) ^ 2 + ε ^ 2)| * (|max 0 (min 1 ((n : ℝ) + 1 - |t|))| * |g (t, q.2)|)
                ≤ (2 * ε)⁻¹ * (1 * max M 0) := by gcongr
              _ = (2 * ε)⁻¹ * max M 0 := by rw [one_mul]
          · have hχ0 : max 0 (min 1 ((n : ℝ) + 1 - |t|)) = 0 := by
              simp only [mem_Icc, not_and_or, not_le] at ht
              refine max_eq_left (le_trans (min_le_right _ _) ?_)
              rcases ht with h | h
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            rw [Set.indicator_of_not_mem ht, hχ0, zero_mul, mul_zero, norm_zero]
        · exact (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)).integrable_indicator measurableSet_Icc
        · refine ae_of_all _ fun t =>
            (((continuous_fst.sub continuous_const).div
              (((continuous_fst.sub continuous_const).pow 2).add continuous_const)
              (fun _ => by positivity)).mul
              (continuous_const.mul (hg_cont.comp (continuous_const.prod_mk continuous_snd)))).continuousAt
      exact continuous_const.mul hsub
    have hae_lim : ∀ᵐ q : ℝ × ℝ ∂volume,
        Tendsto (fun n => |fn n q| ^ p) atTop (𝓝 (|hilbertReg ε (fun t => g (t, q.2)) q.1| ^ p)) := by
      have hprod_ae : ∀ᵐ q : ℝ × ℝ ∂volume, Integrable (fun t : ℝ => |g (t, q.2)| ^ p) := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_snd.ae hslice_int
      filter_upwards [hprod_ae] with q hq
      obtain ⟨hint_q, _, _⟩ := h1d hε (hg_cont.comp (continuous_id.prod_mk continuous_const)) hq
      have ht : Tendsto (fun n => fn n q) atTop (𝓝 (hilbertReg ε (fun t => g (t, q.2)) q.1)) := by
        unfold fn hilbertReg
        refine Tendsto.const_mul Real.pi⁻¹ ?_
        refine tendsto_integral_of_dominated_convergence
          (fun t => |(q.1 - t) / ((q.1 - t) ^ 2 + ε ^ 2) * g (t, q.2)|) ?_ (hint_q q.1).abs ?_ ?_
        · intro n
          exact (((continuous_const.sub continuous_id).div
            (((continuous_const.sub continuous_id).pow 2).add continuous_const)
            (fun _ => by positivity)).mul
            ((continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))).mul
              (hg_cont.comp (continuous_id.prod_mk continuous_const)))).aestronglyMeasurable
        · intro n; refine ae_of_all _ fun t => ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (le_max_left (0 : ℝ) (min 1 ((n : ℝ) + 1 - |t|))),
            mul_comm (max 0 _), ← mul_assoc]
          exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (max_le zero_le_one (min_le_left _ _))
        · refine ae_of_all _ fun t => Tendsto.const_mul _ ?_
          obtain ⟨N, hN⟩ := exists_nat_gt |t|
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hge : (1 : ℝ) ≤ (n : ℝ) + 1 - |t| := by have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
          simp [min_eq_left hge, max_eq_right zero_le_one]
      exact (continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).continuousAt.tendsto.comp ht
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ((hfn_cont n).abs.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable) hae_lim
  have hlint : ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (|dirHilbert ε θ f (rot2 θ q)| ^ p) ≤
      ENNReal.ofReal (C * ∫ x : ℝ × ℝ, |f x| ^ p) := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hH_meas.aemeasurable.ennreal_ofReal)]
    have h1 : ∫⁻ r : ℝ, ∫⁻ s : ℝ, ENNReal.ofReal (|dirHilbert ε θ f (rot2 θ (s, r))| ^ p) ≤
        ∫⁻ r : ℝ, ENNReal.ofReal (C * ∫ t : ℝ, |g (t, r)| ^ p) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hslice_bound] with r ⟨hi, hle⟩
      simp_rw [dirHilbert_rot2]
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal hle
    refine h1.trans_eq ?_
    have hint_r : Integrable (fun r : ℝ => C * ∫ t : ℝ, |g (t, r)| ^ p) := hgp_int.integral_prod_right.const_mul C
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
      (ae_of_all _ fun r => mul_nonneg hC.le (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)),
      integral_mul_left, ← integral_prod_symm _ hgp_int, ← Measure.volume_eq_prod, hgp_eq]
  have hint_rot : Integrable (fun q : ℝ × ℝ => |dirHilbert ε θ f (rot2 θ q)| ^ p) := by
    refine ⟨hH_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hint_x : Integrable (fun x : ℝ × ℝ => |dirHilbert ε θ f x| ^ p) :=
    (measurePreserving_rot2 θ).integrable_comp_emb
      (rot2 θ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding |>.mp hint_rot
  refine ⟨hint_x, ?_⟩
  rw [← (measurePreserving_rot2 θ).integral_comp
    (rot2 θ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding (fun x => |dirHilbert ε θ f x| ^ p),
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hint_rot (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
  exact hlint

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
