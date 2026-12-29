import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjRegSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjDefectSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectOutside.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay.Basic

open scoped ENNReal BigOperators
open MeasureTheory
open ImplicitAtlas.Full.EL
open FamilyDet

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectReg

/-! ### Weak derivative linearity on arbitrary sets `U` -/

private theorem integrableOn_mul_of_compactSupport {U : Set PlaneCoord} {f ψ : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ U) :
    IntegrableOn (fun x => f x * ψ x) U volume := by
  let K : Set PlaneCoord := tsupport ψ
  have hK_comp : IsCompact K := hψ_supp.isCompact
  have hK_closed : IsClosed K := isClosed_tsupport ψ
  have hfK : IntegrableOn f K volume := hf.integrableOn_compact_subset hψ_sub hK_comp
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hψ_cont.continuousOn
  have hC' : ∀ x, ‖ψ x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ K
    · exact le_trans (hC x hx) (le_max_left _ _)
    · have h0 : ψ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport ψ hne)
      simp [h0]
  have hmulK : Integrable (fun x => ψ x * f x) (volume.restrict K) :=
    hfK.bdd_mul hψ_cont.aestronglyMeasurable ⟨max C 0, hC'⟩
  have hmulK' : IntegrableOn (fun x => f x * ψ x) K volume :=
    hmulK.congr (Filter.Eventually.of_forall fun x => mul_comm (ψ x) (f x))
  have hind : Integrable (K.indicator (fun x => f x * ψ x)) volume :=
    (integrable_indicator_iff hK_closed.measurableSet).mpr hmulK'
  have heq : K.indicator (fun x => f x * ψ x) = fun x => f x * ψ x := by
    ext x
    by_cases hx : x ∈ K
    · simp [Set.indicator_of_mem hx]
    · have h0 : ψ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport ψ hne)
      simp [Set.indicator_of_not_mem hx, h0]
  rw [heq] at hind
  exact hind.integrableOn

private theorem test_fderiv_props {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    Continuous (fun x => (fderiv ℝ φ x) v) ∧
      HasCompactSupport (fun x => (fderiv ℝ φ x) v) ∧
      tsupport (fun x => (fderiv ℝ φ x) v) ⊆ U := by
  have hcont : Continuous (fun x => (fderiv ℝ φ x) v) :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have hsupp_sub : Function.support (fun x => (fderiv ℝ φ x) v) ⊆ tsupport φ := by
    intro x hx
    by_contra hx'
    have hopen : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
    have hev : φ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hx'] with y hy
      by_contra hne
      exact hy (subset_tsupport φ hne)
    have hfd : fderiv ℝ φ x = fderiv ℝ (fun _ => (0 : ℝ)) x := hev.fderiv_eq
    have hzero : (fderiv ℝ φ x) v = 0 := by
      rw [hfd, fderiv_const]
      simp
    exact hx hzero
  have htsupp_sub : tsupport (fun x => (fderiv ℝ φ x) v) ⊆ tsupport φ :=
    closure_minimal hsupp_sub (isClosed_tsupport φ)
  have hcomp : HasCompactSupport (fun x => (fderiv ℝ φ x) v) :=
    IsCompact.of_isClosed_subset hφ.2.1.isCompact (isClosed_tsupport _) htsupp_sub
  exact ⟨hcont, hcomp, htsupp_sub.trans hφ.2.2⟩

private theorem chartWeakDeriv_zero (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) := by
  refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => ?_⟩
  simp

private theorem chartWeakDeriv_add {U : Set PlaneCoord} {v : PlaneCoord}
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  obtain ⟨hd_cont, hd_comp, hd_sub⟩ := test_fderiv_props hφ v
  have hφ_cont : Continuous φ := (hφ.1 0).continuous
  have hint_f₁ := integrableOn_mul_of_compactSupport h₁.1 hd_cont hd_comp hd_sub
  have hint_f₂ := integrableOn_mul_of_compactSupport h₂.1 hd_cont hd_comp hd_sub
  have hint_g₁ := integrableOn_mul_of_compactSupport h₁.2.1 hφ_cont hφ.2.1 hφ.2.2
  have hint_g₂ := integrableOn_mul_of_compactSupport h₂.2.1 hφ_cont hφ.2.1 hφ.2.2
  have hL : (∫ x in U, (f₁ x + f₂ x) * (fderiv ℝ φ x) v) =
      (∫ x in U, f₁ x * (fderiv ℝ φ x) v) + (∫ x in U, f₂ x * (fderiv ℝ φ x) v) := by
    simp_rw [add_mul]
    exact integral_add hint_f₁ hint_f₂
  have hR : (∫ x in U, (g₁ x + g₂ x) * φ x) =
      (∫ x in U, g₁ x * φ x) + (∫ x in U, g₂ x * φ x) := by
    simp_rw [add_mul]
    exact integral_add hint_g₁ hint_g₂
  rw [hL, hR, h₁.2.2 φ hφ, h₂.2.2 φ hφ, neg_add]

private theorem locallyIntegrableOn_const_mul {U : Set PlaneCoord} (c : ℝ) {f : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun x => c * f x) U volume := fun x hx => by
  rcases hf x hx with ⟨s, hs, hint⟩
  exact ⟨s, hs, hint.const_mul c⟩

private theorem chartWeakDeriv_smul {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun x => c * f x) (fun x => c * g x) := by
  refine ⟨locallyIntegrableOn_const_mul c h.1, locallyIntegrableOn_const_mul c h.2.1, fun φ hφ => ?_⟩
  have hL : (∫ x in U, (c * f x) * (fderiv ℝ φ x) v) =
      c * (∫ x in U, f x * (fderiv ℝ φ x) v) := by
    simp_rw [mul_assoc]
    exact integral_mul_left c _
  have hR : (∫ x in U, (c * g x) * φ x) = c * (∫ x in U, g x * φ x) := by
    simp_rw [mul_assoc]
    exact integral_mul_left c _
  rw [hL, hR, h.2.2 φ hφ, mul_neg]

private theorem chartWeakDerivWord_zero (U : Set PlaneCoord) (w : List PlaneCoord) :
    chartWeakDerivWord U w (fun _ => 0) (fun _ => 0) := by
  induction w with
  | nil => exact Filter.EventuallyEq.rfl
  | cons v w ih => exact ⟨fun _ => 0, ih, chartWeakDeriv_zero U v⟩

private theorem chartWeakDerivWord_add {U : Set PlaneCoord} {w : List PlaneCoord}
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDerivWord U w f₁ g₁) (h₂ : chartWeakDerivWord U w f₂ g₂) :
    chartWeakDerivWord U w (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  induction w generalizing g₁ g₂ with
  | nil => exact h₁.add h₂
  | cons v w ih =>
    rcases h₁ with ⟨h₁', hw₁, hd₁⟩
    rcases h₂ with ⟨h₂', hw₂, hd₂⟩
    exact ⟨fun x => h₁' x + h₂' x, ih hw₁ hw₂, chartWeakDeriv_add hd₁ hd₂⟩

private theorem chartWeakDerivWord_smul {U : Set PlaneCoord} {w : List PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDerivWord U w f g) :
    chartWeakDerivWord U w (fun x => c * f x) (fun x => c * g x) := by
  induction w generalizing g with
  | nil => exact h.fun_comp (c * ·)
  | cons v w ih =>
    rcases h with ⟨h', hw, hd⟩
    exact ⟨fun x => c * h' x, ih hw, chartWeakDeriv_smul c hd⟩

/-! ### `W^{k,2}` Sobolev norm linearity and triangle inequality -/

private theorem hasChartWeakJet_zero (U : Set PlaneCoord) (k : ℕ) :
    HasChartWeakJet U k 2 (fun _ => 0) (fun _ _ => 0) := fun _ _ =>
  ⟨chartWeakDerivWord_zero U _, Memℒp.zero⟩

private theorem hasChartWeakJet_add {U : Set PlaneCoord} {k : ℕ}
    {f₁ f₂ : PlaneCoord → ℝ} {G₁ G₂ : ℕ × ℕ → PlaneCoord → ℝ}
    (h₁ : HasChartWeakJet U k 2 f₁ G₁) (h₂ : HasChartWeakJet U k 2 f₂ G₂) :
    HasChartWeakJet U k 2 (fun x => f₁ x + f₂ x) (fun ab x => G₁ ab x + G₂ ab x) := fun ab hab =>
  ⟨chartWeakDerivWord_add (h₁ ab hab).1 (h₂ ab hab).1, (h₁ ab hab).2.add (h₂ ab hab).2⟩

private theorem hasChartWeakJet_smul {U : Set PlaneCoord} {k : ℕ} (c : ℝ)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (h : HasChartWeakJet U k 2 f G) :
    HasChartWeakJet U k 2 (fun x => c * f x) (fun ab x => c * G ab x) := fun ab hab =>
  ⟨chartWeakDerivWord_smul c (h ab hab).1, (h ab hab).2.const_mul c⟩

private theorem chartJetNormPow_lt_top {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k 2 f G) :
    chartJetNormPow U k 2 G < ⊤ := by
  unfold chartJetNormPow
  rw [ENNReal.sum_lt_top]
  intro ab hab
  have hmem := (hG ab hab).2
  have hlt := hmem.eLpNorm_lt_top
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)] at hlt
  rw [h2] at hlt ⊢
  have hpow : ((∫⁻ x in U, ‖G ab x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
  simpa only [enorm_eq_nnnorm] using hpow

private theorem chartSobolevENorm_lt_top {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) :
    chartSobolevENorm U k 2 f < ⊤ := by
  rcases hf with ⟨G, hG⟩
  have hle : chartSobolevNormPow U k 2 f ≤ chartJetNormPow U k 2 G :=
    iInf₂_le G hG
  have hlt : chartSobolevNormPow U k 2 f < ⊤ := lt_of_le_of_lt hle (chartJetNormPow_lt_top hG)
  unfold chartSobolevENorm
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private theorem chartSobolevNorm_zero (U : Set PlaneCoord) (k : ℕ) :
    chartSobolevNorm U k 2 (fun _ => 0) = 0 := by
  have hpow : chartSobolevNormPow U k 2 (fun _ => 0) = 0 := by
    apply le_antisymm _ (zero_le _)
    calc
      chartSobolevNormPow U k 2 (fun _ => 0)
          ≤ chartJetNormPow U k 2 (fun _ _ => 0) :=
            iInf₂_le (fun _ _ => 0) (hasChartWeakJet_zero U k)
      _ = 0 := by
            unfold chartJetNormPow
            refine Finset.sum_eq_zero fun ab _ => ?_
            have h2' : (2 : ℝ≥0∞).toReal = 2 := by norm_num
            simp only [h2', nnnorm_zero, ENNReal.coe_zero,
              ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), lintegral_zero]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  unfold chartSobolevNorm chartSobolevENorm
  rw [hpow, h2, ENNReal.zero_rpow_of_pos (by norm_num)]
  simp

private theorem chartSobolevNorm_smul_le {U : Set PlaneCoord} {k : ℕ} (c : ℝ)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    chartSobolevNorm U k 2 (fun x => c * f x) ≤ |c| * chartSobolevNorm U k 2 f := by
  by_cases hc : c = 0
  · subst hc
    simp [chartSobolevNorm_zero]
  have hc_ne : (‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≠ 0 := by
    have h1 : (‖c‖₊ : ℝ≥0∞) ≠ 0 := by simpa using hc
    exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr h1) (by norm_num)).ne'
  have hc_top : (‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.coe_ne_top
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hpow_inv : ((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * chartSobolevNormPow U k 2 (fun x => c * f x) ≤
      chartSobolevNormPow U k 2 f := by
    refine le_iInf fun G => le_iInf fun hG => ?_
    have hle : chartSobolevNormPow U k 2 (fun x => c * f x) ≤
        (‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) * chartJetNormPow U k 2 G := by
      calc
        chartSobolevNormPow U k 2 (fun x => c * f x)
            ≤ chartJetNormPow U k 2 (fun ab x => c * G ab x) :=
              iInf₂_le (fun ab x => c * G ab x) (hasChartWeakJet_smul c hG)
        _ = (‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) * chartJetNormPow U k 2 G := by
              unfold chartJetNormPow
              rw [h2, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ab _ => ?_
              rw [← lintegral_const_mul' _ _ hc_top]
              refine lintegral_congr fun x => ?_
              rw [nnnorm_mul, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    calc
      ((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * chartSobolevNormPow U k 2 (fun x => c * f x)
          ≤ ((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * ((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) * chartJetNormPow U k 2 G) :=
            mul_le_mul_left' hle _
      _ = (((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * (‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ)) * chartJetNormPow U k 2 G := by
            rw [mul_assoc]
      _ = chartJetNormPow U k 2 G := by
            rw [ENNReal.inv_mul_cancel hc_ne hc_top, one_mul]
  have hpow : chartSobolevNormPow U k 2 (fun x => c * f x) ≤
      (‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) * chartSobolevNormPow U k 2 f := by
    calc
      chartSobolevNormPow U k 2 (fun x => c * f x)
          = ((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) * ((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ))⁻¹) *
              chartSobolevNormPow U k 2 (fun x => c * f x) := by
                rw [ENNReal.mul_inv_cancel hc_ne hc_top, one_mul]
      _ = (‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) *
            (((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * chartSobolevNormPow U k 2 (fun x => c * f x)) := by
              rw [mul_assoc]
      _ ≤ (‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) * chartSobolevNormPow U k 2 f :=
            mul_le_mul_left' hpow_inv _
  have hen : chartSobolevENorm U k 2 (fun x => c * f x) ≤
      (‖c‖₊ : ℝ≥0∞) * chartSobolevENorm U k 2 f := by
    unfold chartSobolevENorm
    rw [h2]
    calc
      chartSobolevNormPow U k 2 (fun x => c * f x) ^ (1 / 2 : ℝ)
          ≤ ((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ) * chartSobolevNormPow U k 2 f) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hpow (by norm_num)
      _ = ((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            chartSobolevNormPow U k 2 f ^ (1 / 2 : ℝ) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = (‖c‖₊ : ℝ≥0∞) * chartSobolevNormPow U k 2 f ^ (1 / 2 : ℝ) := by
            rw [← ENNReal.rpow_mul]
            norm_num
  have hfin : chartSobolevENorm U k 2 f ≠ ⊤ := (chartSobolevENorm_lt_top hf).ne
  have hmul_ne : (‖c‖₊ : ℝ≥0∞) * chartSobolevENorm U k 2 f ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
  unfold chartSobolevNorm
  calc
    (chartSobolevENorm U k 2 (fun x => c * f x)).toReal
        ≤ ((‖c‖₊ : ℝ≥0∞) * chartSobolevENorm U k 2 f).toReal :=
          ENNReal.toReal_mono hmul_ne hen
    _ = ((‖c‖₊ : ℝ≥0∞)).toReal * (chartSobolevENorm U k 2 f).toReal :=
          ENNReal.toReal_mul
    _ = |c| * (chartSobolevENorm U k 2 f).toReal := by
          rw [ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs]

private theorem sq_sum_add_le {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, (a i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, (b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : ∑ i ∈ s, a i * b i ≤
      Real.sqrt (∑ i ∈ s, (a i) ^ 2) * Real.sqrt (∑ i ∈ s, (b i) ^ 2) := by
    have hnonneg : 0 ≤ ∑ i ∈ s, a i * b i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)
    have hsq : (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s a b
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnonneg, Real.sqrt_mul hA] at this
  have hsum : ∑ i ∈ s, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2)) ^ 2 := by
    have hexp : ∑ i ∈ s, (a i + b i) ^ 2 =
        (∑ i ∈ s, (a i) ^ 2) + 2 * (∑ i ∈ s, a i * b i) + (∑ i ∈ s, (b i) ^ 2) := by
      simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    linarith
  calc
    Real.sqrt (∑ i ∈ s, (a i + b i) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (∑ i ∈ s, (a i) ^ 2) + Real.sqrt (∑ i ∈ s, (b i) ^ 2) :=
          Real.sqrt_sq (by positivity)

private theorem chartSobolevNorm_add_le {U : Set PlaneCoord} {k : ℕ}
    {f₁ f₂ : PlaneCoord → ℝ} (hf₁ : IsChartSobolev U k 2 f₁) (hf₂ : IsChartSobolev U k 2 f₂) :
    chartSobolevNorm U k 2 (fun x => f₁ x + f₂ x) ≤
      chartSobolevNorm U k 2 f₁ + chartSobolevNorm U k 2 f₂ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hen : chartSobolevENorm U k 2 (fun x => f₁ x + f₂ x) ≤
      chartSobolevENorm U k 2 f₁ + chartSobolevENorm U k 2 f₂ := by
    have hstep : ∀ G₁ (hG₁ : HasChartWeakJet U k 2 f₁ G₁) G₂ (hG₂ : HasChartWeakJet U k 2 f₂ G₂),
        chartSobolevENorm U k 2 (fun x => f₁ x + f₂ x) ≤
          (chartJetNormPow U k 2 G₁) ^ (1 / 2 : ℝ) + (chartJetNormPow U k 2 G₂) ^ (1 / 2 : ℝ) := by
      intro G₁ hG₁ G₂ hG₂
      have hjet : chartSobolevENorm U k 2 (fun x => f₁ x + f₂ x) ≤
          (chartJetNormPow U k 2 (fun ab x => G₁ ab x + G₂ ab x)) ^ (1 / 2 : ℝ) := by
        unfold chartSobolevENorm
        rw [h2]
        exact ENNReal.rpow_le_rpow
          (iInf₂_le (fun ab x => G₁ ab x + G₂ ab x) (hasChartWeakJet_add hG₁ hG₂)) (by norm_num)
      refine le_trans hjet ?_
      let μ := volume.restrict U
      let a : ℕ × ℕ → ℝ := fun ab => (eLpNorm (G₁ ab) 2 μ).toReal
      let b : ℕ × ℕ → ℝ := fun ab => (eLpNorm (G₂ ab) 2 μ).toReal
      have ha_fin : ∀ ab ∈ chartMultiIndices k, eLpNorm (G₁ ab) 2 μ ≠ ⊤ :=
        fun ab hab => (hG₁ ab hab).2.eLpNorm_lt_top.ne
      have hb_fin : ∀ ab ∈ chartMultiIndices k, eLpNorm (G₂ ab) 2 μ ≠ ⊤ :=
        fun ab hab => (hG₂ ab hab).2.eLpNorm_lt_top.ne
      have hterm : ∀ ab ∈ chartMultiIndices k,
          ∫⁻ x in U, (‖G₁ ab x + G₂ ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
            ENNReal.ofReal ((a ab + b ab) ^ 2) := by
        intro ab hab
        have htri : eLpNorm (fun x => G₁ ab x + G₂ ab x) 2 μ ≤
            eLpNorm (G₁ ab) 2 μ + eLpNorm (G₂ ab) 2 μ :=
          eLpNorm_add_le (hG₁ ab hab).2.aestronglyMeasurable (hG₂ ab hab).2.aestronglyMeasurable
            (by norm_num)
        have hsq : (eLpNorm (fun x => G₁ ab x + G₂ ab x) 2 μ) ^ (2 : ℝ) ≤
            (eLpNorm (G₁ ab) 2 μ + eLpNorm (G₂ ab) 2 μ) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow htri (by norm_num)
        have hlhs : (eLpNorm (fun x => G₁ ab x + G₂ ab x) 2 μ) ^ (2 : ℝ) =
            ∫⁻ x in U, (‖G₁ ab x + G₂ ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2, ← ENNReal.rpow_mul]
          norm_num
          rfl
        rw [← hlhs]
        refine le_trans hsq ?_
        rw [← ENNReal.ofReal_toReal (ha_fin ab hab), ← ENNReal.ofReal_toReal (hb_fin ab hab),
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.rpow_two, ← ENNReal.ofReal_pow (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      have hsum_le : chartJetNormPow U k 2 (fun ab x => G₁ ab x + G₂ ab x) ≤
          ENNReal.ofReal (∑ ab ∈ chartMultiIndices k, (a ab + b ab) ^ 2) := by
        unfold chartJetNormPow
        rw [h2, ENNReal.ofReal_sum_of_nonneg (fun ab _ => sq_nonneg _)]
        exact Finset.sum_le_sum hterm
      have hG₁_eq : chartJetNormPow U k 2 G₁ =
          ENNReal.ofReal (∑ ab ∈ chartMultiIndices k, (a ab) ^ 2) := by
        unfold chartJetNormPow
        rw [h2, ENNReal.ofReal_sum_of_nonneg (fun ab _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have h1 : (eLpNorm (G₁ ab) 2 μ) ^ (2 : ℝ) =
            ∫⁻ x in U, (‖G₁ ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2, ← ENNReal.rpow_mul]
          norm_num
          rfl
        rw [← h1, ← ENNReal.ofReal_toReal (ha_fin ab hab), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      have hG₂_eq : chartJetNormPow U k 2 G₂ =
          ENNReal.ofReal (∑ ab ∈ chartMultiIndices k, (b ab) ^ 2) := by
        unfold chartJetNormPow
        rw [h2, ENNReal.ofReal_sum_of_nonneg (fun ab _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun ab hab => ?_
        have h1 : (eLpNorm (G₂ ab) 2 μ) ^ (2 : ℝ) =
            ∫⁻ x in U, (‖G₂ ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2, ← ENNReal.rpow_mul]
          norm_num
          rfl
        rw [← h1, ← ENNReal.ofReal_toReal (hb_fin ab hab), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      have hsqrt_le := sq_sum_add_le (chartMultiIndices k) a b
        (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg)
      calc
        (chartJetNormPow U k 2 (fun ab x => G₁ ab x + G₂ ab x)) ^ (1 / 2 : ℝ)
            ≤ (ENNReal.ofReal (∑ ab ∈ chartMultiIndices k, (a ab + b ab) ^ 2)) ^ (1 / 2 : ℝ) :=
              ENNReal.rpow_le_rpow hsum_le (by norm_num)
        _ = ENNReal.ofReal (Real.sqrt (∑ ab ∈ chartMultiIndices k, (a ab + b ab) ^ 2)) := by
              rw [Real.sqrt_eq_rpow,
                ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (by norm_num)]
        _ ≤ ENNReal.ofReal (Real.sqrt (∑ ab ∈ chartMultiIndices k, (a ab) ^ 2) +
              Real.sqrt (∑ ab ∈ chartMultiIndices k, (b ab) ^ 2)) :=
              ENNReal.ofReal_le_ofReal hsqrt_le
        _ = ENNReal.ofReal (Real.sqrt (∑ ab ∈ chartMultiIndices k, (a ab) ^ 2)) +
              ENNReal.ofReal (Real.sqrt (∑ ab ∈ chartMultiIndices k, (b ab) ^ 2)) :=
              ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = (chartJetNormPow U k 2 G₁) ^ (1 / 2 : ℝ) + (chartJetNormPow U k 2 G₂) ^ (1 / 2 : ℝ) := by
              rw [hG₁_eq, hG₂_eq, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (by norm_num),
                ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                  (by norm_num)]
    have hinf : ∀ G₁ (hG₁ : HasChartWeakJet U k 2 f₁ G₁),
        chartSobolevENorm U k 2 (fun x => f₁ x + f₂ x) ≤
          (chartJetNormPow U k 2 G₁) ^ (1 / 2 : ℝ) + chartSobolevENorm U k 2 f₂ := by
      intro G₁ hG₁
      unfold chartSobolevENorm chartSobolevNormPow
      rw [h2]
      have hr : (⨅ G₂, ⨅ (_ : HasChartWeakJet U k 2 f₂ G₂), chartJetNormPow U k 2 G₂) ^ (1 / 2 : ℝ) =
          ⨅ G₂, ⨅ (_ : HasChartWeakJet U k 2 f₂ G₂), (chartJetNormPow U k 2 G₂) ^ (1 / 2 : ℝ) := by
        apply le_antisymm
        · exact le_iInf fun G₂ => le_iInf fun hG₂ =>
            ENNReal.rpow_le_rpow (iInf₂_le G₂ hG₂) (by norm_num)
        · have hle : ∀ G₂ (hG₂ : HasChartWeakJet U k 2 f₂ G₂),
              (⨅ G₂', ⨅ (_ : HasChartWeakJet U k 2 f₂ G₂'),
                (chartJetNormPow U k 2 G₂') ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
                chartJetNormPow U k 2 G₂ := by
            intro G₂ hG₂
            calc
              (⨅ G₂', ⨅ (_ : HasChartWeakJet U k 2 f₂ G₂'),
                  (chartJetNormPow U k 2 G₂') ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
                  ≤ ((chartJetNormPow U k 2 G₂) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
                    ENNReal.rpow_le_rpow (iInf₂_le G₂ hG₂) (by norm_num)
              _ = chartJetNormPow U k 2 G₂ := by
                    rw [← ENNReal.rpow_mul]; norm_num
          have hle' := le_iInf fun G₂ => le_iInf fun hG₂ => hle G₂ hG₂
          have hpow' := ENNReal.rpow_le_rpow hle' (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hpow'
          exact hpow'
      rw [hr, ENNReal.add_iInf]
      refine le_iInf fun G₂ => ?_
      rw [ENNReal.add_iInf]
      exact le_iInf fun hG₂ => hstep G₁ hG₁ G₂ hG₂
    unfold chartSobolevENorm chartSobolevNormPow
    rw [h2]
    have hl : (⨅ G₁, ⨅ (_ : HasChartWeakJet U k 2 f₁ G₁), chartJetNormPow U k 2 G₁) ^ (1 / 2 : ℝ) =
        ⨅ G₁, ⨅ (_ : HasChartWeakJet U k 2 f₁ G₁), (chartJetNormPow U k 2 G₁) ^ (1 / 2 : ℝ) := by
      apply le_antisymm
      · exact le_iInf fun G₁ => le_iInf fun hG₁ =>
          ENNReal.rpow_le_rpow (iInf₂_le G₁ hG₁) (by norm_num)
      · have hle : ∀ G₁ (hG₁ : HasChartWeakJet U k 2 f₁ G₁),
            (⨅ G₁', ⨅ (_ : HasChartWeakJet U k 2 f₁ G₁'),
              (chartJetNormPow U k 2 G₁') ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤
              chartJetNormPow U k 2 G₁ := by
          intro G₁ hG₁
          calc
            (⨅ G₁', ⨅ (_ : HasChartWeakJet U k 2 f₁ G₁'),
                (chartJetNormPow U k 2 G₁') ^ (1 / 2 : ℝ)) ^ (2 : ℝ)
                ≤ ((chartJetNormPow U k 2 G₁) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
                  ENNReal.rpow_le_rpow (iInf₂_le G₁ hG₁) (by norm_num)
            _ = chartJetNormPow U k 2 G₁ := by
                  rw [← ENNReal.rpow_mul]; norm_num
        have hle' := le_iInf fun G₁ => le_iInf fun hG₁ => hle G₁ hG₁
        have hpow' := ENNReal.rpow_le_rpow hle' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hpow'
        exact hpow'
    rw [hl, ENNReal.iInf_add]
    refine le_iInf fun G₁ => ?_
    rw [ENNReal.iInf_add]
    exact le_iInf fun hG₁ => hinf G₁ hG₁
  have hfin₁ : chartSobolevENorm U k 2 f₁ ≠ ⊤ := (chartSobolevENorm_lt_top hf₁).ne
  have hfin₂ : chartSobolevENorm U k 2 f₂ ≠ ⊤ := (chartSobolevENorm_lt_top hf₂).ne
  unfold chartSobolevNorm
  calc
    (chartSobolevENorm U k 2 (fun x => f₁ x + f₂ x)).toReal
        ≤ (chartSobolevENorm U k 2 f₁ + chartSobolevENorm U k 2 f₂).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩) hen
    _ = (chartSobolevENorm U k 2 f₁).toReal + (chartSobolevENorm U k 2 f₂).toReal :=
          ENNReal.toReal_add hfin₁ hfin₂

private theorem isChartSobolevVec_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Set PlaneCoord) (k : ℕ) :
    IsChartSobolevVec U k 2 (fun _ (_ : ι) => (0 : ℝ)) :=
  fun _ => ⟨fun _ _ => 0, hasChartWeakJet_zero U k⟩

private theorem isChartSobolevVec_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set PlaneCoord} {k : ℕ} {f g : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U k 2 f) (hg : IsChartSobolevVec U k 2 g) :
    IsChartSobolevVec U k 2 (fun x => f x + g x) := fun i => by
  rcases hf i with ⟨G₁, hG₁⟩
  rcases hg i with ⟨G₂, hG₂⟩
  exact ⟨fun ab x => G₁ ab x + G₂ ab x, hasChartWeakJet_add hG₁ hG₂⟩

private theorem isChartSobolevVec_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set PlaneCoord} {k : ℕ} (c : ℝ) {f : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U k 2 f) :
    IsChartSobolevVec U k 2 (fun x => c • f x) := fun i => by
  rcases hf i with ⟨G, hG⟩
  exact ⟨fun ab x => c * G ab x, hasChartWeakJet_smul c hG⟩

private theorem chartSobolevNormVec_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (U : Set PlaneCoord) (k : ℕ) (s : Finset α) (c : α → ℝ) (f : α → PlaneCoord → ι → ℝ)
    (hf : ∀ a ∈ s, IsChartSobolevVec U k 2 (f a)) :
    IsChartSobolevVec U k 2 (fun x => ∑ a ∈ s, c a • f a x) ∧
      chartSobolevNormVec U k 2 (fun x => ∑ a ∈ s, c a • f a x) ≤
        ∑ a ∈ s, |c a| * chartSobolevNormVec U k 2 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using isChartSobolevVec_zero (ι := ι) U k, ?_⟩
    unfold chartSobolevNormVec
    simp [chartSobolevNorm_zero]
  | @insert a s ha ih =>
    have hfa : IsChartSobolevVec U k 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, IsChartSobolevVec U k 2 (f b) :=
      fun b hb => hf b (Finset.mem_insert_of_mem hb)
    obtain ⟨hsob_s, hnorm_s⟩ := ih hfs
    have hsob_a : IsChartSobolevVec U k 2 (fun x => c a • f a x) :=
      isChartSobolevVec_smul (c a) hfa
    have hsob_all : IsChartSobolevVec U k 2
        (fun x => ∑ b ∈ insert a s, c b • f b x) := by
      simpa [Finset.sum_insert ha] using isChartSobolevVec_add hsob_a hsob_s
    refine ⟨hsob_all, ?_⟩
    calc
      chartSobolevNormVec U k 2 (fun x => ∑ b ∈ insert a s, c b • f b x)
          = ∑ i : ι, chartSobolevNorm U k 2
              (fun x => c a * f a x i + (∑ b ∈ s, c b • f b x) i) := by
                unfold chartSobolevNormVec
                refine Finset.sum_congr rfl fun i _ => ?_
                congr 1; ext x
                simp [Finset.sum_insert ha]
      _ ≤ ∑ i : ι, (chartSobolevNorm U k 2 (fun x => c a * f a x i) +
            chartSobolevNorm U k 2 (fun x => (∑ b ∈ s, c b • f b x) i)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact chartSobolevNorm_add_le (hsob_a i) (hsob_s i)
      _ = (∑ i : ι, chartSobolevNorm U k 2 (fun x => c a * f a x i)) +
            chartSobolevNormVec U k 2 (fun x => ∑ b ∈ s, c b • f b x) := by
              rw [Finset.sum_add_distrib]; rfl
      _ ≤ |c a| * chartSobolevNormVec U k 2 (f a) +
            ∑ b ∈ s, |c b| * chartSobolevNormVec U k 2 (f b) := by
              refine add_le_add ?_ hnorm_s
              unfold chartSobolevNormVec
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun i _ => chartSobolevNorm_smul_le (c a) (hfa i)
      _ = ∑ b ∈ insert a s, |c b| * chartSobolevNormVec U k 2 (f b) := by
              rw [Finset.sum_insert ha]

/-! ### Linearity of `stabilizedValue ∘ preglueKernel` and target realization -/

private theorem rel_sum {T : FloerTarget} {p r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p r k δ) {α : Type*} (s : Finset α)
    (y : α → m.Y) (η : α → PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (h : ∀ a ∈ s, m.tgt.rel (y a) (η a)) :
    m.tgt.rel (∑ a ∈ s, y a) (fun z => ∑ a ∈ s, η a z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨t, ht⟩ := m.tgt.isRealization.exists_rep 0
    have h0 := m.tgt.isRealization.rel_smul 0 0 t ht
    simpa using h0
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have hadd := m.tgt.isRealization.rel_add _ _ _ _ h1 h2
    have hfun : (η a + fun z => ∑ b ∈ s, η b z) = fun z => ∑ b ∈ insert a s, η b z := by
      ext z v
      simp [Finset.sum_insert ha]
    rw [Finset.sum_insert ha]
    rwa [hfun] at hadd

private theorem exists_finBasis_coord_bound (K : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K]
    [FiniteDimensional ℝ K] :
    ∃ (n : ℕ) (b : Basis (Fin n) ℝ K) (C_b : ℝ), 0 < C_b ∧
      ∀ x : K, ∑ i : Fin n, |b.repr x i| ≤ C_b * ‖x‖ := by
  let b := Module.finBasis ℝ K
  let n := Module.finrank ℝ K
  let coordCLM : Fin n → K →L[ℝ] ℝ := fun i =>
    { toLinearMap := b.coord i
      cont := LinearMap.continuous_of_finiteDimensional (b.coord i) }
  let C_b : ℝ := 1 + ∑ i : Fin n, ‖coordCLM i‖
  have hCb_def : C_b = 1 + ∑ i : Fin n, ‖coordCLM i‖ := rfl
  have hCb_pos : 0 < C_b := by
    have hsum : 0 ≤ ∑ i : Fin n, ‖coordCLM i‖ :=
      Finset.sum_nonneg fun i _ => ContinuousLinearMap.opNorm_nonneg (coordCLM i)
    linarith
  refine ⟨n, b, C_b, hCb_pos, fun x => ?_⟩
  have h1 : ∑ i : Fin n, |b.repr x i| ≤ (∑ i : Fin n, ‖coordCLM i‖) * ‖x‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [coordCLM, Real.norm_eq_abs] using (coordCLM i).le_opNorm x
  have h2 : 0 ≤ ‖x‖ := norm_nonneg x
  nlinarith

set_option maxHeartbeats 800000 in
/-- Main theorem: `FloerGluingPreglueDefectReg` follows from `FloerGluingPreglueDefectOutside`
and `FloerGluingPreglueDefectDecay` by taking a finite basis of the stabilized kernel product,
preserving both the `W^{k,2}` regularity witness and the norm decay estimate. -/
theorem proved : FloerGluingPreglueDefectReg := by
  intro T p q r k δ m₁ m₂ hmatch A C₁ C₂ δ_err hδ_err
  let K := stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op C₁.L) :=
    stabilized_finite m₁.op C₁.L m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op C₂.L) :=
    stabilized_finite m₂.op C₂.L m₂.fredholm
  haveI : FiniteDimensional ℝ K := inferInstance
  obtain ⟨n, b, C_b, hCb_pos, hcoord_le⟩ := exists_finBasis_coord_bound K
  have hε_pos : 0 < δ_err / C_b := div_pos hδ_err hCb_pos
  have hout : ∀ i : Fin n, ∃ L_out : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → L_out ≤ L →
      ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
        (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
        IsGluedStab d C₁ C₂ L₃ e →
        ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
          d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L (b i))) η ∧
          (∀ y : PlaneCoord, 2 < |y 1| → η y = 0) :=
    fun i => SurjDefectOutside.proved m₁ m₂ hmatch A C₁ C₂ (b i)
  have hdec : ∀ i : Fin n, ∃ L_dec : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → L_dec ≤ L →
      ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
        (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
        IsGluedStab d C₁ C₂ L₃ e →
        ∀ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
          d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L (b i))) η →
          IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A η) ∧
          gluingNeckFormNorm d A η ≤ δ_err / C_b :=
    fun i => SurjDefectDecay.proved m₁ m₂ hmatch A C₁ C₂ (b i) (δ_err / C_b) hε_pos
  choose L_out hL_out using hout
  choose L_dec hL_dec using hdec
  refine ⟨∑ i : Fin n, (|L_out i| + |L_dec i|), ?_⟩
  intro L d hd hL L₃ e hstab x
  have hLi_out : ∀ i : Fin n, L_out i ≤ L := fun i => by
    have h1 : |L_out i| + |L_dec i| ≤ ∑ j : Fin n, (|L_out j| + |L_dec j|) :=
      Finset.single_le_sum (f := fun j => |L_out j| + |L_dec j|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    linarith [le_abs_self (L_out i), abs_nonneg (L_dec i)]
  have hLi_dec : ∀ i : Fin n, L_dec i ≤ L := fun i => by
    have h1 : |L_out i| + |L_dec i| ≤ ∑ j : Fin n, (|L_out j| + |L_dec j|) :=
      Finset.single_le_sum (f := fun j => |L_out j| + |L_dec j|)
        (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
    linarith [le_abs_self (L_dec i), abs_nonneg (L_out i)]
  choose η_b hη_rel hη_out using fun i => hL_out i L d hd (hLi_out i) L₃ e hstab
  have hη_dec : ∀ i : Fin n,
      IsChartSobolevVec gluingNeckBox k 2 (gluingNeckTubeExpr d A (η_b i)) ∧
      gluingNeckFormNorm d A (η_b i) ≤ δ_err / C_b :=
    fun i => hL_dec i L d hd (hLi_dec i) L₃ e hstab (η_b i) (hη_rel i)
  let preglueK : K →ₗ[ℝ] Aux (C₁.n + C₂.n) × d.glued.W :=
    { toFun := d.preglueKernel e C₁.L C₂.L
      map_add' := fun z₁ z₂ => by
        apply Prod.ext
        · simp only [FloerGluingDiagram.preglueKernel, Prod.fst_add]
          rw [← map_add]
          rfl
        · simp only [FloerGluingDiagram.preglueKernel, Prod.snd_add]
          rw [← map_add]
          rfl
      map_smul' := fun c z => by
        apply Prod.ext
        · simp only [FloerGluingDiagram.preglueKernel, RingHom.id_apply, Prod.smul_fst]
          rw [← _root_.map_smul]
          rfl
        · simp only [FloerGluingDiagram.preglueKernel, RingHom.id_apply, Prod.smul_snd]
          rw [← _root_.map_smul]
          rfl }
  let F : K →ₗ[ℝ] d.glued.Y := (stabilizedValue d.glued.op L₃).comp preglueK
  let η : PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
    fun y => ∑ i : Fin n, (b.repr x i) • η_b i y
  have hexpr : gluingNeckTubeExpr d A η =
      fun y => ∑ i : Fin n, (b.repr x i) • gluingNeckTubeExpr d A (η_b i) y := by
    funext y
    simp only [gluingNeckTubeExpr, η, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, map_sum, _root_.map_smul]
  have hsum := chartSobolevNormVec_sum_le gluingNeckBox k Finset.univ
    (fun i => b.repr x i) (fun i => gluingNeckTubeExpr d A (η_b i))
    (fun i _ => (hη_dec i).1)
  refine ⟨η, ?_, ?_, ?_, ?_⟩
  · have hFx : F x = ∑ i : Fin n, (b.repr x i) • F (b i) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [_root_.map_smul]
    have hrel_terms : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        d.glued.tgt.rel ((b.repr x i) • F (b i)) (fun y => (b.repr x i) • η_b i y) :=
      fun i _ => d.glued.tgt.isRealization.rel_smul (b.repr x i) (F (b i)) (η_b i) (hη_rel i)
    have hrel := rel_sum d.glued Finset.univ
      (fun i => (b.repr x i) • F (b i)) (fun i y => (b.repr x i) • η_b i y) hrel_terms
    rw [← hFx] at hrel
    exact hrel
  · intro y hy
    simp only [η]
    exact Finset.sum_eq_zero fun i _ => by rw [hη_out i y hy, smul_zero]
  · rw [hexpr]
    exact hsum.1
  · unfold gluingNeckFormNorm
    rw [hexpr]
    calc
      chartSobolevNormVec gluingNeckBox k 2
          (fun y => ∑ i : Fin n, (b.repr x i) • gluingNeckTubeExpr d A (η_b i) y)
          ≤ ∑ i : Fin n, |b.repr x i| * gluingNeckFormNorm d A (η_b i) := hsum.2
      _ ≤ ∑ i : Fin n, |b.repr x i| * (δ_err / C_b) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hη_dec i).2 (abs_nonneg _)
      _ = (∑ i : Fin n, |b.repr x i|) * (δ_err / C_b) := by
            rw [← Finset.sum_mul]
      _ ≤ (C_b * ‖x‖) * (δ_err / C_b) :=
            mul_le_mul_of_nonneg_right (hcoord_le x) hε_pos.le
      _ = δ_err * ‖x‖ := by
            rw [mul_assoc, mul_comm ‖x‖, ← mul_assoc, mul_div_cancel₀ _ hCb_pos.ne', mul_comm]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectReg
