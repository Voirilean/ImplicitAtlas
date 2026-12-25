import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.General
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Hadamard
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate

/-!
# The linear bound for compositions vanishing along the zero section

Pardon C.4.  If `Φ (t, 0) = 0`, then the Sobolev norm of `y ↦ Φ (y 0, f y)` on a relatively
compact core is bounded by a constant times the Sobolev norm of `f`, uniformly on bounded sets.
The proof normalizes `f` by its norm and divides `Φ` by the scalar (Hadamard), then applies the
general composition estimate to the augmented input `(f / a, a)`.
-/

noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp

section NormFacts

variable {U U₀ : Set PlaneCoord} {v : PlaneCoord} {k : ℕ} {f f' g h : PlaneCoord → ℝ}

private theorem word_congr (hf : f =ᵐ[volume.restrict U] f') :
    ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ),
      chartWeakDerivWord U w f g → chartWeakDerivWord U w f' g := by
  intro w
  induction w with
  | nil => exact fun g hg => hf.symm.trans hg
  | cons v w ih =>
    rintro g ⟨h, h1, h2⟩
    exact ⟨h, ih h h1, h2⟩

private theorem enorm_congr_le (hf : f =ᵐ[volume.restrict U] f') :
    chartSobolevENorm U k 2 f ≤ chartSobolevENorm U k 2 f' := by
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine le_iInf₂ fun G hG => iInf₂_le G fun ab hab => ?_
  exact ⟨word_congr hf.symm _ _ (hG ab hab).1, (hG ab hab).2⟩

private theorem deriv_smul (c : ℝ) (hd : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun x => c * f x) (fun x => c * g x) := by
  have hli : ∀ q : PlaneCoord → ℝ, LocallyIntegrableOn q U volume →
      LocallyIntegrableOn (fun x => c * q x) U volume := by
    intro q hq x hx
    obtain ⟨s, hs, hint⟩ := hq x hx
    exact ⟨s, hs, hint.const_mul c⟩
  refine ⟨hli f hd.1, hli g hd.2.1, fun φ hφ => ?_⟩
  simp only [mul_assoc, integral_mul_left, hd.2.2 φ hφ, mul_neg]

private theorem word_smul (c : ℝ) :
    ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord U w (fun x => c * f x) (fun x => c * g x) := by
  intro w
  induction w with
  | nil =>
    intro g hg
    have hg' : f =ᵐ[volume.restrict U] g := hg
    exact hg'.mono fun x hx => by simp only [hx]
  | cons v w ih =>
    rintro g ⟨h, h1, h2⟩
    exact ⟨_, ih h h1, deriv_smul c h2⟩

private theorem two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private theorem enorm_smul_le (c : ℝ) (hc : c ≠ 0) :
    chartSobolevENorm U k 2 (fun x => c * f x) ≤ ‖c‖ₑ * chartSobolevENorm U k 2 f := by
  set d : ℝ≥0∞ := ‖c‖ₑ ^ (2 : ℝ) with hd
  have hc0 : ‖c‖ₑ ≠ 0 := by simpa using hc
  have hd0 : d ≠ 0 := by
    rw [hd, Ne, ENNReal.rpow_eq_zero_iff]
    simp [hc0]
  have hdt : d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp [enorm])
  have key : chartSobolevNormPow U k 2 (fun x => c * f x) ≤ d * chartSobolevNormPow U k 2 f := by
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl hdt)]
    refine le_iInf₂ fun G hG => ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl hdt), mul_comm]
    have hjet : HasChartWeakJet U k 2 (fun x => c * f x) (fun ab x => c * G ab x) :=
      fun ab hab => ⟨word_smul c _ _ (hG ab hab).1, (hG ab hab).2.const_mul c⟩
    refine (iInf₂_le _ hjet).trans_eq ?_
    unfold chartJetNormPow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [← lintegral_const_mul' _ _ hdt]
    refine lintegral_congr fun x => ?_
    rw [nnnorm_mul, ENNReal.coe_mul, two_toReal, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    rfl
  unfold chartSobolevENorm
  refine (ENNReal.rpow_le_rpow key (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hd, ← ENNReal.rpow_mul, two_toReal]
  norm_num

private theorem deriv_mono (hsub : U₀ ⊆ U) (hU : IsOpen U) (hd : chartWeakDeriv U v f g) :
    chartWeakDeriv U₀ v f g := by
  refine ⟨hd.1.mono_set hsub, hd.2.1.mono_set hsub, fun φ hφ => ?_⟩
  have h := hd.2.2 φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩
  have h1 : ∫ x in U, f x * (fderiv ℝ φ x) v = ∫ x in U₀, f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hsub fun x hx => ?_
    have : fderiv ℝ φ x = 0 :=
      image_eq_zero_of_nmem_tsupport fun hm => hx.2 (hφ.2.2 (tsupport_fderiv_subset ℝ hm))
    simp [this]
  have h2 : ∫ x in U, g x * φ x = ∫ x in U₀, g x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hsub fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hm => hx.2 (hφ.2.2 hm)
    simp [this]
  rw [← h1, ← h2]
  exact h

private theorem word_mono (hsub : U₀ ⊆ U) (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ),
      chartWeakDerivWord U w f g → chartWeakDerivWord U₀ w f g := by
  intro w
  induction w with
  | nil => exact fun g hg => ae_restrict_of_ae_restrict_of_subset hsub hg
  | cons v w ih =>
    rintro g ⟨h, h1, h2⟩
    exact ⟨h, ih h h1, deriv_mono hsub hU h2⟩

private theorem enorm_mono (hsub : U₀ ⊆ U) (hU : IsOpen U) :
    chartSobolevENorm U₀ k 2 f ≤ chartSobolevENorm U k 2 f := by
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine le_iInf₂ fun G hG => ?_
  have hjet : HasChartWeakJet U₀ k 2 f G := fun ab hab =>
    ⟨word_mono hsub hU _ _ (hG ab hab).1,
      (hG ab hab).2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩
  refine (iInf₂_le G hjet).trans (Finset.sum_le_sum fun ab _ => ?_)
  exact lintegral_mono_set hsub

private theorem deriv_const (hU : IsOpen U) (a : ℝ) :
    chartWeakDeriv U v (fun _ => a) (fun _ => 0) := by
  refine ⟨(continuousOn_const).locallyIntegrableOn hU.measurableSet,
    (continuousOn_const).locallyIntegrableOn hU.measurableSet, fun φ hφ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hsupp : ∀ x, x ∉ U → fderiv ℝ φ x = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport fun hm => hx (hφ.2.2 (tsupport_fderiv_subset ℝ hm))
  have hz : ∫ x, (fderiv ℝ φ x) v = 0 := by
    have hcont : Continuous fun x => (fderiv ℝ φ x) v :=
      (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
    have hcs : HasCompactSupport fun x => (fderiv ℝ φ x) v :=
      (hφ.2.1.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L v) rfl
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : PlaneCoord => (1 : ℝ)) (g := φ) (v := v) (by simp)
      (by simpa using hcont.integrable_of_hasCompactSupport hcs)
      (by simpa using hφ1.continuous.integrable_of_hasCompactSupport hφ.2.1)
      (differentiable_const _) (hφ1.differentiable le_rfl)
    simpa using this
  have h1 : ∫ x in U, (fderiv ℝ φ x) v = ∫ x, (fderiv ℝ φ x) v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hsupp x hx]
  simp only [zero_mul, integral_zero, neg_zero, integral_mul_left, h1, hz, mul_zero]

private theorem word_const (hU : IsOpen U) (a : ℝ) :
    ∀ w : List PlaneCoord, w ≠ [] → chartWeakDerivWord U w (fun _ => a) (fun _ => 0) := by
  intro w
  induction w with
  | nil => exact fun h => absurd rfl h
  | cons v w ih =>
    intro _
    by_cases hw : w = []
    · subst hw
      exact ⟨fun _ => a, Filter.EventuallyEq.refl _ _, deriv_const hU a⟩
    · exact ⟨fun _ => 0, ih hw, deriv_const hU 0⟩

private theorem enorm_const_le (hU : IsOpen U) (hfin : volume U ≠ ⊤) (a : ℝ) :
    chartSobolevENorm U k 2 (fun _ => a) ≤ ‖a‖ₑ * volume U ^ (1 / 2 : ℝ) := by
  haveI : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hfin.lt_top⟩
  let G : ℕ × ℕ → PlaneCoord → ℝ := fun ab _ => if ab = (0, 0) then a else 0
  have hjet : HasChartWeakJet U k 2 (fun _ => a) G := by
    intro ab _
    refine ⟨?_, memℒp_const _⟩
    by_cases hab : ab = (0, 0)
    · subst hab
      have e : G (0, 0) = fun _ => a := by
        funext x
        simp [G]
      rw [e]
      exact Filter.EventuallyEq.refl _ (fun _ : PlaneCoord => a)
    · have e : G ab = fun _ => 0 := by
        funext x
        exact if_neg hab
      rw [e]
      refine word_const hU a _ fun hw => hab ?_
      have := congrArg List.length hw
      simp [chartDirectionWord] at this
      exact Prod.ext this.1 this.2
  have key : chartSobolevNormPow U k 2 (fun _ => a) ≤ ‖a‖ₑ ^ (2 : ℝ) * volume U := by
    refine (iInf₂_le G hjet).trans_eq ?_
    unfold chartJetNormPow
    rw [Finset.sum_eq_single (0, 0)]
    · simp only [G, if_true, lintegral_const, Measure.restrict_apply_univ, two_toReal]
      rfl
    · intro ab _ hab
      have e : G ab = fun _ => 0 := by
        funext x
        exact if_neg hab
      simp [e, two_toReal]
    · intro h
      exact absurd (by simp [chartMultiIndices]) h
  unfold chartSobolevENorm
  refine (ENNReal.rpow_le_rpow key (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, two_toReal]
  norm_num

private theorem isSobolev_of_enorm_ne_top (h : chartSobolevENorm U k 2 f ≠ ⊤) :
    IsChartSobolev U k 2 f := by
  by_contra hn
  apply h
  have : chartSobolevNormPow U k 2 f = ⊤ :=
    iInf_eq_top.2 fun G => iInf_eq_top.2 fun hG => absurd ⟨G, hG⟩ hn
  unfold chartSobolevENorm
  rw [this, ENNReal.top_rpow_of_pos (by norm_num)]

private theorem eqOn_zero_of_enorm_eq_zero (hU : IsOpen U) (hf : ContinuousOn f U)
    (h : chartSobolevENorm U k 2 f = 0) : ∀ x ∈ U, f x = 0 := by
  have hpow : chartSobolevNormPow U k 2 f = 0 := by
    unfold chartSobolevENorm at h
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with h | h
    · exact h.1
    · norm_num at h
  have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hle : ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ chartSobolevNormPow U k 2 f := by
    refine le_iInf₂ fun G hG => ?_
    have h0 : f =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) h00).1
    have e : ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
        ∫⁻ x in U, (‖G (0, 0) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
      lintegral_congr_ae (h0.mono fun x hx => by simp only [hx])
    rw [e]
    unfold chartJetNormPow
    rw [two_toReal]
    exact Finset.single_le_sum (f := fun ab => ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
      (fun _ _ => zero_le _) h00
  rw [hpow, nonpos_iff_eq_zero] at hle
  have hm : AEMeasurable (fun x => (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ)) (volume.restrict U) :=
    ((hf.aestronglyMeasurable hU.measurableSet).aemeasurable.nnnorm.coe_nnreal_ennreal).pow_const _
  have hae : f =ᵐ[volume.restrict U] fun _ => 0 := by
    refine ((lintegral_eq_zero_iff' hm).1 hle).mono fun x hx => ?_
    simpa [ENNReal.rpow_eq_zero_iff] using hx
  exact fun x hx => Measure.eqOn_open_of_ae_eq hae hU hf continuousOn_const hx

end NormFacts

theorem compositionZeroBound (n m k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord) (hU : IsOpen U)
    (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (W K : Set (ℝ × (Fin n → ℝ))) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (R : ℝ≥0∞) (hR : R ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : PlaneCoord → Fin n → ℝ, ContinuousOn f U →
      (∀ y ∈ U, (y 0, f y) ∈ K) →
      (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
      (∀ y ∈ U, Φ (y 0, 0) = 0) →
      (∀ y ∈ U, ∀ s ∈ Set.Icc (0 : ℝ) 1, (y 0, s • f y) ∈ K) →
      (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤
        C * ∑ i, chartSobolevENorm U k 2 (fun y => f y i) := by
  obtain ⟨Φ', L, hΦ', -, -, heq⟩ := smoothCompactExtension n m W K hW hK hKW Φ hΦ
  obtain ⟨Ψ, hΨ, hdiv⟩ := compositionHadamard n m Φ' hΦ'
  obtain ⟨M, hM, hVM, hMU⟩ := exists_compact_between hVU.1 hU hVU.2
  set U0 := interior M with hU0def
  have hU0 : IsOpen U0 := isOpen_interior
  have hclU0 : closure U0 ⊆ M := closure_minimal interior_subset hM.isClosed
  have hU0c : IsCompact (closure U0) := hM.of_isClosed_subset isClosed_closure hclU0
  have hU0U : IsChartRelCompact U0 U := ⟨hU0c, hclU0.trans hMU⟩
  have hVU0 : IsChartRelCompact V U0 := ⟨hVU.1, hVM⟩
  have hU0sub : U0 ⊆ U := subset_closure.trans hU0U.2
  have hVsubU0 : V ⊆ U0 := subset_closure.trans hVM
  have hfin : volume U0 ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono subset_closure) hU0c.measure_lt_top).ne
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hk0 : ChartSobolevPointwiseCondition k 0 (2 : ℝ≥0∞) := by
    unfold ChartSobolevPointwiseCondition
    rw [two_toReal]
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    linarith
  obtain ⟨C1, hC1, hint⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
      U hU k 0 2 hp hk0 U0 hU0 hU0U
  set B : ℝ := max C1 R.toReal with hB
  set R' : ℝ≥0∞ := 1 + R * volume U0 ^ (1 / 2 : ℝ) with hR'def
  have hR' : R' ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top hR (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)⟩
  have h0 : Continuous (fun y : PlaneCoord => y 0) := by fun_prop
  set K' : Set (ℝ × (Fin (n + 1) → ℝ)) :=
    ((fun y : PlaneCoord => y 0) '' closure U0) ×ˢ
      Set.pi univ (fun _ : Fin (n + 1) => Icc (-B) B) with hK'def
  have hK' : IsCompact K' :=
    (hU0c.image h0).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  set Ψ' : ℝ × (Fin (n + 1) → ℝ) → Fin m → ℝ :=
    fun p => Ψ (p.1, (fun i => p.2 i.castSucc), p.2 (Fin.last n)) with hΨ'def
  have hΨ' : ContDiff ℝ ∞ Ψ' := by
    have h2 : ∀ i : Fin (n + 1), ContDiff ℝ ∞ fun p : ℝ × (Fin (n + 1) → ℝ) => p.2 i :=
      fun i => contDiff_pi.1 contDiff_snd i
    exact hΨ.comp (contDiff_fst.prod
      ((contDiff_pi.2 fun i : Fin n => h2 i.castSucc).prod (h2 (Fin.last n))))
  obtain ⟨C0, hC0, hgen⟩ := compositionGeneralBound (n + 1) m k hk U0 V hU0 hV hVU0 univ K'
    isOpen_univ hK' (subset_univ _) Ψ' hΨ'.contDiffOn R' hR'
  refine ⟨C0, hC0, fun f hf hfK hnorm hzero hseg => ?_⟩
  set S := ∑ i, chartSobolevENorm U k 2 (fun y => f y i) with hS
  have hSt : S ≠ ⊤ := ne_top_of_le_ne_top hR hnorm
  have hVU' : V ⊆ U := hVsubU0.trans hU0sub
  have hfi : ∀ i, ContinuousOn (fun y => f y i) U := fun i =>
    (continuous_apply i).comp_continuousOn hf
  have hzeroV : chartSobolevENorm V k 2 (fun _ => (0 : ℝ)) = 0 := by
    have hVfin : volume V ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono subset_closure) hVU.1.measure_lt_top).ne
    have := enorm_const_le (k := k) hV hVfin 0
    simpa using this
  by_cases hS0 : S = 0
  · have hf0 : ∀ y ∈ U, f y = 0 := by
      intro y hy
      funext i
      refine eqOn_zero_of_enorm_eq_zero (k := k) hU (hfi i) ?_ y hy
      exact (Finset.sum_eq_zero_iff.1 hS0) i (Finset.mem_univ i)
    have : ∀ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j) = 0 := by
      intro j
      refine nonpos_iff_eq_zero.1 ((enorm_congr_le (f' := fun _ => (0 : ℝ)) ?_).trans hzeroV.le)
      filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
      rw [hf0 y (hVU' hy), hzero y (hVU' hy)]
      rfl
    simp [this]
  set a : ℝ := S.toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos hS0 hSt
  have haS : ENNReal.ofReal a = S := ENNReal.ofReal_toReal hSt
  have haR : a ≤ R.toReal := ENNReal.toReal_mono hR hnorm
  set g : Fin n → PlaneCoord → ℝ := fun i y => a⁻¹ * f y i with hg
  have hgn : ∀ i, chartSobolevENorm U k 2 (g i) ≤
      ENNReal.ofReal a⁻¹ * chartSobolevENorm U k 2 (fun y => f y i) := by
    intro i
    have := enorm_smul_le (U := U) (k := k) (f := fun y => f y i) a⁻¹ (inv_ne_zero ha0.ne')
    rwa [Real.enorm_eq_ofReal (inv_nonneg.2 ha0.le)] at this
  have hgsum : ∑ i, chartSobolevENorm U k 2 (g i) ≤ 1 := by
    refine (Finset.sum_le_sum fun i _ => hgn i).trans_eq ?_
    rw [← Finset.mul_sum, ← hS, ← haS, ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le),
      inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one]
  have hg1 : ∀ i, chartSobolevENorm U k 2 (g i) ≤ 1 := fun i =>
    (Finset.single_le_sum (f := fun i => chartSobolevENorm U k 2 (g i))
      (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hgsum
  have hgc : ∀ i, ContinuousOn (g i) U := fun i => continuousOn_const.mul (hfi i)
  have hgB : ∀ i, ∀ x ∈ U0, |g i x| ≤ B := by
    intro i x hx
    have hsob := isSobolev_of_enorm_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 i))
    have h1 := (hint (g i) hsob (by exact_mod_cast contDiffOn_zero.2 (hgc i)) x
      (subset_closure hx)).1
    have h2 : chartSobolevNorm U k 2 (g i) ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (hg1 i)
      simpa [chartSobolevNorm] using this
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((mul_le_of_le_one_right hC1.le h2).trans (le_max_left _ _))
  set w : PlaneCoord → Fin (n + 1) → ℝ := fun y => Fin.snoc (fun i => g i y) a with hw
  have hwc : ContinuousOn w U0 := by
    refine continuousOn_pi.2 fun i => ?_
    induction i using Fin.lastCases with
    | last => simpa only [hw, Fin.snoc_last] using continuousOn_const
    | cast i => simpa only [hw, Fin.snoc_castSucc] using (hgc i).mono hU0sub
  have hwK : ∀ y ∈ U0, (y 0, w y) ∈ K' := by
    intro y hy
    refine ⟨⟨y, subset_closure hy, rfl⟩, fun i _ => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      have haB : a ≤ B := haR.trans (le_max_right _ _)
      simp only [hw, Fin.snoc_last]
      exact ⟨by linarith, haB⟩
    | cast i =>
      simp only [hw, Fin.snoc_castSucc]
      exact abs_le.1 (hgB i y hy)
  have hwR : ∑ i, chartSobolevENorm U0 k 2 (fun y => w y i) ≤ R' := by
    rw [Fin.sum_univ_castSucc]
    simp only [hw, Fin.snoc_castSucc, Fin.snoc_last]
    refine add_le_add ((Finset.sum_le_sum fun i _ => enorm_mono hU0sub hU).trans hgsum) ?_
    refine (enorm_const_le hU0 hfin a).trans (mul_le_mul_right' ?_ _)
    rw [Real.enorm_eq_ofReal ha0.le, haS]
    exact hnorm
  have hout := (hgen w hwc hwK hwR).2
  have hid : ∀ y ∈ U, ∀ j, Φ (y 0, f y) j = a * Ψ' (y 0, w y) j := by
    intro y hy j
    have hyK : (y 0, f y) ∈ K := hfK y hy
    have hy0 : (y 0, (0 : Fin n → ℝ)) ∈ K := by
      simpa using hseg y hy 0 ⟨le_rfl, zero_le_one⟩
    have hag : a • (fun i => g i y) = f y := by
      funext i
      simp [hg, ha0.ne']
    have h1 := hdiv (y 0) (fun i => g i y) a
    rw [hag, heq _ hyK, heq _ hy0, hzero y hy, sub_zero] at h1
    have h2 : Ψ' (y 0, w y) = Ψ (y 0, (fun i => g i y), a) := by
      simp only [hΨ'def, hw, Fin.snoc_castSucc, Fin.snoc_last]
    rw [h2, h1]
    rfl
  have hj : ∀ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j) ≤
      S * chartSobolevENorm V k 2 (fun y => Ψ' (y 0, w y) j) := by
    intro j
    refine (enorm_congr_le (f' := fun y => a * Ψ' (y 0, w y) j) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
      exact hid y (hVU' hy) j
    refine (enorm_smul_le a ha0.ne').trans_eq ?_
    rw [Real.enorm_eq_ofReal ha0.le, haS]
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [← Finset.mul_sum, mul_comm C0]
  exact mul_le_mul_left' hout _

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
