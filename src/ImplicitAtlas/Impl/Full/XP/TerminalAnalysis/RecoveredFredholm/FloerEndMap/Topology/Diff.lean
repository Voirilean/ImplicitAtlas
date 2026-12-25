import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate

/-!
Pardon, arXiv:1309.2370, C.4: the composition estimate for differences,
`‖Φ(t, f) - Φ(t, f₀)‖ ≤ C ‖f - f₀‖` in `W^{k,2}`, obtained from the general composition bound by
a first order expansion with parameters.  The norm facts in the first section repeat the private
lemmas of `Tube.Comp.Zero`.
-/

noncomputable section
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Metric
open scoped ContDiff ENNReal Topology Interval

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo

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

private theorem smoothIntegralNat (k : ℕ) {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : H → ℝ → E)
    (hF : ContDiff ℝ (k : WithTop ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ (k : WithTop ℕ∞) (fun x => ∫ s in (0:ℝ)..1, F x s) := by
  induction k generalizing E with
  | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF.continuous continuous_const
  | succ k ih =>
      have hs : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (Function.uncurry F) := by
        simpa only [Nat.cast_succ] using hF
      let G : H → ℝ → H →L[ℝ] E := fun x s => fderiv ℝ (fun z => F z s) x
      have hG : ContDiff ℝ (k : WithTop ℕ∞) (Function.uncurry G) := by
        have hswap : ContDiff ℝ ((k : WithTop ℕ∞) + 1) (Function.uncurry (fun (p : H × ℝ) (z : H) => F z p.2)) := by
          exact hs.comp (contDiff_snd.prod (contDiff_snd.comp contDiff_fst))
        exact hswap.fderiv contDiff_fst le_rfl
      have hder (x : H) : HasFDerivAt (fun x => ∫ s in (0:ℝ)..1, F x s) (∫ s in (0:ℝ)..1, G x s) x := by
        obtain ⟨C,hC⟩ := (isCompact_closedBall x 1 |>.prod isCompact_Icc).exists_bound_of_continuousOn hG.continuous.continuousOn
        have hsec (y : H) : Continuous (F y) := hs.continuous.comp (continuous_const.prod_mk continuous_id)
        have hgsec (y : H) : Continuous (G y) := hG.continuous.comp (continuous_const.prod_mk continuous_id)
        apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (ε := 1) (bound := fun _ => C) (by norm_num)
        · exact Filter.Eventually.of_forall fun y => (hsec y).aestronglyMeasurable
        · exact (hsec x).intervalIntegrable _ _
        · exact (hgsec x).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc (0:ℝ) 1) measurableSet_uIoc] with s hs'
          intro y hy
          apply hC (y,s)
          refine ⟨ball_subset_closedBall hy, ?_⟩
          simpa [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using (show s ∈ Set.Icc (0:ℝ) 1 from by
            have hmem : s ∈ Set.Ioc (0:ℝ) 1 := by simpa [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] using hs'
            exact Set.Ioc_subset_Icc_self hmem)
        · exact intervalIntegrable_const
        · exact Filter.Eventually.of_forall fun s y hy => by
            have hdy : Differentiable ℝ (fun z => F z s) := (hs.comp (contDiff_id.prod contDiff_const)).differentiable (by simp)
            exact hdy.differentiableAt.hasFDerivAt
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hder x).differentiableAt, by simp, ?_⟩
      have heq : fderiv ℝ (fun x => ∫ s in (0:ℝ)..1, F x s) = fun x => ∫ s in (0:ℝ)..1, G x s :=
        funext fun x => (hder x).fderiv
      rw [heq]
      exact ih G hG

/-- First order expansion in the fibre variable about a moving base point. -/
private theorem expansion (n m : ℕ) (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ Ψ : ℝ × ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) → Fin m → ℝ,
      ContDiff ℝ ∞ Ψ ∧ ∀ (t : ℝ) (v w : Fin n → ℝ) (a : ℝ),
        Φ (t, v + a • w) - Φ (t, v) = a • Ψ (t, v, w, a) := by
  let F : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)) → ℝ → Fin m → ℝ := fun p s =>
    fderiv ℝ Φ (p.1, p.2.1 + (s * p.2.2.2) • p.2.2.1) (0, p.2.2.1)
  have hv : ContDiff ℝ ∞ fun q : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)) × ℝ => q.1.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hw : ContDiff ℝ ∞ fun q : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)) × ℝ => q.1.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have ha : ContDiff ℝ ∞ fun q : (ℝ × ((Fin n → ℝ) × (Fin n → ℝ) × ℝ)) × ℝ => q.1.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := by
    apply ContDiff.clm_apply
    · exact (hΦ.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).comp
        ((contDiff_fst.comp contDiff_fst).prod (hv.add ((contDiff_snd.mul ha).smul hw)))
    · exact contDiff_const.prod hw
  refine ⟨fun p => ∫ s in (0:ℝ)..1, F p s,
    contDiff_infty.mpr fun k => smoothIntegralNat k F (contDiff_infty.mp hF k), ?_⟩
  intro t v w a
  let γ : ℝ → ℝ × (Fin n → ℝ) := fun s => (t, v + (s * a) • w)
  have hc (s : ℝ) : HasDerivAt γ (0, a • w) s := by
    have h1 : HasDerivAt (fun s : ℝ => s * a) a s := by simpa using (hasDerivAt_id s).mul_const a
    exact (hasDerivAt_const s t).prod ((h1.smul_const w).const_add v)
  have hd (s : ℝ) : HasDerivAt (Φ ∘ γ) (a • F (t, v, w, a) s) s := by
    have hh := (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hc s)
    convert hh using 1
    change a • (fderiv ℝ Φ (t, v + (s * a) • w)) (0, w) = _
    rw [← ContinuousLinearMap.map_smul]
    simp [γ]
  have hcont : Continuous (fun s : ℝ => a • F (t, v, w, a) s) := continuous_const.smul
    (hF.continuous.comp (continuous_const.prod_mk continuous_id))
  have hf := intervalIntegral.integral_deriv_eq_sub' (Φ ∘ γ) (funext fun s => (hd s).deriv)
    (fun s _ => (hd s).differentiableAt) hcont.continuousOn (a := (0:ℝ)) (b := 1)
  rw [intervalIntegral.integral_smul] at hf
  simpa [γ, Function.comp_def] using hf.symm

/-- Composition with a smooth map is Lipschitz on bounded sets of `W^{k,2}`. -/
theorem compositionDiffBound (n m k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord) (hU : IsOpen U)
    (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (W K : Set (ℝ × (Fin n → ℝ))) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (R : ℝ≥0∞) (hR : R ≠ ⊤) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f0 f : PlaneCoord → Fin n → ℝ,
      ContinuousOn f0 U → ContinuousOn f U → (∀ y ∈ U, (y 0, f0 y) ∈ K) →
      (∑ i, chartSobolevENorm U k 2 (fun y => f0 y i)) ≤ R →
      (∑ i, chartSobolevENorm U k 2 (fun y => f y i - f0 y i)) ≤ ENNReal.ofReal η →
      (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j - Φ (y 0, f0 y) j)) ≤
        C * ∑ i, chartSobolevENorm U k 2 (fun y => f y i - f0 y i) := by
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
  obtain ⟨ρ, hρ, hthick⟩ := hK.exists_cthickening_subset_open hW hKW
  set K1 : Set (ℝ × (Fin n → ℝ)) := cthickening ρ K with hK1
  have hK1c : IsCompact K1 := hK.cthickening
  obtain ⟨Φ', L, hΦ', -, -, heq⟩ :=
    Tube.Comp.smoothCompactExtension n m W K1 hW hK1c hthick Φ hΦ
  obtain ⟨Ψ, hΨ, hdiv⟩ := expansion n m Φ' hΦ'
  obtain ⟨BK, hBK⟩ := hK.isBounded.exists_norm_le
  set η : ℝ := min 1 (ρ / C1) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hρ hC1)
  have hCη : C1 * η ≤ ρ := by
    calc C1 * η ≤ C1 * (ρ / C1) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC1.le
      _ = ρ := by field_simp
  set B : ℝ := |BK| + C1 + 1 with hB
  set R' : ℝ≥0∞ := R + 1 + ENNReal.ofReal η * volume U0 ^ (1 / 2 : ℝ) with hR'def
  have hR' : R' ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hR, ENNReal.one_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)⟩
  have h0 : Continuous (fun y : PlaneCoord => y 0) := by fun_prop
  set K' : Set (ℝ × (Fin (n + n + 1) → ℝ)) :=
    ((fun y : PlaneCoord => y 0) '' closure U0) ×ˢ
      Set.pi univ (fun _ : Fin (n + n + 1) => Icc (-B) B) with hK'def
  have hK' : IsCompact K' :=
    (hU0c.image h0).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  set Ψ' : ℝ × (Fin (n + n + 1) → ℝ) → Fin m → ℝ := fun p =>
    Ψ (p.1, (fun i => p.2 (Fin.castAdd n i).castSucc),
      (fun i => p.2 (Fin.natAdd n i).castSucc), p.2 (Fin.last (n + n))) with hΨ'def
  have hΨ' : ContDiff ℝ ∞ Ψ' := by
    have h2 : ∀ i : Fin (n + n + 1), ContDiff ℝ ∞ fun p : ℝ × (Fin (n + n + 1) → ℝ) => p.2 i :=
      fun i => contDiff_pi.1 contDiff_snd i
    exact hΨ.comp (contDiff_fst.prod ((contDiff_pi.2 fun i : Fin n => h2 _).prod
      ((contDiff_pi.2 fun i : Fin n => h2 _).prod (h2 _))))
  obtain ⟨C0, hC0, hgen⟩ := Tube.Comp.compositionGeneralBound (n + n + 1) m k hk U0 V hU0 hV
    hVU0 univ K' isOpen_univ hK' (subset_univ _) Ψ' hΨ'.contDiffOn R' hR'
  refine ⟨η, hη0, C0, hC0, fun f0 f hf0 hf hf0K hnorm0 hnormd => ?_⟩
  set d : Fin n → PlaneCoord → ℝ := fun i y => f y i - f0 y i with hd
  set S := ∑ i, chartSobolevENorm U k 2 (d i) with hS
  have hSt : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hnormd
  have hVU' : V ⊆ U := hVsubU0.trans hU0sub
  have hdc : ∀ i, ContinuousOn (d i) U := fun i =>
    ((continuous_apply i).comp_continuousOn hf).sub ((continuous_apply i).comp_continuousOn hf0)
  have hzeroV : chartSobolevENorm V k 2 (fun _ => (0 : ℝ)) = 0 := by
    have hVfin : volume V ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono subset_closure) hVU.1.measure_lt_top).ne
    have := enorm_const_le (k := k) hV hVfin 0
    simpa using this
  by_cases hS0 : S = 0
  · have hfe : ∀ y ∈ U, f y = f0 y := by
      intro y hy
      funext i
      refine sub_eq_zero.1 (eqOn_zero_of_enorm_eq_zero (k := k) hU (hdc i) ?_ y hy)
      exact (Finset.sum_eq_zero_iff.1 hS0) i (Finset.mem_univ i)
    have : ∀ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j - Φ (y 0, f0 y) j) = 0 := by
      intro j
      refine nonpos_iff_eq_zero.1 ((enorm_congr_le (f' := fun _ => (0 : ℝ)) ?_).trans hzeroV.le)
      filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
      rw [hfe y (hVU' hy), sub_self]
    simp [this]
  set a : ℝ := S.toReal with ha
  have ha0 : 0 < a := ENNReal.toReal_pos hS0 hSt
  have haS : ENNReal.ofReal a = S := ENNReal.ofReal_toReal hSt
  have haη : a ≤ η := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnormd
    rwa [ENNReal.toReal_ofReal hη0.le] at this
  set g : Fin n → PlaneCoord → ℝ := fun i y => a⁻¹ * d i y with hg
  have hgn : ∀ i, chartSobolevENorm U k 2 (g i) ≤
      ENNReal.ofReal a⁻¹ * chartSobolevENorm U k 2 (d i) := by
    intro i
    have := enorm_smul_le (U := U) (k := k) (f := d i) a⁻¹ (inv_ne_zero ha0.ne')
    rwa [Real.enorm_eq_ofReal (inv_nonneg.2 ha0.le)] at this
  have hgsum : ∑ i, chartSobolevENorm U k 2 (g i) ≤ 1 := by
    refine (Finset.sum_le_sum fun i _ => hgn i).trans_eq ?_
    rw [← Finset.mul_sum, ← hS, ← haS, ← ENNReal.ofReal_mul (inv_nonneg.2 ha0.le),
      inv_mul_cancel₀ ha0.ne', ENNReal.ofReal_one]
  have hg1 : ∀ i, chartSobolevENorm U k 2 (g i) ≤ 1 := fun i =>
    (Finset.single_le_sum (f := fun i => chartSobolevENorm U k 2 (g i))
      (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hgsum
  have hgc : ∀ i, ContinuousOn (g i) U := fun i => continuousOn_const.mul (hdc i)
  have hgB : ∀ i, ∀ x ∈ U0, |g i x| ≤ C1 := by
    intro i x hx
    have hsob := isSobolev_of_enorm_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hg1 i))
    have h1 := (hint (g i) hsob (by exact_mod_cast contDiffOn_zero.2 (hgc i)) x
      (subset_closure hx)).1
    have h2 : chartSobolevNorm U k 2 (g i) ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (hg1 i)
      simpa [chartSobolevNorm] using this
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_of_le_one_right hC1.le h2)
  set w : PlaneCoord → Fin (n + n + 1) → ℝ := fun y =>
    Fin.snoc (Fin.append (f0 y) (fun i => g i y)) a with hw
  have hwl : ∀ y, w y (Fin.last (n + n)) = a := fun y => by simp [hw]
  have hwf : ∀ y i, w y (Fin.castAdd n i).castSucc = f0 y i := fun y i => by
    simp only [hw, Fin.snoc_castSucc, Fin.append_left]
  have hwg : ∀ y i, w y (Fin.natAdd n i).castSucc = g i y := fun y i => by
    simp only [hw, Fin.snoc_castSucc, Fin.append_right]
  have hcases : ∀ P : Fin (n + n + 1) → Prop, (∀ i, P (Fin.castAdd n i).castSucc) →
      (∀ i, P (Fin.natAdd n i).castSucc) → P (Fin.last (n + n)) → ∀ i, P i := by
    intro P h1 h2 h3 i
    induction i using Fin.lastCases with
    | last => exact h3
    | cast i =>
      induction i using Fin.addCases with
      | left i => exact h1 i
      | right i => exact h2 i
  have hwc : ContinuousOn w U0 := by
    refine continuousOn_pi.2 (hcases _ (fun i => ?_) (fun i => ?_) ?_)
    · simp only [hwf]
      exact ((continuous_apply i).comp_continuousOn hf0).mono hU0sub
    · simp only [hwg]
      exact (hgc i).mono hU0sub
    · simp only [hwl]
      exact continuousOn_const
  have hC1B : C1 ≤ B := by
    have := abs_nonneg BK
    simp only [hB]
    linarith
  have hwK : ∀ y ∈ U0, (y 0, w y) ∈ K' := by
    intro y hy
    refine ⟨⟨y, subset_closure hy, rfl⟩, Set.mem_univ_pi.2 fun i => ?_⟩
    show w y i ∈ Icc (-B) B
    revert i
    refine hcases _ (fun i => ?_) (fun i => ?_) ?_
    · rw [hwf]
      have h1 := hBK _ (hf0K y (hU0sub hy))
      have h2 : ‖f0 y i‖ ≤ B := by
        refine (norm_le_pi_norm (f0 y) i).trans ((le_max_right ‖y 0‖ _).trans (h1.trans ?_))
        have := le_abs_self BK
        simp only [hB]
        linarith
      rw [Real.norm_eq_abs] at h2
      exact abs_le.1 h2
    · rw [hwg]
      exact abs_le.1 ((hgB i y hy).trans hC1B)
    · rw [hwl]
      have h1 : a ≤ 1 := haη.trans (min_le_left _ _)
      have h2 : (1 : ℝ) ≤ B := by
        have := abs_nonneg BK
        simp only [hB]
        linarith
      exact ⟨by linarith, h1.trans h2⟩
  have hwR : ∑ i, chartSobolevENorm U0 k 2 (fun y => w y i) ≤ R' := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
    simp only [hwf, hwg, hwl]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · exact (Finset.sum_le_sum fun i _ => enorm_mono hU0sub hU).trans hnorm0
    · exact (Finset.sum_le_sum fun i _ => enorm_mono hU0sub hU).trans hgsum
    · refine (enorm_const_le hU0 hfin a).trans (mul_le_mul_right' ?_ _)
      rw [Real.enorm_eq_ofReal ha0.le]
      exact ENNReal.ofReal_le_ofReal haη
  have hout := (hgen w hwc hwK hwR).2
  have hid : ∀ y ∈ U0, ∀ j, Φ (y 0, f y) j - Φ (y 0, f0 y) j = a * Ψ' (y 0, w y) j := by
    intro y hy j
    have hyK : (y 0, f0 y) ∈ K := hf0K y (hU0sub hy)
    have hag : f0 y + a • (fun i => g i y) = f y := by
      funext i
      simp [hg, hd, ha0.ne']
    have hdist : (y 0, f y) ∈ K1 := by
      refine mem_cthickening_of_dist_le (y 0, f y) (y 0, f0 y) ρ K hyK ?_
      rw [Prod.dist_eq, dist_self]
      refine max_le hρ.le ?_
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg hρ.le).2 fun i => ?_
      have e : (f y - f0 y) i = a * g i y := by
        simp [hg, hd, ha0.ne']
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos ha0]
      calc a * |g i y| ≤ η * C1 := mul_le_mul haη (hgB i y hy) (abs_nonneg _) hη0.le
        _ = C1 * η := mul_comm _ _
        _ ≤ ρ := hCη
    have h1 := hdiv (y 0) (f0 y) (fun i => g i y) a
    rw [hag, heq _ hdist, heq _ (self_subset_cthickening K hyK)] at h1
    have h2 : Ψ' (y 0, w y) = Ψ (y 0, f0 y, (fun i => g i y), a) := by
      simp only [hΨ'def, hwf, hwg, hwl]
    have h3 := congrFun h1 j
    simpa only [h2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using h3
  have hj : ∀ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j - Φ (y 0, f0 y) j) ≤
      S * chartSobolevENorm V k 2 (fun y => Ψ' (y 0, w y) j) := by
    intro j
    refine (enorm_congr_le (f' := fun y => a * Ψ' (y 0, w y) j) ?_).trans ?_
    · filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
      exact hid y (hVsubU0 hy) j
    refine (enorm_smul_le a ha0.ne').trans_eq ?_
    rw [Real.enorm_eq_ofReal ha0.le, haS]
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [← Finset.mul_sum, mul_comm C0]
  exact mul_le_mul_left' hout _

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo
end
