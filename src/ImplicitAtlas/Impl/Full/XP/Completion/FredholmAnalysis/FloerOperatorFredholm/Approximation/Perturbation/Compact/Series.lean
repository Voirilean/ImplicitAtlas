import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Estimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic

/-!
The weighted estimate of the tail: the far end is cut into the unit bands, the window estimate is
used on each of them, and the exponential factors of the weight and of the smallness of the first
jet cancel.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
  (WeightedL2 isOpen_endStrip level_null)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
  (box isOpen_box band band_meas wsq sq_le_wsq box_le_band tsum_thick pt add_pt_zero add_pt_one
    enorm_le_jet jet_le_enorm jetPow_eq word_translate word_congr_left memL2_of_sq)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (word_restrict)
open scoped ContDiff Topology ENNReal

theorem mem_winU_shift {c : ℝ} {z : PlaneCoord} (hz : z ∈ winU) :
    c < (z + pt 0 c) 1 ∧ z + pt 0 c ∈ box (-1) 2 c (c + 3) := by
  have h1 := hz.2.1
  have h2 := hz.2.2
  refine ⟨by rw [add_pt_one]; linarith, ?_⟩
  refine ⟨?_, ?_⟩
  · rw [add_pt_zero, add_zero]
    exact hz.1
  · rw [add_pt_one]
    exact ⟨by linarith, by linarith⟩

/-- The jet on a window of a function with a weighted tail. -/
theorem window_jet {δ M0 c : ℝ} (hδ : 0 ≤ δ) (hc : M0 ≤ c) {m : ℕ} {f : PlaneCoord → ℝ}
    {F : ℕ × ℕ → PlaneCoord → ℝ}
    (hF : ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti (endStrip M0) ab f (F ab) ∧ WeightedL2 δ M0 (F ab)) :
    IsChartSobolev winU m 2 (fun z => f (z + pt 0 c)) ∧
      chartSobolevENorm winU m 2 (fun z => f (z + pt 0 c)) ^ 2 ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * c))) *
          (3 * ∑ ab ∈ chartMultiIndices m, ∫⁻ y in band c (c + 3), wsq δ (F ab) y) := by
  have hopen : IsOpen (endStrip M0) := isOpen_endStrip M0
  have hUo : IsOpen winU := isOpen_winU
  have hsub : winU ⊆ (fun z => z + pt 0 c) ⁻¹' endStrip M0 := fun z hz =>
    show M0 < (z + pt 0 c) 1 from lt_of_le_of_lt hc (mem_winU_shift hz).1
  have hmp := measurePreserving_add_right volume (pt 0 c)
  have hemb := (Homeomorph.addRight (pt 0 c)).measurableEmbedding
  have hsq : ∀ ab ∈ chartMultiIndices m,
      ∫⁻ z in winU, ENNReal.ofReal ((F ab (z + pt 0 c)) ^ 2) ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * c))) *
          (3 * ∫⁻ y in band c (c + 3), wsq δ (F ab) y) := by
    intro ab hab
    have e : winU = (fun z => z + pt 0 c) ⁻¹' box (-1) 2 c (c + 3) := by
      ext z
      simp only [winU, box, mem_preimage, mem_setOf_eq, add_pt_zero, add_pt_one, add_zero,
        mem_Ioo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
    have h1 : ∫⁻ z in winU, ENNReal.ofReal ((F ab (z + pt 0 c)) ^ 2) =
        ∫⁻ y in box (-1) 2 c (c + 3), ENNReal.ofReal ((F ab y) ^ 2) := by
      rw [e]
      exact hmp.setLIntegral_comp_preimage_emb hemb (fun y => ENNReal.ofReal ((F ab y) ^ 2)) _
    rw [h1]
    refine (sq_le_wsq hδ (isOpen_box _ _ _ _).measurableSet (s := c)
      (fun y hy => hy.2.1.le) (F ab)).trans (mul_le_mul_left' ?_ _)
    exact box_le_band (hF ab hab).2.1 c (c + 3)
  have hfin : ∀ ab ∈ chartMultiIndices m,
      ∫⁻ y in band c (c + 3), wsq δ (F ab) y < ⊤ := by
    intro ab hab
    have h := tsum_thick c (wsq δ (F ab))
    have h0 := (ENNReal.le_tsum (f := fun j : ℕ =>
      ∫⁻ y in band (c + j) (c + j + 3), wsq δ (F ab) y) 0).trans h
    simp only [Nat.cast_zero, add_zero] at h0
    refine h0.trans_lt (ENNReal.mul_lt_top (by norm_num) ?_)
    exact (lintegral_mono_set (show endPeriod c ⊆ endPeriod M0 from fun y hy =>
      ⟨hy.1, hy.2.1, hc.trans hy.2.2⟩)).trans_lt (hF ab hab).2.2.2
  have hjet : HasChartWeakJet winU m 2 (fun z => f (z + pt 0 c))
      (fun ab z => F ab (z + pt 0 c)) := by
    intro ab hab
    have ht := word_translate hopen (pt 0 c) _ _ _ (hF ab hab).1
    refine ⟨word_restrict hUo (hopen.preimage (continuous_id.add continuous_const)) hsub _ _ _ ht,
      memL2_of_sq ?_ ?_⟩
    · exact ((hF ab hab).2.2.1.comp_measurePreserving
        (hmp.restrict_preimage hopen.measurableSet)).mono_measure
        (Measure.restrict_mono hsub le_rfl)
    · refine (hsq ab hab).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by norm_num) (hfin ab hab)))
  refine ⟨⟨_, hjet⟩, ?_⟩
  have h1 := jet_le_enorm (k := m) hUo (fun ab hab => (hjet ab hab).1)
  have h2 := enorm_le_jet hjet
  have h3 : chartSobolevENorm winU m 2 (fun z => f (z + pt 0 c)) ^ 2 ≤
      chartJetNormPow winU m 2 (fun ab z => F ab (z + pt 0 c)) := by
    refine (pow_le_pow_left' h2 2).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  refine h3.trans ?_
  rw [jetPow_eq]
  refine (Finset.sum_le_sum hsq).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- The band `(N + j, N + j + 1]` of one period. -/
def bandR (N : ℝ) (j : ℕ) : Set PlaneCoord :=
  {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ N + j < y 1 ∧ y 1 ≤ N + j + 1}

theorem bandR_meas (N : ℝ) (j : ℕ) : MeasurableSet (bandR N j) := by
  have h0 : Measurable fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  have h1 : Measurable fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  exact (measurableSet_le measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter
      ((measurableSet_lt measurable_const h1).inter (measurableSet_le h1 measurable_const)))

theorem endPeriod_le_tsum (N : ℝ) (f : PlaneCoord → ℝ≥0∞) :
    ∫⁻ y in endPeriod N, f y ≤ ∑' j : ℕ, ∫⁻ y in bandR N j, f y := by
  have hsub : endPeriod N ⊆ {y : PlaneCoord | y 1 = N} ∪ ⋃ j, bandR N j := by
    intro y hy
    rcases hy.2.2.eq_or_lt with h | h
    · exact Or.inl h.symm
    refine Or.inr (mem_iUnion.2 ⟨⌈y 1 - N⌉₊ - 1, hy.1, hy.2.1, ?_⟩)
    have hpos : 0 < ⌈y 1 - N⌉₊ := Nat.ceil_pos.2 (by linarith)
    have hc : (((⌈y 1 - N⌉₊ - 1 : ℕ)) : ℝ) = (⌈y 1 - N⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have h1 := Nat.le_ceil (y 1 - N)
    have h2 := Nat.ceil_lt_add_one (show 0 ≤ y 1 - N by linarith)
    rw [hc]
    exact ⟨by linarith, by linarith⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  rw [setLIntegral_measure_zero _ _ (level_null N), zero_add]
  exact lintegral_iUnion_le _ _

theorem le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have e : ∀ c : ℝ≥0∞, (c ^ 2) ^ (1 / 2 : ℝ) = c := fun c => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h' := ENNReal.rpow_le_rpow h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rwa [e, e] at h'

/-- The estimate of the tail of the target on one band. -/
theorem band_bound {N n m : ℕ} {δ M0 M H c : ℝ} {j : ℕ} (hδ : 0 ≤ δ) (hM0 : M0 ≤ M)
    (hc : c = M + j + 1 / 4)
    (Ψ : ℝ × (Fin N → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (Cst : ℝ≥0∞) (lam0 : ℝ)
    (hwin : ∀ (h : PlaneCoord → Fin N → ℝ) (χ : PlaneCoord → Fin n → ℝ) (lam : ℝ), 0 < lam →
      lam ≤ lam0 → ContinuousOn h winU → (∀ i, IsChartSobolev winU m 2 (fun y => h y i)) →
      (∑ i, chartSobolevENorm winU m 2 (fun y => h y i)) ≤ ENNReal.ofReal lam →
      (∀ i, IsChartSobolev winU m 2 (fun y => χ y i)) →
      (∀ j, IsChartSobolev winV m 2 (fun y => Ψ (y 0, h y) (χ y) j)) ∧
      ∑ j, chartSobolevENorm winV m 2 (fun y => Ψ (y 0, h y) (χ y) j) ≤
        Cst * ENNReal.ofReal lam * ∑ i, chartSobolevENorm winU m 2 (fun y => χ y i))
    (h : PlaneCoord → Fin N → ℝ) (hhc : ContinuousOn h (endStrip M0))
    (Gh : Fin N → ℕ × ℕ → PlaneCoord → ℝ)
    (hGh : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti (endStrip M0) ab (fun y => h y i) (Gh i ab) ∧ WeightedL2 δ M0 (Gh i ab))
    (Ph : ℝ≥0∞) (hPh : floerTailJetPow m δ M0 Gh = Ph) (hPhfin : Ph ≠ ⊤)
    (hH : (N : ℝ) * Real.sqrt (3 * Ph.toReal) = H)
    (hlam : Real.exp (-(δ * M)) * (H + 1) ≤ lam0)
    (χ : PlaneCoord → Fin n → ℝ)
    (hχ : ∀ i, IsChartSobolev winU m 2 (fun z => χ (z + pt 0 c) i))
    (q : PlaneCoord → Fin n → ℝ)
    (hq : ∀ᵐ y ∂volume.restrict (endStrip M), q y = Ψ (y 0, h y) (χ y))
    (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
    (hG : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti (endStrip (M + 1)) ab (fun y => q y i) (G i ab)) :
    ∑ i, ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in bandR (M + 1) j, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
        ENNReal.ofReal (Real.exp (2 * δ * (7 / 4)) * (H + 1) ^ 2) * Cst ^ 2 *
          (∑ i, chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 c) i)) ^ 2 := by
  have hH0 : 0 ≤ H := hH ▸ mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hUo : IsOpen winU := isOpen_winU
  have hVo : IsOpen winV := isOpen_winV
  have hcM : M ≤ c := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    rw [hc]
    linarith
  set lam : ℝ := Real.exp (-(δ * c)) * (H + 1) with hlamdef
  have hlampos : 0 < lam := mul_pos (Real.exp_pos _) (by linarith)
  have hlamle : lam ≤ lam0 := by
    refine le_trans ?_ hlam
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by linarith)
    have := mul_le_mul_of_nonneg_left hcM hδ
    linarith
  have hM0c : M0 ≤ c := hM0.trans hcM
  have hsubU : winU ⊆ (fun z => z + pt 0 c) ⁻¹' endStrip M0 := fun z hz =>
    show M0 < (z + pt 0 c) 1 from lt_of_le_of_lt hM0c (mem_winU_shift hz).1
  have hhj : ContinuousOn (fun z => h (z + pt 0 c)) winU :=
    hhc.comp (continuous_id.add continuous_const).continuousOn hsubU
  have hhjs : ∀ i, IsChartSobolev winU m 2 (fun z => h (z + pt 0 c) i) ∧
      chartSobolevENorm winU m 2 (fun z => h (z + pt 0 c) i) ≤
        ENNReal.ofReal (Real.exp (-(δ * c)) * Real.sqrt (3 * Ph.toReal)) := by
    intro i
    have hw := window_jet hδ hM0c (hGh i)
    refine ⟨hw.1, ?_⟩
    have hle : ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in band c (c + 3), wsq δ (Gh i ab) y ≤ Ph := by
      rw [← hPh]
      refine le_trans (Finset.sum_le_sum fun ab _ => ?_)
        (Finset.single_le_sum (f := fun i => ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod M0, ENNReal.ofReal ((Gh i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          (fun _ _ => zero_le _) (Finset.mem_univ i))
      exact lintegral_mono_set (show band c (c + 3) ⊆ endPeriod M0 from fun y hy =>
        ⟨hy.1, hy.2.1, hM0c.trans hy.2.2.1⟩)
    have h2 : chartSobolevENorm winU m 2 (fun z => h (z + pt 0 c) i) ^ 2 ≤
        ENNReal.ofReal (Real.exp (-(δ * c)) * Real.sqrt (3 * Ph.toReal)) ^ 2 := by
      refine hw.2.trans ((mul_le_mul_left' (mul_le_mul_left' hle _) _).trans (le_of_eq ?_))
      have e1 : (3 : ℝ≥0∞) * Ph = ENNReal.ofReal (3 * Ph.toReal) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hPhfin]
        norm_num
      have e2 : Real.exp (-(2 * δ * c)) = Real.exp (-(δ * c)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [e1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow
        (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)), mul_pow,
        Real.sq_sqrt (mul_nonneg (by norm_num) ENNReal.toReal_nonneg), e2]
    exact le_of_sq_le h2
  have hhsum : ∑ i, chartSobolevENorm winU m 2 (fun z => h (z + pt 0 c) i) ≤
      ENNReal.ofReal lam := by
    refine (Finset.sum_le_sum fun i _ => (hhjs i).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (N : ℝ) * (Real.exp (-(δ * c)) * Real.sqrt (3 * Ph.toReal)) =
        Real.exp (-(δ * c)) * H := by
      rw [← hH]
      ring
    rw [e, hlamdef]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  obtain ⟨hmem, hbound⟩ := hwin (fun z => h (z + pt 0 c)) (fun z => χ (z + pt 0 c))
    lam hlampos hlamle hhj (fun i => (hhjs i).1) hhsum hχ
  have hz0 : ∀ z : PlaneCoord, (z + pt 0 c) 0 = z 0 := fun z => by
    rw [add_pt_zero, add_zero]
  -- the window of the value, cut at the start of the tail of the target
  have hstrip : IsOpen (endStrip (M + 1)) := isOpen_endStrip (M + 1)
  set V'' : Set PlaneCoord := winV ∩ (fun z => z + pt 0 c) ⁻¹' endStrip (M + 1) with hV''
  have hV''o : IsOpen V'' :=
    hVo.inter (hstrip.preimage (continuous_id.add continuous_const))
  have hmp := measurePreserving_add_right volume (pt 0 c)
  have hemb := (Homeomorph.addRight (pt 0 c)).measurableEmbedding
  have hsubV : V'' ⊆ (fun z => z + pt 0 c) ⁻¹' endStrip M := by
    intro z hz
    have h1 : M + 1 < (z + pt 0 c) 1 := hz.2
    show M < (z + pt 0 c) 1
    linarith
  have hae : (fun z => q (z + pt 0 c)) =ᵐ[volume.restrict V'']
      fun z => Ψ (z 0, h (z + pt 0 c)) (χ (z + pt 0 c)) := by
    have h1 := (hmp.restrict_preimage (isOpen_endStrip M).measurableSet
      ).quasiMeasurePreserving.ae hq
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubV h1] with z hz
    rw [hz, hz0]
  have hsq : ∀ i, ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in bandR (M + 1) j, ENNReal.ofReal ((G i ab y) ^ 2) ≤
        chartSobolevENorm winV m 2
          (fun z => Ψ (z 0, h (z + pt 0 c)) (χ (z + pt 0 c)) i) ^ 2 := by
    intro i
    have hder : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti V'' ab
        (fun z => Ψ (z 0, h (z + pt 0 c)) (χ (z + pt 0 c)) i)
        (fun z => G i ab (z + pt 0 c)) := by
      intro ab hab
      have ht := word_translate hstrip (pt 0 c) _ _ _ (hG i ab hab)
      have hr := word_restrict hV''o (hstrip.preimage (continuous_id.add continuous_const))
        (show V'' ⊆ (fun z => z + pt 0 c) ⁻¹' endStrip (M + 1) from inter_subset_right) _ _ _ ht
      refine word_congr_left ?_ _ _ hr
      filter_upwards [hae] with z hz
      exact congrFun hz i
    have h1 := jet_le_enorm (k := m) hV''o hder
    rw [jetPow_eq] at h1
    have hmemi : IsChartSobolev winV m 2
        (fun z => Ψ (z 0, h (z + pt 0 c)) (χ (z + pt 0 c)) i) := by
      have h0 := hmem i
      simp only [hz0] at h0
      exact h0
    have h2 := enorm_mono hVo hV''o (show V'' ⊆ winV from inter_subset_left) hmemi
    refine le_trans (Finset.sum_le_sum fun ab _ => ?_) (h1.trans (pow_le_pow_left' h2 2))
    have e : V'' = (fun z => z + pt 0 c) ⁻¹'
        ((fun y => y - pt 0 c) ⁻¹' winV ∩ endStrip (M + 1)) := by
      ext z
      simp only [hV'', mem_inter_iff, mem_preimage, add_sub_cancel_right]
    have h3 : ∫⁻ z in V'', ENNReal.ofReal ((G i ab (z + pt 0 c)) ^ 2) =
        ∫⁻ y in (fun y => y - pt 0 c) ⁻¹' winV ∩ endStrip (M + 1),
          ENNReal.ofReal ((G i ab y) ^ 2) := by
      rw [e]
      exact hmp.setLIntegral_comp_preimage_emb hemb
        (fun y => ENNReal.ofReal ((G i ab y) ^ 2)) _
    rw [h3]
    refine lintegral_mono_set fun y hy => ?_
    have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have h01 : (y - pt 0 c) 0 = y 0 := by
      have e := add_pt_zero (y - pt 0 c) 0 c
      rw [sub_add_cancel, add_zero] at e
      exact e.symm
    have h11 : (y - pt 0 c) 1 = y 1 - c := by
      have e := add_pt_one (y - pt 0 c) 0 c
      rw [sub_add_cancel] at e
      linarith
    obtain ⟨b1, b2, b3, b4⟩ := hy
    have key : y - pt 0 c ∈ winV := by
      refine ⟨?_, ?_⟩
      · rw [h01]
        exact ⟨by linarith, by linarith⟩
      · rw [h11, hc]
        exact ⟨by linarith, by linarith⟩
    exact ⟨key, show M + 1 < y 1 by linarith⟩
  have hweight : ∀ i ab, ∫⁻ y in bandR (M + 1) j,
      ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
        ENNReal.ofReal (Real.exp (2 * δ * (M + 2 + j))) *
          ∫⁻ y in bandR (M + 1) j, ENNReal.ofReal ((G i ab y) ^ 2) := by
    intro i ab
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (bandR_meas _ _) fun y hy => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have h4 : y 1 ≤ M + 1 + j + 1 := hy.2.2.2
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hsum : ∑ i, ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in bandR (M + 1) j, ENNReal.ofReal ((G i ab y) ^ 2) ≤
        (Cst * ENNReal.ofReal lam *
          ∑ i, chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 c) i)) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => hsq i).trans ?_
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => zero_le _).trans ?_
    refine pow_le_pow_left' ?_ 2
    have h0 := hbound
    simp only [hz0] at h0
    exact h0
  have efac : ENNReal.ofReal (Real.exp (2 * δ * (M + 2 + j))) * ENNReal.ofReal lam ^ 2 =
      ENNReal.ofReal (Real.exp (2 * δ * (7 / 4)) * (H + 1) ^ 2) := by
    rw [← ENNReal.ofReal_pow hlampos.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    rw [hlamdef, mul_pow, ← mul_assoc, sq (Real.exp (-(δ * c))), ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    rw [hc]
    ring
  calc ∑ i, ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in bandR (M + 1) j, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
      ≤ ∑ i, ∑ ab ∈ chartMultiIndices m, ENNReal.ofReal (Real.exp (2 * δ * (M + 2 + j))) *
          ∫⁻ y in bandR (M + 1) j, ENNReal.ofReal ((G i ab y) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => hweight i ab
    _ = ENNReal.ofReal (Real.exp (2 * δ * (M + 2 + j))) * ∑ i, ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in bandR (M + 1) j, ENNReal.ofReal ((G i ab y) ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (Real.exp (2 * δ * (M + 2 + j))) *
          (Cst * ENNReal.ofReal lam *
            ∑ i, chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 c) i)) ^ 2 :=
        mul_le_mul_left' hsum _
    _ = ENNReal.ofReal (Real.exp (2 * δ * (7 / 4)) * (H + 1) ^ 2) * Cst ^ 2 *
          (∑ i, chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 c) i)) ^ 2 := by
        rw [← efac]
        ring

/-- The square of the window norm of the source is bounded by the weighted integrals. -/
theorem window_square {n m : ℕ} {δ M c : ℝ} (hδ : 0 ≤ δ) (hc : M ≤ c)
    (χ : PlaneCoord → Fin n → ℝ) (Gχ : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
    (hGχ : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti (endStrip M) ab (fun y => χ y i) (Gχ i ab) ∧ WeightedL2 δ M (Gχ i ab)) :
    (∑ i, chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 c) i)) ^ 2 ≤
      (n : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (Real.exp (-(2 * δ * c))) *
        (3 * ∑ i, ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in band c (c + 3), wsq δ (Gχ i ab) y)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0∞, ENNReal.ofReal (Real.exp (-(2 * δ * c))) *
      (3 * ∑ i, ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in band c (c + 3), wsq δ (Gχ i ab) y) = A := ⟨_, rfl⟩
  rw [hA]
  have h1 : ∀ i, chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 c) i) ≤ A ^ (1 / 2 : ℝ) := by
    intro i
    have h2 : chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 c) i) ^ 2 ≤ A := by
      rw [← hA]
      refine (window_jet hδ hc (hGχ i)).2.trans (mul_le_mul_left' (mul_le_mul_left' ?_ _) _)
      exact Finset.single_le_sum (f := fun i => ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in band c (c + 3), wsq δ (Gχ i ab) y) (fun _ _ => zero_le _) (Finset.mem_univ i)
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h2 (by norm_num))
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h4 : ∑ i, chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 c) i) ≤
      (n : ℝ≥0∞) * A ^ (1 / 2 : ℝ) := by
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (pow_le_pow_left' h4 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast (A ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]
  norm_num

/-- The weighted jet is bounded by the sum over the bands. -/
theorem jetPow_le_bands {n m : ℕ} (δ N : ℝ) (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) :
    floerTailJetPow m δ N G ≤ ∑' j : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in bandR N j, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
  rw [tsum_sum fun _ _ => ENNReal.summable]
  unfold floerTailJetPow
  refine Finset.sum_le_sum fun i _ => ?_
  rw [tsum_sum fun _ _ => ENNReal.summable]
  exact Finset.sum_le_sum fun ab _ => endPeriod_le_tsum N
    (fun y => ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))

/-- The integrals over the thick bands are summable against the weighted jet. -/
theorem tsum_thick_jet {n m : ℕ} {δ M : ℝ} (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) :
    ∑' j : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in band (M + 1 / 4 + j) (M + 1 / 4 + j + 3), wsq δ (G i ab) y ≤
        3 * floerTailJetPow m δ M G := by
  rw [tsum_sum fun _ _ => ENNReal.summable]
  unfold floerTailJetPow
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [tsum_sum fun _ _ => ENNReal.summable, Finset.mul_sum]
  refine Finset.sum_le_sum fun ab _ => ?_
  refine (tsum_thick (M + 1 / 4) (wsq δ (G i ab))).trans (mul_le_mul_left' ?_ _)
  exact lintegral_mono_set (show endPeriod (M + 1 / 4) ⊆ endPeriod M from fun y hy =>
    ⟨hy.1, hy.2.1, le_trans (by linarith) hy.2.2⟩)

/-- A finite part plus a small remainder. -/
theorem sum_split (a S : ℕ → ℝ≥0∞) (T B P : ℝ≥0∞) (J : ℕ) (h1 : T ≤ ∑' j, a j)
    (h2 : ∀ j, J ≤ j → a j ≤ B * S j) (h3 : ∑' j, S j ≤ 3 * P) :
    T ≤ (∑ j ∈ Finset.range J, a j) + B * (3 * P) := by
  refine h1.trans ?_
  rw [← sum_add_tsum_nat_add' (f := a) (k := J) ENNReal.summable]
  refine add_le_add le_rfl ?_
  refine (ENNReal.tsum_le_tsum fun j => h2 (j + J) (Nat.le_add_left J j)).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_left'
    ((ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective J) S).trans h3) _

theorem far_bound {n m : ℕ} {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (χ : PlaneCoord → Fin n → ℝ) (Gχ : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
    (hGχ : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti (endStrip M) ab (fun y => χ y i) (Gχ i ab) ∧ WeightedL2 δ M (Gχ i ab))
    (K : ℝ≥0∞) (J j : ℕ) (hj : J ≤ j) :
    K * (∑ i, chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 (M + 1 / 4 + j)) i)) ^ 2 ≤
      K * ((n : ℝ≥0∞) ^ 2 * 3) * ENNReal.ofReal (Real.exp (-(2 * δ * J))) *
        ∑ i, ∑ ab ∈ chartMultiIndices m,
          ∫⁻ y in band (M + 1 / 4 + j) (M + 1 / 4 + j + 3), wsq δ (Gχ i ab) y := by
  have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hJj : (J : ℝ) ≤ j := Nat.cast_le.2 hj
  have h3 := window_square hδ (show M ≤ M + 1 / 4 + j by linarith) χ Gχ hGχ
  have h5 : ENNReal.ofReal (Real.exp (-(2 * δ * (M + 1 / 4 + j)))) ≤
      ENNReal.ofReal (Real.exp (-(2 * δ * J))) := by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h6 : (J : ℝ) ≤ M + 1 / 4 + j := by linarith
    have := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 2 * δ by linarith)
    linarith
  refine (mul_le_mul_left' (h3.trans (mul_le_mul_left' (mul_le_mul_right' h5 _) _)) K).trans
    (le_of_eq ?_)
  ring

theorem series_bound {N n m : ℕ} {δ M0 M : ℝ} (hδ : 0 ≤ δ) (hM0 : M0 ≤ M) (hM : 0 ≤ M)
    (Ψ : ℝ × (Fin N → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (Cst : ℝ≥0∞) (lam0 : ℝ)
    (hwin : ∀ (h : PlaneCoord → Fin N → ℝ) (χ : PlaneCoord → Fin n → ℝ) (lam : ℝ), 0 < lam →
      lam ≤ lam0 → ContinuousOn h winU → (∀ i, IsChartSobolev winU m 2 (fun y => h y i)) →
      (∑ i, chartSobolevENorm winU m 2 (fun y => h y i)) ≤ ENNReal.ofReal lam →
      (∀ i, IsChartSobolev winU m 2 (fun y => χ y i)) →
      (∀ j, IsChartSobolev winV m 2 (fun y => Ψ (y 0, h y) (χ y) j)) ∧
      ∑ j, chartSobolevENorm winV m 2 (fun y => Ψ (y 0, h y) (χ y) j) ≤
        Cst * ENNReal.ofReal lam * ∑ i, chartSobolevENorm winU m 2 (fun y => χ y i))
    (h : PlaneCoord → Fin N → ℝ) (hhc : ContinuousOn h (endStrip M0))
    (Gh : Fin N → ℕ × ℕ → PlaneCoord → ℝ)
    (hGh : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti (endStrip M0) ab (fun y => h y i) (Gh i ab) ∧ WeightedL2 δ M0 (Gh i ab))
    (Ph : ℝ≥0∞) (hPh : floerTailJetPow m δ M0 Gh = Ph) (hPhfin : Ph ≠ ⊤) (H : ℝ)
    (hH : (N : ℝ) * Real.sqrt (3 * Ph.toReal) = H)
    (hlam : Real.exp (-(δ * M)) * (H + 1) ≤ lam0)
    (χ : PlaneCoord → Fin n → ℝ) (Gχ : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
    (hGχ : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti (endStrip M) ab (fun y => χ y i) (Gχ i ab) ∧ WeightedL2 δ M (Gχ i ab))
    (q : PlaneCoord → Fin n → ℝ)
    (hq : ∀ᵐ y ∂volume.restrict (endStrip M), q y = Ψ (y 0, h y) (χ y))
    (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
    (hG : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti (endStrip (M + 1)) ab (fun y => q y i) (G i ab))
    (J : ℕ) (K : ℝ≥0∞)
    (hK : ENNReal.ofReal (Real.exp (2 * δ * (7 / 4)) * (H + 1) ^ 2) * Cst ^ 2 = K) :
    floerTailJetPow m δ (M + 1) G ≤
      (∑ j ∈ Finset.range J,
        K * (∑ i, chartSobolevENorm winU m 2 (fun z => χ (z + pt 0 (M + 1 / 4 + j)) i)) ^ 2) +
      K * ((n : ℝ≥0∞) ^ 2 * 9) * ENNReal.ofReal (Real.exp (-(2 * δ * J))) *
          floerTailJetPow m δ M Gχ := by
  have hband : ∀ j : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices m,
      ∫⁻ y in bandR (M + 1) j, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
        K * (∑ i, chartSobolevENorm winU m 2
          (fun z => χ (z + pt 0 (M + 1 / 4 + j)) i)) ^ 2 := by
    intro j
    have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hc : (M + 1 / 4 + j : ℝ) = M + j + 1 / 4 := by ring
    have hχ : ∀ i, IsChartSobolev winU m 2 (fun z => χ (z + pt 0 (M + 1 / 4 + j)) i) := fun i =>
      (window_jet hδ (show M ≤ M + 1 / 4 + j by linarith) (hGχ i)).1
    rw [← hK]
    exact band_bound hδ hM0 hc Ψ Cst lam0 hwin h hhc Gh hGh Ph hPh hPhfin hH hlam χ hχ q hq
      G hG
  have htot := (jetPow_le_bands δ (M + 1) G).trans (ENNReal.tsum_le_tsum hband)
  have hfar := fun (j : ℕ) (hj : J ≤ j) => far_bound hδ hM χ Gχ hGχ K J j hj
  have hsumS := tsum_thick_jet (m := m) (δ := δ) (M := M) Gχ
  refine (sum_split _ _ _ _ _ J htot hfar hsumS).trans (add_le_add le_rfl (le_of_eq ?_))
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
