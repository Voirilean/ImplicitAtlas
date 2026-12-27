import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic

/-!
# Weak jets of an absolutely summable series

If the weak derivatives of the terms of a series are summable in `L¹` on every compact subset of
the domain, then the sums of the jets are the weak jet of the sum.  Summability of the `L²` norms
gives this and an `L²` bound of the sum.  These are the two facts behind the completeness of the
weighted section spaces (Pardon, arXiv:1309.2370v6, B.4 and C.4).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped ENNReal Topology

theorem coe_nnnorm_sq (r : ℝ) : (‖r‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (r ^ 2) := by
  show ‖r‖ₑ ^ 2 = _
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-! ### `L²` summable series -/

section Measure

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ}

theorem lintegral_sq_eq (g : α → ℝ) :
    ∫⁻ y, (‖g y‖₊ : ℝ≥0∞) ^ 2 ∂μ = eLpNorm g 2 μ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), ← ENNReal.rpow_natCast
    ((∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ) ^ (1 / (2 : ℝ≥0∞).toReal)) 2,
    ← ENNReal.rpow_mul]
  have h : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h]
  norm_num
  rfl

theorem ae_summable_of_L2 (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : ∑' n, eLpNorm (f n) 2 μ ≠ ⊤) : ∀ᵐ y ∂μ, Summable fun n => f n y := by
  set F : ℕ → α → ℝ := fun N y => ∑ i ∈ Finset.range N, ‖f i y‖ with hF
  have hFm : ∀ N, AEStronglyMeasurable (F N) μ := fun N =>
    Finset.aestronglyMeasurable_sum _ fun i _ => (hf i).norm
  have hFn : ∀ N, eLpNorm (F N) 2 μ ≤ ∑' n, eLpNorm (f n) 2 μ := by
    intro N
    have e : F N = ∑ i ∈ Finset.range N, fun y => ‖f i y‖ := by
      funext y
      simp only [hF, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le (fun i _ => (hf i).norm) one_le_two).trans ?_
    simp only [eLpNorm_norm]
    exact ENNReal.sum_le_tsum _
  have hmono : ∀ y, Monotone fun N => (‖F N y‖₊ : ℝ≥0∞) ^ 2 := by
    intro y a b hab
    have h1 : F a y ≤ F b y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ => norm_nonneg _
    have h0 : 0 ≤ F a y := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : ‖F a y‖₊ ≤ ‖F b y‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_of_nonneg h0,
        Real.norm_of_nonneg (h0.trans h1)]
      exact h1
    exact pow_le_pow_left' (ENNReal.coe_le_coe.2 h2) 2
  have hm2 : ∀ N, AEMeasurable (fun y => (‖F N y‖₊ : ℝ≥0∞) ^ 2) μ := fun N =>
    ((hFm N).aemeasurable.nnnorm.coe_nnreal_ennreal).pow_const 2
  have hsup : ∫⁻ y, ⨆ N, (‖F N y‖₊ : ℝ≥0∞) ^ 2 ∂μ ≤ (∑' n, eLpNorm (f n) 2 μ) ^ 2 := by
    rw [lintegral_iSup' hm2 (Eventually.of_forall hmono)]
    refine iSup_le fun N => ?_
    rw [lintegral_sq_eq]
    exact pow_le_pow_left' (hFn N) 2
  have hfin := ae_lt_top' (AEMeasurable.iSup hm2)
    (ne_top_of_le_ne_top (ENNReal.pow_ne_top h) hsup)
  filter_upwards [hfin] with y hy
  have hb : ∀ N, F N y ≤ ((⨆ N, (‖F N y‖₊ : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ)).toReal := by
    intro N
    have h0 : 0 ≤ F N y := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1 : (‖F N y‖₊ : ℝ≥0∞) ≤ (⨆ N, (‖F N y‖₊ : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) := by
      refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow (le_iSup _ N) (by norm_num))
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have h2 := ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hy.ne) h1
    rwa [ENNReal.coe_toReal, coe_nnnorm, Real.norm_of_nonneg h0] at h2
  exact Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) hb)

theorem eLpNorm_tsum_le (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hs : ∀ᵐ y ∂μ, Summable fun n => f n y) :
    eLpNorm (fun y => ∑' n, f n y) 2 μ ≤ ∑' n, eLpNorm (f n) 2 μ := by
  have hm : ∀ N, AEStronglyMeasurable (fun y => ∑ i ∈ Finset.range N, f i y) μ := fun N =>
    Finset.aestronglyMeasurable_sum _ fun i _ => hf i
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hm _
    (hs.mono fun y hy => hy.hasSum.tendsto_sum_nat)).trans ?_
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun N => ?_)
  have e : (fun y => ∑ i ∈ Finset.range N, f i y) = ∑ i ∈ Finset.range N, f i := by
    funext y
    simp only [Finset.sum_apply]
  rw [e]
  exact (eLpNorm_sum_le (fun i _ => hf i) one_le_two).trans (ENNReal.sum_le_tsum _)

end Measure

/-! ### Series of functions on a plane domain -/

/-- Each term is measurable on `U` and the series of the `L¹` norms converges on every compact
subset of `U`. -/
def CompactSummable (U : Set PlaneCoord) (f : ℕ → PlaneCoord → ℝ) : Prop :=
  (∀ n, AEStronglyMeasurable (f n) (volume.restrict U)) ∧
    ∀ K : Set PlaneCoord, IsCompact K → K ⊆ U → ∑' n, ∫⁻ y in K, ‖f n y‖₊ ≠ ⊤

theorem compactSummable_of_L2 {U : Set PlaneCoord} {f : ℕ → PlaneCoord → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (f n) (volume.restrict U))
    {a : ℕ → ℝ≥0∞} (ha : ∑' n, a n ≠ ⊤)
    (h : ∀ K : Set PlaneCoord, IsCompact K → K ⊆ U → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ n, eLpNorm (f n) 2 (volume.restrict K) ≤ C * a n) : CompactSummable U f := by
  refine ⟨hm, fun K hK hKU => ?_⟩
  obtain ⟨C, hC, hb⟩ := h K hK hKU
  set V : ℝ≥0∞ := (volume.restrict K) univ ^ (1 / 2 : ℝ) with hV
  have hVfin : V ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  have hle : ∀ n, ∫⁻ y in K, ‖f n y‖₊ ≤ (C * V) * a n := by
    intro n
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K)
      (p := 1) (q := 2) one_le_two ((hm n).mono_measure (Measure.restrict_mono hKU le_rfl))
    have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
    rw [eLpNorm_one_eq_lintegral_enorm, e] at h1
    refine le_trans h1 ?_
    rw [mul_right_comm]
    exact mul_le_mul_right' (hb n) _
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC hVfin) ha

theorem ae_summable_of_compactSummable {U : Set PlaneCoord} {f : ℕ → PlaneCoord → ℝ}
    (hf : CompactSummable U f) {K : Set PlaneCoord} (hK : IsCompact K) (hKU : K ⊆ U) :
    (∀ᵐ y ∂(volume.restrict K), Summable fun n => f n y) ∧
      ∫⁻ y in K, ∑' n, (‖f n y‖₊ : ℝ≥0∞) ≠ ⊤ := by
  have hm : ∀ n, AEMeasurable (fun y => (‖f n y‖₊ : ℝ≥0∞)) (volume.restrict K) := fun n =>
    ((hf.1 n).mono_measure (Measure.restrict_mono hKU le_rfl)).aemeasurable.nnnorm.coe_nnreal_ennreal
  have h1 : ∫⁻ y in K, ∑' n, (‖f n y‖₊ : ℝ≥0∞) ≠ ⊤ := by
    rw [lintegral_tsum hm]
    exact hf.2 K hK hKU
  refine ⟨?_, h1⟩
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) h1] with y hy
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 hy.ne)

theorem locallyIntegrableOn_tsum {U : Set PlaneCoord} (hU : IsOpen U) {f : ℕ → PlaneCoord → ℝ}
    (hf : CompactSummable U f) : LocallyIntegrableOn (fun y => ∑' n, f n y) U volume := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK => ?_
  obtain ⟨hs, hfin⟩ := ae_summable_of_compactSummable hf hK hKU
  have hm : ∀ n, AEStronglyMeasurable (f n) (volume.restrict K) := fun n =>
    (hf.1 n).mono_measure (Measure.restrict_mono hKU le_rfl)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun N => Finset.aestronglyMeasurable_sum (Finset.range N) fun n _ => hm n)
    (hs.mono fun y hy => hy.hasSum.tendsto_sum_nat), ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun y => ?_) hfin.lt_top
  show (‖∑' n, f n y‖₊ : ℝ≥0∞) ≤ ∑' n, (‖f n y‖₊ : ℝ≥0∞)
  by_cases h : Summable fun n => ‖f n y‖₊
  · rw [← ENNReal.coe_tsum h]
    exact ENNReal.coe_le_coe.2 (nnnorm_tsum_le h)
  · have e : (∑' n, (‖f n y‖₊ : ℝ≥0∞)) = ⊤ := by
      by_contra hc
      exact h (ENNReal.tsum_coe_ne_top_iff_summable.1 hc)
    rw [e]
    exact le_top

private theorem integral_tsum_test {U : Set PlaneCoord} {f : ℕ → PlaneCoord → ℝ}
    (hf : CompactSummable U f) {ψ : PlaneCoord → ℝ} (hψ : Continuous ψ) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKU : K ⊆ U) (h0 : ∀ y, y ∉ K → ψ y = 0) :
    (∫ x in U, (∑' n, f n x) * ψ x) = ∑' n, ∫ x in U, f n x * ψ x := by
  have hcs : HasCompactSupport ψ := HasCompactSupport.intro hK h0
  obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hcs
  have hm : ∀ n, AEStronglyMeasurable (fun x => f n x * ψ x) (volume.restrict U) := fun n =>
    (hf.1 n).mul hψ.aestronglyMeasurable
  have hle : ∀ n, ∫⁻ x in U, ‖f n x * ψ x‖₊ ≤
      ENNReal.ofReal C * ∫⁻ x in K, ‖f n x‖₊ := by
    intro n
    have h1 : ∫⁻ x in U, ‖f n x * ψ x‖₊ ≤
        ∫⁻ x in U, K.indicator (fun x => ENNReal.ofReal C * ‖f n x‖₊) x := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, nnnorm_mul, ENNReal.coe_mul, mul_comm]
        refine mul_le_mul_right' ?_ _
        show ‖ψ x‖ₑ ≤ _
        rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hC x)
      · rw [indicator_of_not_mem hx, h0 x hx, mul_zero]
        simp
    refine h1.trans (le_of_eq ?_)
    rw [lintegral_indicator hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_eq_self_of_subset_left hKU, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsum : ∑' n, ∫⁻ x in U, ‖f n x * ψ x‖₊ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf.2 K hK hKU)
  simp only [← tsum_mul_right]
  exact integral_tsum hm hsum

/-- The sum of weak derivative pairs is a weak derivative pair. -/
theorem weakDeriv_tsum {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g : ℕ → PlaneCoord → ℝ} (hd : ∀ n, chartWeakDeriv U v (f n) (g n))
    (hf : CompactSummable U f) (hg : CompactSummable U g) :
    chartWeakDeriv U v (fun y => ∑' n, f n y) (fun y => ∑' n, g n y) := by
  refine ⟨locallyIntegrableOn_tsum hU hf, locallyIntegrableOn_tsum hU hg, fun φ hφ => ?_⟩
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have h0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := by
    intro y hy
    rw [fderiv_of_not_mem_tsupport ℝ hy]
    rfl
  rw [integral_tsum_test hf hdφ hφ.2.1 hφ.2.2 h0,
    integral_tsum_test hg (hφ.1 0).continuous hφ.2.1 hφ.2.2
      (fun y hy => image_eq_zero_of_nmem_tsupport hy), ← tsum_neg]
  exact tsum_congr fun n => (hd n).2.2 φ hφ

theorem mem_multiIndices {k a b : ℕ} : (a, b) ∈ chartMultiIndices k ↔ a + b ≤ k := by
  simp [chartMultiIndices]
  omega

/-- The sums of the weak jets are the weak jet of the sum. -/
theorem weakJet_tsum {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : ℕ → PlaneCoord → ℝ} {G : ℕ → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ n, ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti U ab (f n) (G n ab))
    (hs : ∀ ab ∈ chartMultiIndices k, CompactSummable U (fun n => G n ab)) :
    ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti U ab (fun y => ∑' n, f n y) (fun y => ∑' n, G n ab y) := by
  have edge : ∀ ab cd : ℕ × ℕ, ab ∈ chartMultiIndices k → cd ∈ chartMultiIndices k →
      ∀ v : PlaneCoord, chartDirectionWord cd = v :: chartDirectionWord ab →
      chartWeakDeriv U v (fun y => ∑' n, G n ab y) (fun y => ∑' n, G n cd y) := by
    intro ab cd hab hcd v hw
    refine weakDeriv_tsum hU (fun n => ?_) (hs ab hab) (hs cd hcd)
    have h1 := hG n cd hcd
    unfold chartWeakDerivMulti at h1
    rw [hw] at h1
    obtain ⟨h, hh, hd⟩ := h1
    have e := word_unique hU _ _ _ _ hh (hG n ab hab)
    have h2 : chartWeakDerivWord U [v] h (G n cd) :=
      ⟨h, show h =ᵐ[volume.restrict U] h from EventuallyEq.rfl, hd⟩
    obtain ⟨h', hh', hd'⟩ := word_congr_left e [v] _ h2
    have e' : h' =ᵐ[volume.restrict U] G n ab :=
      (show G n ab =ᵐ[volume.restrict U] h' from hh').symm
    refine ⟨?_, hd'.2.1, fun φ hφ => ?_⟩
    · refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK => ?_
      exact (hd'.1.integrableOn_compact_subset hKU hK).congr
        (ae_restrict_of_ae_restrict_of_subset hKU e')
    · rw [← hd'.2.2 φ hφ]
      refine integral_congr_ae ?_
      filter_upwards [e'] with x hx
      rw [hx]
  have words : ∀ a b : ℕ, a + b ≤ k →
      chartWeakDerivMulti U (a, b) (fun y => ∑' n, f n y) (fun y => ∑' n, G n (a, b) y) := by
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero =>
        intro h
        have h00 : (0, 0) ∈ chartMultiIndices k := mem_multiIndices.mpr (by omega)
        have e : ∀ᵐ y ∂(volume.restrict U), ∀ n, f n y = G n (0, 0) y :=
          ae_all_iff.2 fun n => hG n (0, 0) h00
        show (fun y => ∑' n, f n y) =ᵐ[volume.restrict U] fun y => ∑' n, G n (0, 0) y
        filter_upwards [e] with y hy
        exact tsum_congr hy
      | succ b ih =>
        intro h
        have hb : 0 + b ≤ k := by omega
        have hw : chartDirectionWord (0, b + 1) = planeDir 1 :: chartDirectionWord (0, b) := by
          simp [chartDirectionWord, List.replicate_succ]
        unfold chartWeakDerivMulti
        rw [hw]
        exact ⟨_, ih hb, edge _ _ (mem_multiIndices.mpr hb) (mem_multiIndices.mpr h) _ hw⟩
    | succ a ih =>
      intro b h
      have ha : a + b ≤ k := by omega
      have hw : chartDirectionWord (a + 1, b) = planeDir 0 :: chartDirectionWord (a, b) := by
        simp [chartDirectionWord, List.replicate_succ]
      unfold chartWeakDerivMulti
      rw [hw]
      exact ⟨_, ih b ha, edge _ _ (mem_multiIndices.mpr ha) (mem_multiIndices.mpr h) _ hw⟩
  rintro ⟨a, b⟩ hab
  exact words a b (mem_multiIndices.mp hab)

/-! ### Jets and chart norms -/

theorem eLpNorm_jet_le_enorm {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices k, chartWeakDerivMulti U ab f (G ab))
    {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices k) :
    eLpNorm (G ab) 2 (volume.restrict U) ≤ chartSobolevENorm U k 2 f := by
  have h1 := jet_le_enorm hU hG
  have h2 : eLpNorm (G ab) 2 (volume.restrict U) ^ 2 ≤ chartSobolevENorm U k 2 f ^ 2 := by
    refine le_trans ?_ h1
    rw [jetPow_eq, ← lintegral_sq_eq]
    exact le_trans (le_of_eq (lintegral_congr fun y => coe_nnnorm_sq _))
      (Finset.single_le_sum (f := fun cd => ∫⁻ y in U, ENNReal.ofReal ((G cd y) ^ 2))
        (fun _ _ => zero_le _) hab)
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [sq_rpow_half, sq_rpow_half] at h3

private theorem sum_sq_le (s : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ≥0∞) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  have h : ∀ i ∈ s, a i ^ 2 ≤ a i * ∑ j ∈ s, a j := fun i hi => by
    rw [sq]
    exact mul_le_mul_left' (Finset.single_le_sum (fun _ _ => zero_le _) hi) _
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, sq]

theorem enorm_le_sum_eLpNorm {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (h : HasChartWeakJet U k 2 f G) :
    chartSobolevENorm U k 2 f ≤
      ∑ ab ∈ chartMultiIndices k, eLpNorm (G ab) 2 (volume.restrict U) := by
  refine (enorm_le_jet h).trans ?_
  rw [jetPow_eq]
  have e : ∀ ab, ∫⁻ y in U, ENNReal.ofReal ((G ab y) ^ 2) =
      eLpNorm (G ab) 2 (volume.restrict U) ^ 2 := by
    intro ab
    rw [← lintegral_sq_eq]
    exact lintegral_congr fun y => (coe_nnnorm_sq _).symm
  simp only [e]
  exact (ENNReal.rpow_le_rpow (sum_sq_le _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (sq_rpow_half _).le

/-! ### Periodic functions on the end -/

/-- On a compact subset of the open end, the `L²` norm of a periodic function is bounded by its
norm over one period. -/
theorem periodic_L2_bound {N : ℝ} {K : Set PlaneCoord} (hK : IsCompact K) (hKU : K ⊆ endStrip N) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : PlaneCoord → ℝ, Function.Periodic g (planeDir 0) →
      eLpNorm g 2 (volume.restrict K) ≤ C * eLpNorm g 2 (volume.restrict (endPeriod N)) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ y ∈ K, |y 0| ≤ M := by
    obtain ⟨R, hR⟩ := (hK.image cont0).isBounded.exists_norm_le
    obtain ⟨M, hM⟩ := exists_nat_ge R
    exact ⟨M, fun y hy => (Real.norm_eq_abs _ ▸ hR _ ⟨y, hy, rfl⟩).trans hM⟩
  set s : Finset ℤ := Finset.Icc (-(M : ℤ) - 1) M with hs
  set v : ℤ → PlaneCoord := fun m => -(m • planeDir 0) with hv
  set S : ℤ → Set PlaneCoord := fun m => (fun y => y + v m) ⁻¹' endPeriod N with hS
  have hv0 : ∀ (m : ℤ) (y : PlaneCoord), (y + v m) 0 = y 0 - m := by
    intro m y
    simp only [hv, ← Int.cast_smul_eq_zsmul ℝ]
    show y 0 + -((m : ℝ) * (planeDir 0 : PlaneCoord) 0) = y 0 - m
    simp [planeDir, sub_eq_add_neg]
  have hv1 : ∀ (m : ℤ) (y : PlaneCoord), (y + v m) 1 = y 1 := by
    intro m y
    simp only [hv, ← Int.cast_smul_eq_zsmul ℝ]
    show y 1 + -((m : ℝ) * (planeDir 0 : PlaneCoord) 1) = y 1
    simp [planeDir]
  have hcov : K ⊆ ⋃ m ∈ s, S m := by
    intro y hy
    have h1 := abs_le.1 (hM y hy)
    refine mem_iUnion₂.2 ⟨⌊y 0⌋, ?_, ?_⟩
    · rw [hs, Finset.mem_Icc]
      constructor
      · have h2 : (-(M : ℤ)) ≤ ⌊y 0⌋ := Int.le_floor.2 (by push_cast; exact h1.1)
        omega
      · have h2 : ⌊y 0⌋ ≤ ⌊((M : ℤ) : ℝ)⌋ := Int.floor_le_floor (by push_cast; exact h1.2)
        rwa [Int.floor_intCast] at h2
    · show 0 ≤ (y + v ⌊y 0⌋) 0 ∧ (y + v ⌊y 0⌋) 0 < 1 ∧ N ≤ (y + v ⌊y 0⌋) 1
      rw [hv0, hv1]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _, (hKU hy).le⟩
  refine ⟨(s.card : ℝ≥0∞) ^ (1 / 2 : ℝ), ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.natCast_ne_top _), fun g hg => ?_⟩
  have hper : ∀ (m : ℤ) (y : PlaneCoord), g (y + v m) = g y := by
    intro m y
    have h := (hg.zsmul (-m)) y
    rwa [neg_zsmul] at h
  have hS1 : ∀ m : ℤ, ∫⁻ y in S m, (‖g y‖₊ : ℝ≥0∞) ^ 2 =
      ∫⁻ y in endPeriod N, (‖g y‖₊ : ℝ≥0∞) ^ 2 := by
    intro m
    have h := (measurePreserving_add_right volume (v m)).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight (v m)).measurableEmbedding (fun y => (‖g y‖₊ : ℝ≥0∞) ^ 2)
      (endPeriod N)
    simp only [hper] at h
    exact h
  have key : eLpNorm g 2 (volume.restrict K) ^ 2 ≤
      (s.card : ℝ≥0∞) * eLpNorm g 2 (volume.restrict (endPeriod N)) ^ 2 := by
    rw [← lintegral_sq_eq, ← lintegral_sq_eq]
    have h1 : ∀ t : Finset ℤ, ∫⁻ y in ⋃ m ∈ t, S m, (‖g y‖₊ : ℝ≥0∞) ^ 2 ≤
        ∑ m ∈ t, ∫⁻ y in S m, (‖g y‖₊ : ℝ≥0∞) ^ 2 := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (lintegral_union_le _ _ _).trans (add_le_add_left ih _)
    refine (lintegral_mono_set hcov).trans ((h1 s).trans (le_of_eq ?_))
    simp only [hS1, Finset.sum_const, nsmul_eq_mul]
  have h2 := ENNReal.rpow_le_rpow key (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h2
  rwa [sq_rpow_half, sq_rpow_half] at h2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels

end
