import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic

/-!
Chart Sobolev helpers for the weighted tail estimate: monotonicity, classical derivatives as weak
derivatives, comparison of jets and translations.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped ENNReal ContDiff Topology

theorem index_mono {m k : ℕ} (h : m ≤ k) : chartMultiIndices m ⊆ chartMultiIndices k := by
  intro ab hab
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
  omega

theorem enorm_mono_order {U : Set PlaneCoord} {m k : ℕ} (h : m ≤ k) (f : PlaneCoord → ℝ) :
    chartSobolevENorm U m 2 f ≤ chartSobolevENorm U k 2 f := by
  unfold chartSobolevENorm chartSobolevNormPow
  refine ENNReal.rpow_le_rpow (le_iInf₂ fun G hG => ?_) (by positivity)
  exact iInf₂_le_of_le G (fun ab hab => hG ab (index_mono h hab))
    (Finset.sum_le_sum_of_subset (index_mono h))

theorem jet_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k 2 f G) :
    HasChartWeakJet V k 2 f G := fun ab hab =>
  ⟨word_restrict hV hU h _ _ _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono h le_rfl)⟩

theorem sob_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) : IsChartSobolev V k 2 f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, jet_restrict hV hU h hG⟩

theorem enorm_mono_set {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U) {k : ℕ}
    (f : PlaneCoord → ℝ) : chartSobolevENorm V k 2 f ≤ chartSobolevENorm U k 2 f := by
  unfold chartSobolevENorm chartSobolevNormPow
  refine ENNReal.rpow_le_rpow (le_iInf₂ fun G hG => ?_) (by positivity)
  exact iInf₂_le_of_le G (jet_restrict hV hU h hG)
    (Finset.sum_le_sum fun ab _ => lintegral_mono_set h)

theorem enorm_ne_top {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : chartSobolevENorm U k 2 f ≠ ⊤ := by
  obtain ⟨G, hG⟩ := hf
  refine ne_top_of_le_ne_top ?_ (enorm_le_jet hG)
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
  rw [jetPow_eq]
  refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
  exact sq_finite (hG ab hab).2

/-! ### Classical derivatives -/

/-- Classical iterated directional derivative along a word. -/
def dword : List PlaneCoord → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | [], f => f
  | v :: w, f => fun y => fderiv ℝ (dword w f) y v

theorem dword_smooth {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ w : List PlaneCoord, ContDiff ℝ ∞ (dword w f)
  | [] => hf
  | _ :: w => ((dword_smooth hf w).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact le_rfl)).clm_apply
      contDiff_const

theorem weak_smooth {U : Set PlaneCoord} {g : PlaneCoord → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : PlaneCoord) : chartWeakDeriv U v g (fun y => fderiv ℝ g y v) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hg' : Continuous fun y => fderiv ℝ g y v :=
    (hg.continuous_fderiv h1).clm_apply continuous_const
  refine ⟨hg.continuous.locallyIntegrable.locallyIntegrableOn U,
    hg'.locallyIntegrable.locallyIntegrableOn U, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφU⟩ := hφ
  have hφ1 : ContDiff ℝ 1 φ := hφs 1
  have hφ' : Continuous fun y => fderiv ℝ φ y v :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hφ'c : HasCompactSupport fun y => fderiv ℝ φ y v := hφc.fderiv_apply (𝕜 := ℝ) v
  have z1 : ∀ x ∉ U, g x * (fderiv ℝ φ x) v = 0 := by
    intro x hx
    have : x ∉ tsupport φ := fun h => hx (hφU h)
    rw [fderiv_of_not_mem_tsupport ℝ this]
    simp
  have z2 : ∀ x ∉ U, fderiv ℝ g x v * φ x = 0 := by
    intro x hx
    have : x ∉ tsupport φ := fun h => hx (hφU h)
    rw [image_eq_zero_of_nmem_tsupport this, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hg'.mul hφ1.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    ((hg.continuous.mul hφ').integrable_of_hasCompactSupport (hφ'c.mul_left))
    ((hg.continuous.mul hφ1.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    (hg.differentiable h1) (hφ1.differentiable le_rfl)

theorem word_smooth {U : Set PlaneCoord} {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ w : List PlaneCoord, chartWeakDerivWord U w f (dword w f)
  | [] => show f =ᵐ[volume.restrict U] f from EventuallyEq.rfl
  | v :: w => ⟨dword w f, word_smooth hf w, weak_smooth (dword_smooth hf w) v⟩

theorem sob_smooth {U : Set PlaneCoord} (hU : IsOpen U) (hUb : Bornology.IsBounded U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) : IsChartSobolev U k 2 f := by
  refine ⟨fun ab => dword (chartDirectionWord ab) f, fun ab _ => ⟨word_smooth hf _, ?_⟩⟩
  have hc : Continuous (dword (chartDirectionWord ab) f) := (dword_smooth hf _).continuous
  have hcomp : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  refine Memℒp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
  exact hC y (subset_closure hy)

/-! ### Comparison of jets -/

theorem jets_sq_le {O V : Set PlaneCoord} (hO : IsOpen O) (hV : IsOpen V) {m : ℕ}
    {p q : PlaneCoord → ℝ} {J : ℕ × ℕ → PlaneCoord → ℝ}
    (hJ : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti O ab p (J ab))
    (hq : IsChartSobolev V m 2 q) (hpq : p =ᵐ[volume.restrict (V ∩ O)] q) :
    ∑ ab ∈ chartMultiIndices m, ∫⁻ y in V ∩ O, ENNReal.ofReal ((J ab y) ^ 2) ≤
      chartSobolevENorm V m 2 q ^ 2 := by
  obtain ⟨H, hH⟩ := hq
  have hVO : IsOpen (V ∩ O) := hV.inter hO
  refine le_trans ?_ (jet_le_enorm hV fun ab hab => (hH ab hab).1)
  rw [jetPow_eq]
  refine Finset.sum_le_sum fun ab hab => ?_
  have h1 := word_restrict hVO hO inter_subset_right _ _ _ (hJ ab hab)
  have h2 := word_restrict hVO hV inter_subset_left _ _ _ (hH ab hab).1
  have h3 : J ab =ᵐ[volume.restrict (V ∩ O)] H ab :=
    weakWordUnique_ae _ hVO _ _ _ _ _ hpq h1 h2
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_mono_set inter_subset_left)
  filter_upwards [h3] with y hy
  rw [hy]

/-! ### Translations and sums -/

theorem lintegral_shift (c : PlaneCoord) {S T : Set PlaneCoord}
    (e : S = (fun y => y + c) ⁻¹' T) (φ : PlaneCoord → ℝ≥0∞) :
    ∫⁻ y in S, φ (y + c) = ∫⁻ y in T, φ y := by
  rw [e]
  exact (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
    (Homeomorph.addRight c).measurableEmbedding φ _

theorem shift_box (a b c d h : ℝ) :
    box a b c d = (fun y => y + pt 0 h) ⁻¹' box a b (c + h) (d + h) := by
  ext y
  simp only [box, mem_preimage, mem_setOf_eq, add_pt_zero, add_pt_one, add_zero, mem_Ioo]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

theorem jet_shift {O V : Set PlaneCoord} (hO : IsOpen O) (hV : IsOpen V) {c : PlaneCoord}
    (hVO : V ⊆ (fun y => y + c) ⁻¹' O) {m : ℕ} {p : PlaneCoord → ℝ}
    {J : ℕ × ℕ → PlaneCoord → ℝ}
    (hJ : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti O ab p (J ab)) :
    ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti V ab (fun y => p (y + c)) (fun y => J ab (y + c)) := by
  intro ab hab
  have hw := word_translate hO c _ _ _ (hJ ab hab)
  exact word_restrict hV (hO.preimage (continuous_id.add continuous_const)) hVO _ _ _ hw

theorem sum_sq_le {ι : Type*} [Fintype ι] (a : ι → ℝ≥0∞) :
    (∑ i, a i) ^ 2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, a i ^ 2 := by
  have h4 := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset ι) a (p := 2)
    (by norm_num)
  norm_num [ENNReal.rpow_two] at h4
  exact h4

theorem sq_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  rw [sq (∑ i ∈ s, a i), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_left' (Finset.single_le_sum (fun _ _ => zero_le _) hi) _

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end
