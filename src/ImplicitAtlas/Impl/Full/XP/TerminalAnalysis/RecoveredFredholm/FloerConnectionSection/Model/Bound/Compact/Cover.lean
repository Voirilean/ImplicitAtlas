import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Cover

private theorem setIntegral_eq_of_vanish {W : Set PlaneCoord} {h : PlaneCoord → ℝ}
    (hh : ∀ x, x ∉ W → h x = 0) : ∫ x in W, h x = ∫ x, h x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hh

private theorem restrictDeriv {U V : Set PlaneCoord} (hVU : V ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) : chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have h0 : ∀ x, x ∉ V → φ x = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport fun hm => hx (hφ.2.2 hm)
  have h1 : ∀ x, x ∉ V → fderiv ℝ φ x = 0 := fun x hx => by
    by_contra hne
    exact hx (hφ.2.2 (support_fderiv_subset ℝ hne))
  have hV1 : ∀ x, x ∉ V → f x * (fderiv ℝ φ x) v = 0 := fun x hx => by simp [h1 x hx]
  have hV2 : ∀ x, x ∉ V → g x * φ x = 0 := fun x hx => by simp [h0 x hx]
  rw [setIntegral_eq_of_vanish hV1, setIntegral_eq_of_vanish hV2,
    ← setIntegral_eq_of_vanish (W := U) fun x hx => hV1 x fun hm => hx (hVU hm),
    ← setIntegral_eq_of_vanish (W := U) fun x hx => hV2 x fun hm => hx (hVU hm)]
  exact h.2.2 φ hφU

private theorem restrictWord {U V : Set PlaneCoord} (hVU : V ⊆ U) (w : List PlaneCoord)
    {f g : PlaneCoord → ℝ} (h : chartWeakDerivWord U w f g) : chartWeakDerivWord V w f g := by
  induction w generalizing g with
  | nil =>
    change f =ᵐ[volume.restrict U] g at h
    exact ae_restrict_of_ae_restrict_of_subset hVU h
  | cons v w ih =>
    obtain ⟨f', hw, hv⟩ := h
    exact ⟨f', ih hw, restrictDeriv hVU hv⟩

private theorem restrictJet {U V : Set PlaneCoord} (hVU : V ⊆ U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (h : HasChartWeakJet U k p f G) :
    HasChartWeakJet V k p f G := fun ab hab =>
  ⟨restrictWord hVU _ (h ab hab).1,
    (h ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩

private theorem normPowCover {U : Set PlaneCoord} (hU : IsOpen U) {N : ℕ}
    (V : Fin N → Set PlaneCoord) (hV : ∀ j, IsOpen (V j)) (hsub : ∀ j, V j ⊆ U)
    (hcov : U ⊆ ⋃ j, V j) {m : ℕ} {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    chartSobolevNormPow U m 2 f ≤ ∑ j, chartSobolevNormPow (V j) m 2 f := by
  obtain ⟨G,hG⟩ := hf
  rw [weakJetNormAgreement_ae U hU m 2 f G hG]
  have hj (j : Fin N) := weakJetNormAgreement_ae (V j) (hV j) m 2 f G (restrictJet (hsub j) hG)
  simp only [hj]
  unfold chartJetNormPow
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ab _ => ?_
  refine (lintegral_mono_set hcov).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [tsum_fintype]

private theorem normPowEq {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    chartSobolevNormPow U m 2 f = ENNReal.ofReal (chartSobolevNorm U m 2 f ^ 2) := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := by constructor <;> norm_num
  have hfin : chartSobolevENorm U m 2 f ≠ ⊤ :=
    (aeInvariant U hU m 2 hp f f (Filter.EventuallyEq.refl _ _) hf).2.1
  unfold chartSobolevNorm
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  rw [ENNReal.ofReal_toReal hfin]
  unfold chartSobolevENorm
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem scalarCover {U : Set PlaneCoord} (hU : IsOpen U) {N : ℕ}
    (V : Fin N → Set PlaneCoord) (hV : ∀ j, IsOpen (V j)) (hsub : ∀ j, V j ⊆ U)
    (hcov : U ⊆ ⋃ j, V j) {m : ℕ} {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    chartSobolevNorm U m 2 f ≤ ∑ j, chartSobolevNorm (V j) m 2 f := by
  have hfv (j : Fin N) : IsChartSobolev (V j) m 2 f := by
    obtain ⟨G,hG⟩ := hf
    exact ⟨G,restrictJet (hsub j) hG⟩
  have h := normPowCover hU V hV hsub hcov hf
  rw [normPowEq hU hf] at h
  simp only [normPowEq (hV _) (hfv _)] at h
  let a : Fin N → ℝ := fun j => chartSobolevNorm (V j) m 2 f
  change ENNReal.ofReal (chartSobolevNorm U m 2 f ^ 2) ≤ ∑ j, ENNReal.ofReal (a j ^ 2) at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg (a j))] at h
  have hs : chartSobolevNorm U m 2 f ^ 2 ≤ ∑ j, a j ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 h
  have ha (j : Fin N) : 0 ≤ a j := ENNReal.toReal_nonneg
  have hsum : (∑ j, a j ^ 2) ≤ (∑ j, a j) ^ 2 := by
    calc (∑ j, a j ^ 2) ≤ ∑ j, a j * (∑ i, a i) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => ha i) (Finset.mem_univ j)) (ha j)
      _ = _ := by rw [← Finset.sum_mul, pow_two]
  have hu : 0 ≤ chartSobolevNorm U m 2 f := ENNReal.toReal_nonneg
  change chartSobolevNorm U m 2 f ≤ ∑ j, a j
  have hnon : 0 ≤ ∑ j, a j := Finset.sum_nonneg fun j _ => ha j
  by_contra! hgt
  have hpos : 0 < chartSobolevNorm U m 2 f + ∑ j, a j := by linarith
  have hprod := mul_pos (sub_pos.mpr hgt) hpos
  nlinarith only [hs, hsum, hprod]

theorem finiteCoverNorm : ∀ (d m N : ℕ) (U : Set PlaneCoord) (V : Fin N → Set PlaneCoord),
    IsOpen U → (∀ j, IsOpen (V j)) → (∀ j, V j ⊆ U) → U ⊆ ⋃ j, V j →
    ∀ f : PlaneCoord → Fin d → ℝ, IsChartSobolevVec U m 2 f →
    chartSobolevNormVec U m 2 f ≤ ∑ j, chartSobolevNormVec (V j) m 2 f := by
  intro d m N U V hU hV hsub hcov f hf
  unfold chartSobolevNormVec
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => scalarCover hU V hV hsub hcov (hf i)
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Cover
