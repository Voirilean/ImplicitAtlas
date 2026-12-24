import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange

/-! `L^p` bound for the pullback along a smooth coordinate change (Pardon arXiv:1309.2370v6,
B.1.6 and B.4).  The bound is the Jacobian of the inverse on a compact image, which also shows
that composition respects almost-everywhere equality. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

open MeasureTheory Set
open scoped ENNReal

/-- The pushforward of Lebesgue measure on `W` under a chart change is dominated by a constant
times Lebesgue measure on any set containing `Φ '' W`. -/
theorem map_restrict_le (U : Set PlaneCoord) (hU : IsOpen U) (Φ : PlaneCoord → PlaneCoord)
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ U) (hinv : HasSmoothChartInverse U Φ)
    (W : Set PlaneCoord) (hW : IsOpen W) (hWU : IsChartRelCompact W U)
    (V' : Set PlaneCoord) (hV' : IsOpen V') (hm : Set.MapsTo Φ (closure W) V') :
    ∃ M : ℝ, 0 ≤ M ∧ Measure.map Φ (volume.restrict W) ≤
      ENNReal.ofReal M • volume.restrict V' := by
  obtain ⟨ho, Ψ, hΨ, hleft⟩ := hinv
  have hclU : closure W ⊆ U := hWU.2
  have hWsub : W ⊆ U := subset_closure.trans hclU
  have hK : IsCompact (Φ '' closure W) :=
    hWU.1.image_of_continuousOn ((hΦ 0).continuousOn.mono hclU)
  have hKsub : Φ '' closure W ⊆ Φ '' U := image_subset Φ hclU
  have hdet : ContinuousOn (fun y => (fderiv ℝ Ψ y).det) (Φ '' U) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hΨ 1).continuousOn_fderiv_of_isOpen ho (by norm_num))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hdet.mono hKsub)
  refine ⟨max M 0, le_max_right _ _, Measure.le_iff.2 fun A hA => ?_⟩
  have haem : AEMeasurable Φ (volume.restrict W) :=
    ((hΦ 0).continuousOn.mono hWsub).aemeasurable hW.measurableSet
  rw [Measure.map_apply_of_aemeasurable haem hA, Measure.restrict_apply' hW.measurableSet,
    Measure.smul_apply, Measure.restrict_apply' hV'.measurableSet, smul_eq_mul]
  set s : Set PlaneCoord := (Φ '' U ∩ Ψ ⁻¹' W) ∩ A with hs
  have hsm : MeasurableSet s :=
    ((hΨ 0).continuousOn.isOpen_inter_preimage ho hW).measurableSet.inter hA
  have hback : ∀ y ∈ Φ '' U, Φ (Ψ y) = y := by
    rintro y ⟨x, hx, rfl⟩
    rw [hleft hx]
  have himage : Ψ '' s = Φ ⁻¹' A ∩ W := by
    ext x
    constructor
    · rintro ⟨y, ⟨⟨hyU, hyW⟩, hyA⟩, rfl⟩
      exact ⟨show Φ (Ψ y) ∈ A by rwa [hback y hyU], hyW⟩
    · rintro ⟨hxA, hxW⟩
      have hx : Ψ (Φ x) = x := hleft (hWsub hxW)
      exact ⟨Φ x, ⟨⟨mem_image_of_mem Φ (hWsub hxW), show Ψ (Φ x) ∈ W by rwa [hx]⟩, hxA⟩, hx⟩
  have hinj : InjOn Ψ s := by
    intro a ha b hb hab
    have := congrArg Φ hab
    rwa [hback a ha.1.1, hback b hb.1.1] at this
  have hder : ∀ y ∈ s, HasFDerivWithinAt Ψ (fderiv ℝ Ψ y) s y := fun y hy =>
    ((((hΨ 1).contDiffAt (ho.mem_nhds hy.1.1)).differentiableAt
      (by norm_num)).hasFDerivAt).hasFDerivWithinAt
  have hsK : s ⊆ Φ '' closure W := by
    rintro y ⟨⟨hyU, hyW⟩, -⟩
    exact ⟨Ψ y, subset_closure hyW, hback y hyU⟩
  have hsV : s ⊆ A ∩ V' := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := hsK hy
    exact ⟨hy.2, hxy ▸ hm hx⟩
  rw [← himage, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hsm hder hinj]
  calc ∫⁻ y in s, ENNReal.ofReal |(fderiv ℝ Ψ y).det|
      ≤ ∫⁻ _ in s, ENNReal.ofReal (max M 0) := by
        refine setLIntegral_mono measurable_const fun y hy => ENNReal.ofReal_le_ofReal ?_
        rw [← Real.norm_eq_abs]
        exact (hM y (hsK hy)).trans (le_max_left _ _)
    _ = ENNReal.ofReal (max M 0) * volume s := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (max M 0) * volume (A ∩ V') := mul_le_mul_left' (measure_mono hsV) _

/-- Pullback along a smooth coordinate change is bounded on `L^p`. -/
theorem pullbackLpBound :
    ∀ U V : Set PlaneCoord, IsOpen U → IsOpen V →
      ∀ Φ : PlaneCoord → PlaneCoord, (∀ r : ℕ, ContDiffOn ℝ r Φ U) → Set.MapsTo Φ U V →
      HasSmoothChartInverse U Φ →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∀ V' : Set PlaneCoord, IsOpen V' → IsChartRelCompact V' V →
      Set.MapsTo Φ (closure W) V' →
      ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ℝ, Memℒp f p (volume.restrict V') →
        Memℒp (fun x => f (Φ x)) p (volume.restrict W) ∧
        eLpNorm (fun x => f (Φ x)) p (volume.restrict W) ≤
          ENNReal.ofReal C * eLpNorm f p (volume.restrict V') := by
  intro U V hU _ Φ hΦ _ hinv W hW hWU V' hV' _ hm p hp
  obtain ⟨M, -, hle⟩ := map_restrict_le U hU Φ hΦ hinv W hW hWU V' hV' hm
  have hpt : p ≠ ∞ := hp.2.ne
  set c : ℝ≥0∞ := ENNReal.ofReal M ^ (1 / p).toReal with hc
  have hct : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨c.toReal + 1, by positivity, fun f hf => ?_⟩
  have haem : AEMeasurable Φ (volume.restrict W) :=
    ((hΦ 0).continuousOn.mono (subset_closure.trans hWU.2)).aemeasurable hW.measurableSet
  have hmem : Memℒp f p (Measure.map Φ (volume.restrict W)) :=
    (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hle
  refine ⟨(memℒp_map_measure_iff hmem.1 haem).1 hmem, ?_⟩
  calc eLpNorm (fun x => f (Φ x)) p (volume.restrict W)
      = eLpNorm f p (Measure.map Φ (volume.restrict W)) :=
        (eLpNorm_map_measure hmem.1 haem).symm
    _ ≤ eLpNorm f p (ENNReal.ofReal M • volume.restrict V') := eLpNorm_mono_measure f hle
    _ = c * eLpNorm f p (volume.restrict V') := by
        rw [eLpNorm_smul_measure_of_ne_top hpt, smul_eq_mul]
    _ ≤ ENNReal.ofReal (c.toReal + 1) * eLpNorm f p (volume.restrict V') := by
        refine mul_le_mul_right' ?_ _
        calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hct).symm
          _ ≤ ENNReal.ofReal (c.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
