import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeck

/-!
# Weighted Sobolev integral bound on a finite bubble neck (Pardon (B.6.3))

Proves `ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck.FiniteNeckIntegralBound`:
for any finite index type `ι`, Sobolev order `k`, and weight `0 < δ < 1`,
any jet `(f, G)` on `bubbleNeck S` (`S > 4`) supported a.e. in the two
transition bands `[S - 1, S] ∪ [5S, 5S + 1]` with pointwise frame-norm-square
bound `≤ C * exp(-2S)` has weighted squared norm
`b ≤ 2 * (∑ j ≤ k, 2^j) * C * exp(-2(1 - δ)S)`.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Integral.Basic

private def planeToProd : PlaneCoord ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_planeToProd :
    MeasurePreserving planeToProd volume volume :=
  (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).trans
    (MeasureTheory.volume_preserving_finTwoArrow ℝ)

private lemma volume_rect (a b : ℝ) :
    volume {y : PlaneCoord | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 ∈ Icc a b} = ENNReal.ofReal (b - a) := by
  have hpre :
      {y : PlaneCoord | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 ∈ Icc a b} =
        planeToProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Icc a b) := by
    ext y
    simp [planeToProd]
    rfl
  rw [hpre, volume_preserving_planeToProd.measure_preimage
    (measurableSet_Ico.prod measurableSet_Icc).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
  norm_num

private lemma frameNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ frameNormSq v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

private lemma frameNormSq_zero {ι : Type*} [Fintype ι] :
    frameNormSq (0 : ι → ℝ) = 0 := by
  simp [frameNormSq]

private lemma covTensorNormSq_nonneg {ι : Type*} [Fintype ι]
    (G : List (Fin 2) → PlaneCoord → ι → ℝ) (j : ℕ) (y : PlaneCoord) :
    0 ≤ covTensorNormSq G j y :=
  Finset.sum_nonneg fun _ _ => frameNormSq_nonneg _

private lemma bubbleNeck_dist_le_on_band {S : ℝ} {y : PlaneCoord}
    (hy : y 1 ∈ Icc (S - 1) S ∪ Icc (5 * S) (5 * S + 1)) :
    (PieceKind.bubbleNeck S).region.distance y ≤ S := by
  simp only [PieceKind.region, CylinderRegion.distance]
  rcases hy with ⟨_, hhi⟩ | ⟨hlo, _⟩
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

theorem proved : FiniteNeckIntegralBound := by
  intro ι _ k δ hδ0 _hδ1
  let N : ℝ := ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨2 * N, by linarith, ?_⟩
  intro S C _hS hC f G b _hjet hnorm hae
  set μ : Measure PlaneCoord :=
    MeasureTheory.volume.restrict (PieceKind.bubbleNeck S).region.period
  set B : Set PlaneCoord :=
    {y | y 1 ∈ Icc (S - 1) S ∪ Icc (5 * S) (5 * S + 1)}
  have hB_meas : MeasurableSet B :=
    (measurableSet_Icc.union measurableSet_Icc).preimage
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hμB_le : μ B ≤ 2 := by
    rw [Measure.restrict_apply hB_meas]
    let R₁ : Set PlaneCoord := {y | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 ∈ Icc (S - 1) S}
    let R₂ : Set PlaneCoord := {y | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 ∈ Icc (5 * S) (5 * S + 1)}
    have hsub : B ∩ (PieceKind.bubbleNeck S).region.period ⊆ R₁ ∪ R₂ := by
      intro y ⟨hyB, hyP⟩
      have hy0 : y 0 ∈ Ico (0 : ℝ) 1 := ⟨hyP.1, hyP.2.1⟩
      rcases hyB with h1 | h2
      · exact Or.inl ⟨hy0, h1⟩
      · exact Or.inr ⟨hy0, h2⟩
    calc
      volume (B ∩ (PieceKind.bubbleNeck S).region.period)
          ≤ volume (R₁ ∪ R₂) := measure_mono hsub
      _ ≤ volume R₁ + volume R₂ := measure_union_le R₁ R₂
      _ = ENNReal.ofReal (S - (S - 1)) + ENNReal.ofReal (5 * S + 1 - 5 * S) := by
            rw [volume_rect, volume_rect]
      _ = 2 := by norm_num
  have hμB_lt_top : μ B < ⊤ := lt_of_le_of_lt hμB_le (by norm_num)
  have hμB_toReal : (μ B).toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hμB_le
  let M : ℝ := N * C * Real.exp (-2 * (1 - δ) * S)
  have hM0 : 0 ≤ M := by positivity
  have hg_int : Integrable (B.indicator fun _ => M) μ :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const.mpr (Or.inr hμB_lt_top))
  have hle_ae : ∀ᵐ y ∂μ,
      (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) *
          Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y) ≤
        B.indicator (fun _ => M) y := by
    filter_upwards [hae] with y ⟨hsupp, hf_bd, hG_bd⟩
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
      have hsum_le :
          (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) ≤
            N * (C * Real.exp (-2 * S)) := by
        dsimp [N]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        cases j with
        | zero =>
          simp only [pieceJets, sub_zero, pow_zero, one_mul,
            Real.sq_sqrt (frameNormSq_nonneg _)]
          exact hf_bd
        | succ m =>
          change (Real.sqrt (covTensorNormSq G (m + 1) y)) ^ 2 ≤ _
          rw [Real.sq_sqrt (covTensorNormSq_nonneg G (m + 1) y), covTensorNormSq]
          have h1 :
              (∑ w : Fin (m + 1) → Fin 2, frameNormSq (G (List.ofFn w) y)) ≤
                ∑ _w : Fin (m + 1) → Fin 2, (C * Real.exp (-2 * S)) :=
            Finset.sum_le_sum fun w _ => hG_bd (List.ofFn w) (by simp [hjk])
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
            Finset.prod_const, nsmul_eq_mul] using h1
      have hsum_nonneg :
          0 ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp_le :
          Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y) ≤
            Real.exp (2 * δ * S) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (bubbleNeck_dist_le_on_band hyB) (by linarith))
      calc
        (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) *
            Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y)
            ≤ (N * (C * Real.exp (-2 * S))) * Real.exp (2 * δ * S) :=
              mul_le_mul hsum_le hexp_le (Real.exp_nonneg _) (by positivity)
        _ = N * C * (Real.exp (-2 * S) * Real.exp (2 * δ * S)) := by ring
        _ = M := by
              dsimp [M]
              rw [← Real.exp_add]
              congr 2
              ring
    · rw [Set.indicator_of_not_mem hyB]
      obtain ⟨hf0, hG0⟩ := hsupp hyB
      have hsum_zero :
          (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        cases j with
        | zero =>
          simp [pieceJets, hf0, frameNormSq_zero]
        | succ m =>
          have hcov : covTensorNormSq G (m + 1) y = 0 :=
            Finset.sum_eq_zero fun w _ => by
              rw [hG0 (List.ofFn w) (by simp [hjk]), frameNormSq_zero]
          simp [pieceJets, hcov]
      simp [hsum_zero]
  rcases hnorm with ⟨hfin, hb⟩
  rw [hb, frameNormSq_zero, zero_add]
  calc
    weightedIntegral μ k δ (PieceKind.bubbleNeck S).region.distance (pieceJets 0 f G)
        ≤ ∫ y, B.indicator (fun _ => M) y ∂μ := integral_mono_ae hfin hg_int hle_ae
    _ = (μ B).toReal * M := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul]
    _ ≤ 2 * M := mul_le_mul_of_nonneg_right hμB_toReal hM0
    _ = 2 * N * C * Real.exp (-2 * (1 - δ) * S) := by
          dsimp [M]
          ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Integral.Basic
