import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeckV2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Zero.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Smooth.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Basic

/-! Proof-carrying reduction for `LinearNeckBound` (Pardon B.6.3 on necks) using the corrected
wide transition bands `[S - 1, S + 1] ∪ [5S - 1, 5S + 1]`. -/

noncomputable section

open MeasureTheory Set Topology Filter
open scoped BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Basic

local instance linNeckModTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance linNeckZTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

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

private lemma bubbleNeck_dist_le_on_bands {S : ℝ} {y : PlaneCoord}
    (hy : y 1 ∈ transitionBands S) :
    (PieceKind.bubbleNeck S).region.distance y ≤ S + 1 := by
  simp only [PieceKind.region, CylinderRegion.distance]
  rcases hy with ⟨_, hhi⟩ | ⟨hlo, _⟩
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

private lemma finiteNeckIntegralBound_wide (ι : Type) [Fintype ι] (k : ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S C : ℝ), 0 ≤ C →
      ∀ (f : PlaneCoord → ι → ℝ) (G : List (Fin 2) → PlaneCoord → ι → ℝ) (b : ℝ),
        HasWeightedNormSq (MeasureTheory.volume.restrict (PieceKind.bubbleNeck S).region.period)
          k δ (PieceKind.bubbleNeck S).region.distance (frameNormSq (0 : ι → ℝ))
          (pieceJets 0 f G) b →
        (∀ᵐ y ∂(MeasureTheory.volume.restrict (PieceKind.bubbleNeck S).region.period),
          (y 1 ∉ transitionBands S →
            f y = 0 ∧ ∀ w : List (Fin 2), w.length ≤ k → G w y = 0) ∧
          (y 1 ∈ transitionBands S →
            frameNormSq (f y) ≤ C * Real.exp (-2 * S) ∧
            ∀ w : List (Fin 2), w.length ≤ k → frameNormSq (G w y) ≤ C * Real.exp (-2 * S))) →
        b ≤ K * C * Real.exp (-2 * (1 - δ) * S) := by
  let N : ℝ := ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ j
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨4 * Real.exp (2 * δ) * N, by positivity, ?_⟩
  intro S C hC f G b hnorm hae
  set μ : Measure PlaneCoord :=
    MeasureTheory.volume.restrict (PieceKind.bubbleNeck S).region.period
  set B : Set PlaneCoord := {y | y 1 ∈ transitionBands S}
  have hB_meas : MeasurableSet B :=
    (measurableSet_Icc.union measurableSet_Icc).preimage
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hμB_le : μ B ≤ 4 := by
    rw [Measure.restrict_apply hB_meas]
    let R₁ : Set PlaneCoord := {y | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 ∈ Icc (S - 1) (S + 1)}
    let R₂ : Set PlaneCoord := {y | y 0 ∈ Ico (0 : ℝ) 1 ∧ y 1 ∈ Icc (5 * S - 1) (5 * S + 1)}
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
      _ = ENNReal.ofReal ((S + 1) - (S - 1)) + ENNReal.ofReal ((5 * S + 1) - (5 * S - 1)) := by
            rw [volume_rect, volume_rect]
      _ = 4 := by
            have h1 : (S + 1) - (S - 1) = 2 := by ring
            have h2 : (5 * S + 1) - (5 * S - 1) = 2 := by ring
            rw [h1, h2]
            simp only [ENNReal.ofReal_ofNat]
            norm_num
  have hμB_lt_top : μ B < ⊤ := lt_of_le_of_lt hμB_le (by simp)
  have hμB_toReal : (μ B).toReal ≤ 4 := by
    simpa using ENNReal.toReal_mono (by simp : (4 : ℝ≥0∞) ≠ ⊤) hμB_le
  let M : ℝ := Real.exp (2 * δ) * N * C * Real.exp (-2 * (1 - δ) * S)
  have hM0 : 0 ≤ M := by positivity
  have hg_int : Integrable (B.indicator fun _ => M) μ :=
    (integrable_indicator_iff hB_meas).mpr (integrableOn_const.mpr (Or.inr hμB_lt_top))
  have hle_ae : ∀ᵐ y ∂μ,
      (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) *
          Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y) ≤
        B.indicator (fun _ => M) y := by
    filter_upwards [hae] with y ⟨hsupp, hdec⟩
    by_cases hyB : y ∈ B
    · rw [Set.indicator_of_mem hyB]
      obtain ⟨hf_bd, hG_bd⟩ := hdec hyB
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
      have hexp_le :
          Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y) ≤
            Real.exp (2 * δ * (S + 1)) :=
        Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (bubbleNeck_dist_le_on_bands hyB) (by linarith))
      calc
        (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) *
            Real.exp (2 * δ * (PieceKind.bubbleNeck S).region.distance y)
            ≤ (N * (C * Real.exp (-2 * S))) * Real.exp (2 * δ * (S + 1)) :=
              mul_le_mul hsum_le hexp_le (Real.exp_nonneg _) (by positivity)
        _ = N * C * (Real.exp (-2 * S) * Real.exp (2 * δ * (S + 1))) := by ring
        _ = N * C * (Real.exp (2 * δ) * Real.exp (-2 * (1 - δ) * S)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 2
              ring
        _ = M := by dsimp [M]; ring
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
    _ ≤ 4 * M := mul_le_mul_of_nonneg_right hμB_toReal hM0
    _ = 4 * Real.exp (2 * δ) * N * C * Real.exp (-2 * (1 - δ) * S) := by
          dsimp [M]
          ring

private lemma rate_ge_exp (I : Context) (g : G I) (w : W g) (σ : Sites w)
    (p : g.D.P) (j : Fin g.D.N) (ha : p.1 j ≠ 0) :
    Real.exp (-(1 - g.D.δ) * length (p.1 j)) ≤ (family I g w σ).rate p := by
  change Real.exp (-(1 - g.D.δ) * length (p.1 j)) ≤
    ‖p.2‖ + ∑ i : Fin g.D.N,
      if p.1 i = 0 then (0 : ℝ)
      else Real.exp (-(1 - g.D.δ) * (FloerMorse.glueLength ‖p.1 i‖ / 6))
  have hterm :
      Real.exp (-(1 - g.D.δ) * length (p.1 j)) ≤
        ∑ i : Fin g.D.N,
          if p.1 i = 0 then (0 : ℝ)
          else Real.exp (-(1 - g.D.δ) * (FloerMorse.glueLength ‖p.1 i‖ / 6)) := by
    have hle := Finset.single_le_sum
      (f := fun i : Fin g.D.N =>
        if p.1 i = 0 then (0 : ℝ)
        else Real.exp (-(1 - g.D.δ) * (FloerMorse.glueLength ‖p.1 i‖ / 6)))
      (fun i _ => by
        dsimp only
        split_ifs
        · exact le_rfl
        · exact le_of_lt (Real.exp_pos _))
      (Finset.mem_univ j)
    dsimp only at hle
    rw [if_neg ha] at hle
    simpa [length, FloerMorse.glueLength, ha, norm_ne_zero_iff.mpr ha] using hle
  linarith [norm_nonneg p.2]

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyResidual.LinearNeckBound := by
  intro I g w σ hg hw hi x j
  obtain ⟨_, _, _, _, _, _, _, _, _, hδpos, _, _, hΩopen, hΩ0, _⟩ := hg.1
  have hZero := Zero.Basic.proved I g w σ hg hw hi x j
  have hSmooth := Smooth.Basic.proved I g w σ hg hw hi x j
  have hSupp := BandSupp.Basic.proved I g w σ hg hw hi x j
  obtain ⟨C, hC0, hDecay⟩ := BandDecay.Basic.proved I g w σ hg hw hi x j hSmooth
  obtain ⟨K, hK0, hInt⟩ :=
    finiteNeckIntegralBound_wide (Fin 2 × G.UnitFrame (I := I)) (g.D.k - 1) g.D.δ hδpos
  refine ⟨K * C, mul_nonneg hK0 hC0, ?_⟩
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω := hΩopen.mem_nhds hΩ0
  filter_upwards [hZero, hSupp, hDecay, hΩ] with p hpZero hpSupp hpDecay _hpΩ b hb
  by_cases ha : p.1 j = 0
  · have hb0 : b = 0 := hpZero ha b hb
    rw [hb0]
    exact mul_nonneg (mul_nonneg hK0 hC0) (sq_nonneg _)
  · have hb' :
        ∃ c : Fin 2 × G.UnitFrame (I := I) → ℝ,
          ContinuousOn (g.neckForm p (kernelDefect w p x) j true) {y | valid (p.1 j) (y 1)} ∧
          IsPeriodicIn (PieceKind.bubbleNeck (length (p.1 j))).region
            (g.neckForm p (kernelDefect w p x) j true) ∧
          c = 0 ∧
          HasPieceNormSq (PieceKind.bubbleNeck (length (p.1 j))).region 0 (g.D.k - 1) g.D.δ c
            (g.neckForm p (kernelDefect w p x) j true) b := by
      simpa [CylSq, ha] using hb
    obtain ⟨c, _, _, hc0, hPiece⟩ := hb'
    subst hc0
    obtain ⟨Gjet, hCov, hNorm⟩ := hPiece
    have hae := (hpSupp ha Gjet hCov).and (hpDecay ha Gjet hCov)
    have hb_le : b ≤ K * C * Real.exp (-2 * (1 - g.D.δ) * length (p.1 j)) :=
      hInt (length (p.1 j)) C hC0 (g.neckForm p (kernelDefect w p x) j true) Gjet b hNorm hae
    have hrate := rate_ge_exp I g w σ p j ha
    have hexp_sq :
        Real.exp (-2 * (1 - g.D.δ) * length (p.1 j)) ≤ ((family I g w σ).rate p) ^ 2 := by
      have hsq :
          (Real.exp (-(1 - g.D.δ) * length (p.1 j))) ^ 2 ≤ ((family I g w σ).rate p) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hrate 2
      have hmul :
          (Real.exp (-(1 - g.D.δ) * length (p.1 j))) ^ 2 =
            Real.exp (-2 * (1 - g.D.δ) * length (p.1 j)) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rwa [hmul] at hsq
    calc
      b ≤ K * C * Real.exp (-2 * (1 - g.D.δ) * length (p.1 j)) := hb_le
      _ ≤ K * C * ((family I g w σ).rate p) ^ 2 :=
        mul_le_mul_of_nonneg_left hexp_sq (mul_nonneg hK0 hC0)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Basic
end
