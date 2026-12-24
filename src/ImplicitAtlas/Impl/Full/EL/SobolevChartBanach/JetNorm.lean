import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import Mathlib.Analysis.MeanInequalities

/-!
Pardon, arXiv:1309.2370, B.1 (B.1.6), local model: the chart norm of a finite jet is the
`ℓᵖ` norm, over the multi-indices of order at most `k`, of the `Lᵖ` norms of its components.
We record the coordinate bounds, the Minkowski inequality and homogeneity.
-/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

open MeasureTheory
open scoped ENNReal

private theorem one_lt_toReal {p : ℝ≥0∞} (hp : IsSobolevExponent p) : 1 < p.toReal := by
  have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.2.ne).2 hp.1
  rwa [ENNReal.one_toReal] at h

/-- Each coordinate integral of the jet norm is the `p`-th power of an `eLpNorm`. -/
theorem lintegral_nnnorm_rpow_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) (f : α → ℝ) :
    ∫⁻ x, (‖f x‖₊ : ℝ≥0∞) ^ p.toReal ∂μ = eLpNorm f p μ ^ p.toReal := by
  have hq : p.toReal ≠ 0 := (zero_lt_one.trans (one_lt_toReal hp)).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hp.2.ne, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq, ENNReal.rpow_one]
  rfl

/-- The real chart norm of a jet is the finite `ℓᵖ` norm of the `Lᵖ` norms of its components. -/
theorem jetNorm_eq (U : Set PlaneCoord) (k : ℕ) {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (F : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ ab ∈ chartMultiIndices k, Memℒp (F ab) p (volume.restrict U)) :
    (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal =
      (∑ ab ∈ chartMultiIndices k,
        (eLpNorm (F ab) p (volume.restrict U)).toReal ^ p.toReal) ^ (1 / p.toReal) := by
  have hq : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_rpow]
  congr 1
  unfold chartJetNormPow
  simp only [lintegral_nnnorm_rpow_eq _ hp]
  rw [ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun ab _ => (ENNReal.toReal_rpow _ _).symm
  · exact fun ab hab => ENNReal.rpow_ne_top_of_nonneg hq (hF ab hab).eLpNorm_ne_top

/-- Coordinate lower and upper bounds for the chart norm of a jet. -/
theorem jetNormBounds (U : Set PlaneCoord) (_hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (F : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ ab ∈ chartMultiIndices k, Memℒp (F ab) p (volume.restrict U)) :
    (∀ ab ∈ chartMultiIndices k, (eLpNorm (F ab) p (volume.restrict U)).toReal ≤
      (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal) ∧
    (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal ≤
      ∑ ab ∈ chartMultiIndices k, (eLpNorm (F ab) p (volume.restrict U)).toReal := by
  have hq1 := one_lt_toReal hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans hq1
  rw [jetNorm_eq U k hp F hF]
  set q := p.toReal with hq
  set b : ℕ × ℕ → ℝ := fun ab => (eLpNorm (F ab) p (volume.restrict U)).toReal with hb
  have hb0 : ∀ ab, 0 ≤ b ab := fun _ => ENNReal.toReal_nonneg
  have hpow : ∀ x : ℝ, 0 ≤ x → (x ^ q) ^ (1 / q) = x := fun x hx => by
    rw [← Real.rpow_mul hx, mul_one_div_cancel hq0.ne', Real.rpow_one]
  have hsum0 : 0 ≤ ∑ ab ∈ chartMultiIndices k, b ab ^ q :=
    Finset.sum_nonneg fun ab _ => Real.rpow_nonneg (hb0 ab) _
  constructor
  · intro ab hab
    calc b ab = (b ab ^ q) ^ (1 / q) := (hpow _ (hb0 ab)).symm
      _ ≤ (∑ ab ∈ chartMultiIndices k, b ab ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hb0 ab) _)
            (Finset.single_le_sum (f := fun ab => b ab ^ q)
              (fun i _ => Real.rpow_nonneg (hb0 i) _) hab) (by positivity)
  · set T := ∑ ab ∈ chartMultiIndices k, b ab with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun ab _ => hb0 ab
    have hsplit : ∀ x : ℝ, 0 ≤ x → x ^ q = x * x ^ (q - 1) := fun x hx => by
      conv_rhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add' hx (by linarith), add_sub_cancel]
    have hle : ∑ ab ∈ chartMultiIndices k, b ab ^ q ≤ T ^ q := by
      rw [hsplit T hT0, hT, Finset.sum_mul]
      refine Finset.sum_le_sum fun ab hab => ?_
      rw [hsplit _ (hb0 ab)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hb0 ab) (Finset.single_le_sum (fun i _ => hb0 i) hab)
          (by linarith)) (hb0 ab)
    exact (Real.rpow_le_rpow hsum0 hle (by positivity)).trans_eq (hpow T hT0)

/-- Minkowski's inequality for the chart norm of jets. -/
theorem jetNormAdd (U : Set PlaneCoord) (_hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (F G : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ ab ∈ chartMultiIndices k, Memℒp (F ab) p (volume.restrict U))
    (hG : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) p (volume.restrict U)) :
    (chartJetNormPow U k p (fun ab x => F ab x + G ab x) ^ (1 / p.toReal)).toReal ≤
    (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal +
    (chartJetNormPow U k p G ^ (1 / p.toReal)).toReal := by
  have hq1 := one_lt_toReal hp
  have hFG : ∀ ab ∈ chartMultiIndices k,
      Memℒp (fun x => F ab x + G ab x) p (volume.restrict U) :=
    fun ab hab => (hF ab hab).add (hG ab hab)
  rw [jetNorm_eq U k hp _ hFG, jetNorm_eq U k hp F hF, jetNorm_eq U k hp G hG]
  refine le_trans (Real.rpow_le_rpow
    (Finset.sum_nonneg fun ab _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (Finset.sum_le_sum fun ab hab => Real.rpow_le_rpow ENNReal.toReal_nonneg ?_
      ENNReal.toReal_nonneg) (by positivity))
    (Real.Lp_add_le_of_nonneg _ hq1.le (fun _ _ => ENNReal.toReal_nonneg)
      (fun _ _ => ENNReal.toReal_nonneg))
  have hF' := (hF ab hab).eLpNorm_ne_top
  have hG' := (hG ab hab).eLpNorm_ne_top
  rw [← ENNReal.toReal_add hF' hG']
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hF', hG'⟩)
    (eLpNorm_add_le (hF ab hab).aestronglyMeasurable (hG ab hab).aestronglyMeasurable hp.1.le)

/-- Homogeneity of the chart norm of jets. -/
theorem jetNormSmul (U : Set PlaneCoord) (_hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (c : ℝ) (F : ℕ × ℕ → PlaneCoord → ℝ)
    (hF : ∀ ab ∈ chartMultiIndices k, Memℒp (F ab) p (volume.restrict U)) :
    (chartJetNormPow U k p (fun ab x => c * F ab x) ^ (1 / p.toReal)).toReal =
    |c| * (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal := by
  have hq0 : 0 < p.toReal := zero_lt_one.trans (one_lt_toReal hp)
  have hcF : ∀ ab ∈ chartMultiIndices k, Memℒp (fun x => c * F ab x) p (volume.restrict U) :=
    fun ab hab => (hF ab hab).const_mul c
  have hn : ∀ ab, (eLpNorm (fun x => c * F ab x) p (volume.restrict U)).toReal =
      |c| * (eLpNorm (F ab) p (volume.restrict U)).toReal := by
    intro ab
    have e : (fun x => c * F ab x) = c • F ab := rfl
    rw [e, eLpNorm_const_smul, ENNReal.toReal_mul]
    congr 1
  rw [jetNorm_eq U k hp _ hcF, jetNorm_eq U k hp F hF]
  simp only [hn]
  simp only [Real.mul_rpow (abs_nonneg c) ENNReal.toReal_nonneg]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun ab _ => Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq0.ne', Real.rpow_one]

end ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
