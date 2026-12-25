import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Core
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Jets
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm

/-!
# The operator on a cylindrical end

Coefficient bounds on the end strip, the weak equation of the end operator applied to
`c + e^{-δ d} ρ` and the weighted estimate of the image over one period.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op

open MeasureTheory Set Filter Matrix
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (weakMultiplier)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (jetNorm_eq lintegral_nnnorm_rpow_eq)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_congr extMem_idx)
open scoped ENNReal Topology ContDiff

/-! ## Geometry of an end -/

theorem region_affine (dir : EndDirection) (N : ℝ) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
    (∀ y : PlaneCoord, (dir.region N).distance y = σ * (y 1 - N)) ∧
    (dir.region N).strip = {y : PlaneCoord | 0 < σ * (y 1 - N)} ∧
    (dir.region (dir.extend N)).strip = {y : PlaneCoord | -1 < σ * (y 1 - N)} ∧
    (∀ y ∈ (dir.region N).period, 0 ≤ y 0 ∧ y 0 < 1 ∧ 0 ≤ σ * (y 1 - N)) := by
  cases dir
  · refine ⟨1, Or.inl rfl, fun y => ?_, ?_, ?_, fun y hy => ?_⟩
    · simp [EndDirection.region, CylinderRegion.distance]
    · ext y
      show N < y 1 ↔ 0 < 1 * (y 1 - N)
      rw [one_mul, sub_pos]
    · ext y
      show N - 1 < y 1 ↔ -1 < 1 * (y 1 - N)
      constructor <;> intro h <;> linarith
    · have h : N ≤ y 1 := hy.2.2
      exact ⟨hy.1, hy.2.1, by linarith⟩
  · refine ⟨-1, Or.inr rfl, fun y => ?_, ?_, ?_, fun y hy => ?_⟩
    · simp [EndDirection.region, CylinderRegion.distance]
    · ext y
      show y 1 < N ↔ 0 < -1 * (y 1 - N)
      constructor <;> intro h <;> linarith
    · ext y
      show y 1 < N + 1 ↔ -1 < -1 * (y 1 - N)
      constructor <;> intro h <;> linarith
    · have h : y 1 ≤ N := hy.2.2
      exact ⟨hy.1, hy.2.1, by linarith⟩

theorem null_line (N : ℝ) : volume {y : PlaneCoord | y 1 = N} = 0 := by
  set L : PlaneCoord →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap with hL
  have hLa : ∀ y, L y = y 1 := fun y => rfl
  have hV : LinearMap.ker L ≠ ⊤ := by
    intro h
    have : planeDir 1 ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hLa] at this
    simp [planeDir] at this
  have h0 := Measure.addHaar_submodule (volume : Measure PlaneCoord) (LinearMap.ker L) hV
  have e : {y : PlaneCoord | y 1 = N} =
      (fun y => y + (-N) • planeDir 1) ⁻¹' (LinearMap.ker L : Set PlaneCoord) := by
    ext y
    have h1 : (y + (-N) • planeDir 1) 1 = y 1 - N := by
      simp [planeDir, sub_eq_add_neg]
    simp only [mem_setOf_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hLa, h1,
      sub_eq_zero]
  rw [e, measure_preimage_add_right]
  exact h0

theorem period_le_strip (dir : EndDirection) (N : ℝ) :
    volume.restrict (dir.region N).period ≤ volume.restrict (dir.region N).strip := by
  refine Measure.restrict_mono_ae ?_
  have h : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 1 ≠ N := by
    rw [ae_iff]
    simpa using null_line N
  filter_upwards [h] with y hy
  intro hp
  cases dir
  · exact lt_of_le_of_ne hp.2.2 (Ne.symm hy)
  · exact lt_of_le_of_ne hp.2.2 hy

theorem endNorm_eq {dir : EndDirection} {N : ℝ} {k : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasEndWeakJet (dir.region N) k f G) :
    endSobolevNorm (dir.region N) k f =
      (endJetNormPow (dir.region N) k G ^ (1 / 2 : ℝ)).toReal := by
  unfold endSobolevNorm
  have h : (⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet (dir.region N) k f G'),
      endJetNormPow (dir.region N) k G') = endJetNormPow (dir.region N) k G := by
    refine le_antisymm (iInf₂_le G hG) (le_iInf₂ fun G' hG' => le_of_eq ?_)
    refine Finset.sum_congr rfl fun ab hab => lintegral_congr_ae ?_
    have e : G ab =ᵐ[volume.restrict (dir.region N).strip] G' ab :=
      weakWordUnique_ae _ (CylinderRegion.isOpen_strip _) _ _ _ _ _ EventuallyEq.rfl
        (hG ab hab).1 (hG' ab hab).1
    filter_upwards [e.filter_mono (ae_mono (period_le_strip dir N))] with x hx
    rw [hx]
  rw [h]

/-- The end norm is computed by any jet. -/
theorem endNorm_jet {dir : EndDirection} {N : ℝ} {k : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasEndWeakJet (dir.region N) k f G)
    (hm : ∀ ab ∈ chartMultiIndices k,
      AEStronglyMeasurable (G ab) (volume.restrict (dir.region N).period)) :
    (∀ ab ∈ chartMultiIndices k,
      (eLpNorm (G ab) 2 (volume.restrict (dir.region N).period)).toReal ≤
        endSobolevNorm (dir.region N) k f) ∧
    endSobolevNorm (dir.region N) k f ≤
      ∑ ab ∈ chartMultiIndices k,
        (eLpNorm (G ab) 2 (volume.restrict (dir.region N).period)).toReal := by
  set μ := volume.restrict (dir.region N).period with hμ
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hLp : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) 2 μ := by
    intro ab hab
    refine ⟨hm ab hab, ?_⟩
    have h := (hG ab hab).2
    rw [← h2, lintegral_nnnorm_rpow_eq _ exponent_two, h2] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h
  have e : endSobolevNorm (dir.region N) k f = Real.sqrt (∑ ab ∈ chartMultiIndices k,
      (eLpNorm (G ab) 2 μ).toReal ^ 2) := by
    rw [endNorm_eq hG]
    have h := jetNorm_eq (dir.region N).period k exponent_two G hLp
    rw [h2] at h
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [endJetNormPow, chartJetNormPow, h2]
    · rw [Real.sqrt_eq_rpow]
      simp only [Real.rpow_two]
      rfl
  rw [e]
  refine ⟨fun ab hab => ?_, ?_⟩
  · rw [Real.le_sqrt ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.single_le_sum (f := fun ab => (eLpNorm (G ab) 2 μ).toReal ^ 2)
      (fun _ _ => sq_nonneg _) hab
  · exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg⟩

/-! ## Coefficient bounds -/

theorem exists_bound_of_periodic {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hp : Function.Periodic g 1) (hc : Continuous g) : ∃ C : ℝ, ∀ t, ‖g t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous one_ne_zero hc).exists_norm_le
  exact ⟨C, fun t => hC _ (mem_range_self t)⟩

/-- A smooth periodic coefficient converging to a periodic limit has bounded derivatives. -/
theorem derBdd_of_converges {σ N : ℝ} (hσ : σ = 1 ∨ σ = -1) {k : ℕ} {a : PlaneCoord → ℝ}
    {ℓ : ℝ → ℝ} (hℓs : ContDiff ℝ ∞ ℓ) (hℓp : Function.Periodic ℓ 1)
    (ha : SmoothOnAll {y : PlaneCoord | -1 < σ * (y 1 - N)} a)
    (hper : ∀ y : PlaneCoord, 0 < σ * (y 1 - N) → a (y + planeDir 0) = a y)
    (hconv : ∀ n ≤ k, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : PlaneCoord, 0 < σ * (y 1 - N) →
      R ≤ σ * (y 1 - N) →
      ‖iteratedFDeriv ℝ n (fun z : PlaneCoord => a z - ℓ (z 0)) y‖ ≤ ε) :
    DerBdd {y : PlaneCoord | 0 < σ * (y 1 - N)} (fun _ => 1) k a := by
  intro m hm
  set S : Set PlaneCoord := {y | 0 < σ * (y 1 - N)} with hS
  set E : Set PlaneCoord := {y | -1 < σ * (y 1 - N)} with hE
  have h1c : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have h0c : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hd : Continuous fun y : PlaneCoord => σ * (y 1 - N) :=
    continuous_const.mul (h1c.sub continuous_const)
  have hSo : IsOpen S := isOpen_lt continuous_const hd
  have hEo : IsOpen E := isOpen_lt continuous_const hd
  have hSE : S ⊆ E := fun y hy => by
    have : 0 < σ * (y 1 - N) := hy
    show -1 < σ * (y 1 - N)
    linarith
  set P : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2) with hP
  have hℓ'c : ContDiff ℝ ∞ fun z : PlaneCoord => ℓ (z 0) := hℓs.comp P.contDiff
  have hGp : Function.Periodic (fun t => iteratedFDeriv ℝ m ℓ t) 1 := by
    intro t
    have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := ℓ) m (1 : ℝ) t
    have h2 : (fun z => ℓ (z + 1)) = ℓ := funext hℓp
    rw [h2] at h1
    exact h1.symm
  obtain ⟨Cℓ, hCℓ⟩ := exists_bound_of_periodic hGp
    (hℓs.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top))
  have hℓb : ∀ y : PlaneCoord, ‖iteratedFDeriv ℝ m (fun z : PlaneCoord => ℓ (z 0)) y‖ ≤
      max Cℓ 0 * ‖P‖ ^ m := by
    intro y
    have e : (fun z : PlaneCoord => ℓ (z 0)) = ℓ ∘ P := rfl
    have hs : ContDiff ℝ (m : WithTop ℕ∞) ℓ := hℓs.of_le (by exact_mod_cast le_top)
    rw [e, P.iteratedFDeriv_comp_right hs y le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right ((hCℓ _).trans (le_max_left _ _))
      (pow_nonneg (norm_nonneg _) _)
  obtain ⟨R, hR⟩ := hconv m hm 1 one_pos
  set Q : Set PlaneCoord := {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ σ * (z 1 - N) ∧
    σ * (z 1 - N) ≤ max R 0} with hQ
  have hQc : IsCompact Q := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const h0c).inter ((isClosed_le h0c continuous_const).inter
        ((isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)))
    · refine (Metric.isBounded_closedBall (x := (0 : PlaneCoord))
        (r := 1 + (|N| + max R 0))).subset fun z hz => ?_
      obtain ⟨h00, h01, h10, h11⟩ := hz
      have hM : 0 ≤ max R 0 := le_max_right _ _
      have hz1 : |z 1 - N| ≤ max R 0 := by
        have e : |z 1 - N| = σ * (z 1 - N) := by
          rw [← abs_of_nonneg h10, abs_mul]
          rcases hσ with h | h <;> simp [h]
        rw [e]
        exact h11
      have hz1' : |z 1| ≤ |N| + max R 0 := by
        have := abs_sub_abs_le_abs_sub (z 1) N
        linarith
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
      have h2 : z 0 ^ 2 ≤ 1 := by nlinarith
      have h3 : |z 1| ^ 2 ≤ (|N| + max R 0) ^ 2 := pow_le_pow_left (abs_nonneg _) hz1' 2
      have h4 : 0 ≤ |N| + max R 0 := by positivity
      nlinarith
  have hQE : Q ⊆ E := fun z hz => by
    show -1 < σ * (z 1 - N)
    have := hz.2.2.1
    linarith
  have hc : ContinuousOn (fun x => iteratedFDeriv ℝ m a x) E :=
    ((ha m).continuousOn_iteratedFDerivWithin le_rfl hEo.uniqueDiffOn).congr
      fun x hx => (iteratedFDerivWithin_of_isOpen m hEo hx).symm
  obtain ⟨Cq, hCq⟩ := hQc.exists_bound_of_continuousOn (hc.mono hQE)
  refine ⟨max (max Cq (1 + max Cℓ 0 * ‖P‖ ^ m)) 0, le_max_right _ _, fun y hy => ?_⟩
  rw [mul_one]
  refine le_trans ?_ (le_max_left _ _)
  have hy0 : 0 < σ * (y 1 - N) := hy
  by_cases h : R ≤ σ * (y 1 - N)
  · have hyE : y ∈ E := hSE hy
    have hsub := hR y hy0 h
    have e : iteratedFDeriv ℝ m a y =
        iteratedFDeriv ℝ m (fun z : PlaneCoord => a z - ℓ (z 0)) y +
          iteratedFDeriv ℝ m (fun z : PlaneCoord => ℓ (z 0)) y := by
      have h2 : ContDiffOn ℝ m (fun z : PlaneCoord => ℓ (z 0)) E :=
        (hℓ'c.of_le (by exact_mod_cast le_top)).contDiffOn
      have h1 : ContDiffOn ℝ m (fun z : PlaneCoord => a z - ℓ (z 0)) E := (ha m).sub h2
      have h3 := iteratedFDerivWithin_add_apply h1 h2 hEo.uniqueDiffOn hyE
      have h4 : (fun z : PlaneCoord => a z - ℓ (z 0)) + (fun z : PlaneCoord => ℓ (z 0)) = a := by
        funext z
        simp
      rw [h4] at h3
      rwa [iteratedFDerivWithin_of_isOpen m hEo hyE, iteratedFDerivWithin_of_isOpen m hEo hyE,
        iteratedFDerivWithin_of_isOpen m hEo hyE] at h3
    rw [e]
    exact (norm_add_le _ _).trans ((add_le_add hsub (hℓb y)).trans (le_max_right _ _))
  · push_neg at h
    have hG : Function.Periodic
        (fun t : ℝ => iteratedFDeriv ℝ m a (y + t • planeDir 0)) 1 := by
      intro t
      set z := y + t • planeDir 0 with hz
      have hzS : z ∈ S := by
        have : z 1 = y 1 := by simp [hz, planeDir]
        show 0 < σ * (z 1 - N)
        rw [this]
        exact hy0
      have hz' : y + (t + 1) • planeDir 0 = z + planeDir 0 := by
        rw [hz, add_smul, one_smul, add_assoc]
      show iteratedFDeriv ℝ m a (y + (t + 1) • planeDir 0) = iteratedFDeriv ℝ m a z
      rw [hz', ← iteratedFDeriv_comp_add_right]
      have heq : EqOn (fun w => a (w + planeDir 0)) a S := fun w hw => hper w hw
      rw [← iteratedFDerivWithin_of_isOpen m hSo hzS, ← iteratedFDerivWithin_of_isOpen m hSo hzS]
      exact iteratedFDerivWithin_congr heq hzS m
    have h0 := hG.int_mul (-⌊y 0⌋) 0
    simp only [zero_add, mul_one, zero_smul, add_zero, Int.cast_neg] at h0
    set y' := y + (-(⌊y 0⌋ : ℝ)) • planeDir 0 with hy'
    have hy'0 : y' 0 = Int.fract (y 0) := by
      simp [hy', planeDir, Int.fract, sub_eq_add_neg]
    have hy'1 : y' 1 = y 1 := by simp [hy', planeDir]
    have hy'Q : y' ∈ Q := by
      refine ⟨by rw [hy'0]; exact Int.fract_nonneg _, by
        rw [hy'0]; exact (Int.fract_lt_one _).le, by rw [hy'1]; exact hy0.le, ?_⟩
      rw [hy'1]
      exact h.le.trans (le_max_left _ _)
    rw [← h0]
    exact (hCq y' hy'Q).trans (le_max_left _ _)

/-- The exponential weight is square integrable over a period. -/
theorem lintegral_exp_period {σ N ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε)
    (P : Set PlaneCoord) (hP : ∀ y ∈ P, 0 ≤ y 0 ∧ y 0 < 1 ∧ 0 ≤ σ * (y 1 - N)) :
    ∫⁻ y in P, ENNReal.ofReal (Real.exp (-(2 * ε) * (σ * (y 1 - N)))) < ⊤ := by
  set Q : ℕ → Set PlaneCoord := fun n => {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ (n : ℝ) ≤ σ * (y 1 - N) ∧
    σ * (y 1 - N) < n + 1} with hQ
  set V := volume (Metric.closedBall (0 : PlaneCoord) 2) with hV
  have hVt : V < ⊤ := measure_closedBall_lt_top
  have hQV : ∀ n, volume (Q n) ≤ V := by
    intro n
    set c : PlaneCoord := (N + σ * n) • planeDir 1 with hc
    have hsub : Q n ⊆ Metric.closedBall c 2 := by
      intro y hy
      obtain ⟨h00, h01, h10, h11⟩ := hy
      have c0 : (y - c) 0 = y 0 := by simp [hc, planeDir]
      have c1 : (y - c) 1 = y 1 - (N + σ * n) := by simp [hc, planeDir]
      have h1 : |y 1 - (N + σ * n)| ≤ 1 := by
        rw [abs_le]
        rcases hσ with h | h <;> subst h <;> constructor <;> linarith
      rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      rw [Fin.sum_univ_two, c0, c1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have h2 : y 0 ^ 2 ≤ 1 := by nlinarith
      have h3 := abs_le.1 h1
      nlinarith
    exact (measure_mono hsub).trans (Measure.addHaar_closedBall_center volume c 2).le
  have hsub : P ⊆ ⋃ n, Q n := by
    intro y hy
    obtain ⟨h0, h1, h2⟩ := hP y hy
    exact mem_iUnion.2 ⟨⌊σ * (y 1 - N)⌋₊, h0, h1, Nat.floor_le h2, Nat.lt_floor_add_one _⟩
  set q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * ε))) with hq
  have hq1 : q < 1 := by
    rw [hq, ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.2 (by linarith)
  have hQi : ∀ n, ∫⁻ y in Q n, ENNReal.ofReal (Real.exp (-(2 * ε) * (σ * (y 1 - N)))) ≤
      q ^ n * V := by
    intro n
    have hpow : ENNReal.ofReal (Real.exp (-(2 * ε) * n)) = q ^ n := by
      rw [hq, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_comm]
    refine (setLIntegral_mono (g := fun _ => q ^ n) measurable_const fun y hy => ?_).trans ?_
    · rw [← hpow]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      exact mul_le_mul_of_nonpos_left hy.2.2.1 (by linarith)
    · rw [setLIntegral_const]
      exact mul_le_mul_left' (hQV n) _
  calc ∫⁻ y in P, ENNReal.ofReal (Real.exp (-(2 * ε) * (σ * (y 1 - N))))
      ≤ ∫⁻ y in ⋃ n, Q n, ENNReal.ofReal (Real.exp (-(2 * ε) * (σ * (y 1 - N)))) :=
        lintegral_mono_set hsub
    _ ≤ ∑' n, ∫⁻ y in Q n, ENNReal.ofReal (Real.exp (-(2 * ε) * (σ * (y 1 - N)))) :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n, q ^ n * V := ENNReal.tsum_le_tsum hQi
    _ = (1 - q)⁻¹ * V := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hq1)) hVt

/-- The entries of a jet of positive order are measurable. -/
theorem jet_aesm {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ} {f : PlaneCoord → ℝ}
    {F : ℕ × ℕ → PlaneCoord → ℝ} (h : IsWordJet U n f F) (hn : 1 ≤ n) {ab : ℕ × ℕ}
    (hab : ab ∈ chartMultiIndices n) : AEStronglyMeasurable (F ab) (volume.restrict U) := by
  have hw := h ab hab
  cases hd : chartDirectionWord ab with
  | nil =>
    have h0 : ab = (0, 0) := by
      simp only [chartDirectionWord, List.append_eq_nil, List.replicate_eq_nil] at hd
      exact Prod.ext hd.1 hd.2
    subst h0
    have hs := h.step hU (v := planeDir 0) (m := (0, 0)) (m' := (1, 0)) hab
      (extMem_idx.mpr (by simpa using hn)) rfl
    exact hs.1.aestronglyMeasurable
  | cons v w =>
    rw [hd] at hw
    obtain ⟨c, _, hc⟩ := hw
    exact hc.2.1.aestronglyMeasurable

/-! ## The end estimate -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_shift_le (u : ℕ × ℕ) (hu : u.1 + u.2 = 1) {k : ℕ} (hk : 0 < k)
    (g : ℕ × ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ cd ∈ chartMultiIndices (k - 1), g (cd + u) ≤ ∑ cd ∈ chartMultiIndices k, g cd := by
  rw [← Finset.sum_image (f := g) (g := fun cd => cd + u)
    (fun a _ b _ h => add_right_cancel h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => hg x
  intro x hx
  obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.1 hx
  refine extMem_idx.mpr ?_
  have := extMem_idx.mp hcd
  simp only [Prod.fst_add, Prod.snd_add]
  omega

theorem sum_constJet (n : ℕ) (c : ℝ) (x : PlaneCoord) :
    ∑ cd ∈ chartMultiIndices n, |constJet c cd x| = |c| := by
  rw [Finset.sum_eq_single (0, 0)]
  · simp [constJet]
  · intro b _ hb
    simp only [constJet, if_neg hb, abs_zero]
  · exact fun h => absurd (extMem_idx.mpr (Nat.zero_le n)) h

set_option maxHeartbeats 1600000 in
theorem end_bound {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}
    (hD : D.Admissible k δb δm) (e : D.E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ι → ℝ, ((D.endData e).spectral.isMain → c = 0) →
      ∀ ρ : PlaneCoord → ι → ℝ, IsEndSobolevVec (D.endData e).region k ρ →
      ∃ η : PlaneCoord → ι → ℝ,
        (∃ du : Fin 2 → PlaneCoord → ι → ℝ,
          (∀ d i, chartWeakDeriv (D.endData e).region.strip (planeDir d)
            (fun y => (c + Real.exp (-(D.endWeight δb δm e) *
              (D.endData e).region.distance y) • ρ y) i) (fun y => du d y i)) ∧
          ∀ y, η y = (D.endData e).op.onJet y (c + Real.exp (-(D.endWeight δb δm e) *
              (D.endData e).region.distance y) • ρ y) (fun d => du d y)) ∧
        (D.endData e).op.WeakEquation (D.endData e).region.strip
          (fun y => c + Real.exp (-(D.endWeight δb δm e) * (D.endData e).region.distance y) • ρ y)
          η ∧
        IsEndSobolevVec (D.endData e).region (k - 1)
          (fun y => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • η y) ∧
        endSobolevNormVec (D.endData e).region (k - 1)
            (fun y => Real.exp (D.endWeight δb δm e * (D.endData e).region.distance y) • η y) ≤
          C * ((∑ i, |c i|) + endSobolevNormVec (D.endData e).region k ρ) := by
  set en := D.endData e with hen_def
  set δ := D.endWeight δb δm e with hδ_def
  have hen := hD.ends e
  rw [← hen_def] at hen
  obtain ⟨σ, hσ, hdist, hstrip, hext, hperiod⟩ := region_affine en.direction en.start
  set N := en.start with hN
  have hregion : en.region = en.direction.region N := rfl
  have hUo : IsOpen en.region.strip := en.region.isOpen_strip
  have hk : 0 < k := order_pos hD
  have hk1 : k - 1 + 1 = k := by omega
  have hsub : en.region.strip ⊆ en.extStrip := by
    intro y hy
    have h1 : y ∈ {y : PlaneCoord | 0 < σ * (y 1 - N)} := hstrip ▸ hy
    have h2 : y ∈ {y : PlaneCoord | -1 < σ * (y 1 - N)} := by
      have : 0 < σ * (y 1 - N) := h1
      show -1 < σ * (y 1 - N)
      linarith
    show y ∈ (en.direction.region (en.direction.extend N)).strip
    rw [hext]
    exact h2
  have hmemS : ∀ y : PlaneCoord, y ∈ en.region.strip ↔ 0 < σ * (y 1 - N) := fun y => by
    rw [hregion, hstrip]
    rfl
  have hinv : ∀ y : PlaneCoord, y + planeDir 0 ∈ en.region.strip ↔ y ∈ en.region.strip := by
    intro y
    have : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [hmemS, hmemS, this]
  have hell : en.op.SmoothEllipticOn en.region.strip :=
    ⟨fun d i j m => (hen.elliptic.1 d i j m).mono hsub,
      fun i j m => (hen.elliptic.2.1 i j m).mono hsub,
      fun x hx => hen.elliptic.2.2 x (hsub hx)⟩
  -- coefficient bounds
  have hAs : ∀ d i j, SmoothOnAll en.region.strip (fun y => en.op.A y d i j) :=
    fun d i j => hell.1 d i j
  have hBs : ∀ i j, SmoothOnAll en.region.strip (fun y => en.op.B y i j) := fun i j => hell.2.1 i j
  have hbdd : ∀ (a : PlaneCoord → ℝ) (ℓ : ℝ → ℝ), ContDiff ℝ ∞ ℓ → Function.Periodic ℓ 1 →
      SmoothOnAll en.extStrip a → (∀ y ∈ en.region.strip, a (y + planeDir 0) = a y) →
      (∀ n ≤ k, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y ∈ en.region.strip, R ≤ en.region.distance y →
        ‖iteratedFDeriv ℝ n (fun z : PlaneCoord => a z - ℓ (z 0)) y‖ ≤ ε) →
      DerBdd en.region.strip (fun _ => 1) k a := by
    intro a ℓ hℓs hℓp ha hper hconv
    have h := derBdd_of_converges (σ := σ) (N := N) hσ (k := k) (a := a) hℓs hℓp
      (by
        have e : en.extStrip = {y : PlaneCoord | -1 < σ * (y 1 - N)} := hext
        rw [e] at ha
        exact ha)
      (fun y hy => hper y ((hmemS y).2 hy))
      (fun n hn ε hε => by
        obtain ⟨R, hR⟩ := hconv n hn ε hε
        exact ⟨R, fun y hy hRy => hR y ((hmemS y).2 hy) (by rw [hregion, hdist]; exact hRy)⟩)
    rw [← hstrip] at h
    exact h
  have hA0b : ∀ i j, DerBdd en.region.strip (fun _ => 1) k (fun y => en.op.A y 0 i j) := fun i j =>
    hbdd _ (fun t => en.limit.a₀ t i j) (en.limit.smooth_a₀.2 i j)
      (fun t => congrFun (congrFun (en.limit.smooth_a₀.1 t) i) j) (hen.elliptic.1 0 i j)
      (fun y hy => congrFun (congrFun (hen.periodic_A y hy 0) i) j) (hen.converges_a₀ i j)
  have hA1b : ∀ i j, DerBdd en.region.strip (fun _ => 1) k (fun y => en.op.A y 1 i j) := fun i j =>
    hbdd _ (fun t => en.limit.a₁ t i j) (en.limit.smooth_a₁.2 i j)
      (fun t => congrFun (congrFun (en.limit.smooth_a₁.1 t) i) j) (hen.elliptic.1 1 i j)
      (fun y hy => congrFun (congrFun (hen.periodic_A y hy 1) i) j) (hen.converges_a₁ i j)
  have hBb : ∀ i j, DerBdd en.region.strip (fun _ => 1) k (fun y => en.op.B y i j) := fun i j =>
    hbdd _ (fun t => en.limit.b t i j) (en.limit.smooth_b.2 i j)
      (fun t => congrFun (congrFun (en.limit.smooth_b.1 t) i) j) (hen.elliptic.2.1 i j)
      (fun y hy => congrFun (congrFun (hen.periodic_B y hy) i) j) (hen.converges_b i j)
  have hEx : ∃ ε : ℝ, 0 < ε ∧ ∃ E : ι → ι → PlaneCoord → ℝ,
      (∀ i j, SmoothOnAll en.region.strip (E i j)) ∧
      (∀ i j, DerBdd en.region.strip (fun y => Real.exp (-ε * (σ * (y 1 - N)))) k (E i j)) ∧
      (∀ i j, ∀ y ∈ en.region.strip, E i j (y + planeDir 0) = E i j y) ∧
      ∀ c : ι → ℝ, (en.spectral.isMain → c = 0) → ∀ y i j,
        Real.exp (δ * (σ * (y 1 - N))) * en.op.B y i j * c j = E i j y * c j := by
    have hcons := hen.spectral
    cases hsp : en.spectral with
    | bubble J A =>
      rw [hsp] at hcons
      obtain ⟨_, _, _, _, μ, hμ, hdec⟩ := hcons
      have hδ : δ = δb := by
        rw [hδ_def]
        show (D.endData e).spectral.weight δb δm = δb
        rw [← hen_def, hsp]
        rfl
      set L : PlaneCoord →L[ℝ] ℝ := (δ * σ) • EuclideanSpace.proj (1 : Fin 2) with hL
      have hexp : (fun y : PlaneCoord => Real.exp (δ * (σ * (y 1 - N)))) =
          fun y => Real.exp (L y + -(δ * σ * N)) := by
        funext y
        have : L y = δ * σ * y 1 := by simp [hL]
        rw [this]
        congr 1
        ring
      have hexps : SmoothOnAll en.region.strip
          (fun y : PlaneCoord => Real.exp (δ * (σ * (y 1 - N)))) := by
        intro m
        rw [hexp]
        exact (Real.contDiff_exp.comp (L.contDiff.add contDiff_const)).contDiffOn
      have hexpb : DerBdd en.region.strip
          (fun y => Real.exp (δ * (σ * (y 1 - N)))) k
          (fun y : PlaneCoord => Real.exp (δ * (σ * (y 1 - N)))) := by
        rw [hexp]
        exact derBdd_exp _ L _ k
      have hBd : ∀ i j, DerBdd en.region.strip (fun y => Real.exp (-μ * (σ * (y 1 - N)))) k
          (fun y => en.op.B y i j) := by
        intro i j m hm
        obtain ⟨C, hC⟩ := hdec i j m hm
        refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
        have h := hC y hy
        have e0 : (fun z : PlaneCoord => en.op.B z i j - (0 : Matrix ι ι ℝ) i j) =
            fun z => en.op.B z i j := by
          funext z
          simp
        rw [e0] at h
        rw [hregion, hdist] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      refine ⟨μ - δ, by rw [hδ]; linarith,
        fun i j y => Real.exp (δ * (σ * (y 1 - N))) * en.op.B y i j,
        fun i j m => (hexps m).mul (hBs i j m), fun i j => ?_, fun i j y hy => ?_,
        fun c _ y i j => rfl⟩
      · have h := DerBdd.mul hUo hexps (hBs i j) (fun _ => (Real.exp_pos _).le)
          (fun _ => (Real.exp_pos _).le) hexpb (hBd i j)
        have e : (fun y : PlaneCoord => Real.exp (δ * (σ * (y 1 - N))) *
            Real.exp (-μ * (σ * (y 1 - N)))) =
            fun y => Real.exp (-(μ - δ) * (σ * (y 1 - N))) := by
          funext y
          rw [← Real.exp_add]
          congr 1
          ring
        rw [e] at h
        exact h
      · have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        show Real.exp (δ * (σ * ((y + planeDir 0) 1 - N))) * en.op.B (y + planeDir 0) i j =
          Real.exp (δ * (σ * (y 1 - N))) * en.op.B y i j
        rw [h1, hen.periodic_B y hy]
    | main m =>
      refine ⟨1, one_pos, fun _ _ _ => 0, fun _ _ _ => contDiffOn_const, fun i j n _ => ?_,
        fun _ _ _ _ => rfl, fun c hc y i j => ?_⟩
      · refine ⟨0, le_rfl, fun x _ => ?_⟩
        rw [iteratedFDeriv_zero_fun]
        simp
      · have h0 : c = 0 := hc (by
          show True
          trivial)
        simp [h0]
  obtain ⟨ε, hε, E, hEs, hEb, hEp, hEc⟩ := hEx
  -- constants
  set μP := volume.restrict en.region.period with hμP
  have hμle : μP ≤ volume.restrict en.region.strip := period_le_strip en.direction N
  set wE : PlaneCoord → ℝ := fun y => Real.exp (-ε * (σ * (y 1 - N))) with hwE
  have hwEc : Continuous wE := by
    have h1c : Continuous fun y : PlaneCoord => y 1 :=
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    exact Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.mul (h1c.sub continuous_const)))
  have hwELp : Memℒp wE 2 μP := by
    refine ⟨hwEc.aestronglyMeasurable, ?_⟩
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h := lintegral_exp_period (N := N) hσ hε en.region.period hperiod
    have e : (fun y : PlaneCoord => ENNReal.ofReal (Real.exp (-(2 * ε) * (σ * (y 1 - N))))) =
        fun y => (‖wE y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
      funext y
      have h3 : (‖wE y‖₊ : ℝ≥0∞) = ENNReal.ofReal (wE y) :=
        Real.enorm_of_nonneg (Real.exp_pos _).le
      rw [h3, h2, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.rpow_two,
        ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [e, lintegral_nnnorm_rpow_eq _ exponent_two, h2] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h
  set V : ℝ := (eLpNorm wE 2 μP).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  choose K0 hK00 hK0 using fun (i j : ι) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices (k - 1)) =>
    productJet_bound hUo (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (hAs 0 i j) (k - 1)
      ((hA0b i j).mono (Nat.sub_le k 1)) hab
  choose K1 hK10 hK1 using fun (i j : ι) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices (k - 1)) =>
    productJet_bound hUo (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (hAs 1 i j) (k - 1)
      ((hA1b i j).mono (Nat.sub_le k 1)) hab
  choose KB hKB0 hKB using fun (i j : ι) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices (k - 1)) =>
    productJet_bound hUo (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (hBs i j) (k - 1)
      ((hBb i j).mono (Nat.sub_le k 1)) hab
  choose KE hKE0 hKE using fun (i j : ι) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices (k - 1)) =>
    productJet_bound hUo (w := wE) (fun _ => (Real.exp_pos _).le) (hEs i j) (k - 1)
      ((hEb i j).mono (Nat.sub_le k 1)) hab
  set T : ι → ι → (chartMultiIndices (k - 1)) → ℝ := fun i j ab =>
    K0 i j ab.1 ab.2 + K1 i j ab.1 ab.2 + |δ * σ| * K1 i j ab.1 ab.2 + KB i j ab.1 ab.2 +
      KE i j ab.1 ab.2 with hT
  set M : ℝ := ∑ i, ∑ j, ∑ ab, T i j ab with hM
  have hT0 : ∀ i j ab, 0 ≤ T i j ab := fun i j ab => by
    have h0 := hK00 i j ab.1 ab.2
    have h1 := hK10 i j ab.1 ab.2
    have h2 := hKB0 i j ab.1 ab.2
    have h3 := hKE0 i j ab.1 ab.2
    have h4 : 0 ≤ |δ * σ| * K1 i j ab.1 ab.2 := mul_nonneg (abs_nonneg _) h1
    simp only [hT]
    linarith
  have hTM : ∀ i j ab, T i j ab ≤ M := by
    intro i j ab
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ∑ ab, T i j ab)
      (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun ab _ => hT0 i j ab)
      (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ ab, T i j ab)
      (fun j _ => Finset.sum_nonneg fun ab _ => hT0 i j ab) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun ab => T i j ab) (fun ab _ => hT0 i j ab)
      (Finset.mem_univ ab)
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun ab _ => hT0 i j ab
  set nι : ℝ := (Fintype.card ι : ℝ) with hnι
  set n1 : ℝ := ((chartMultiIndices (k - 1)).card : ℝ) with hn1
  set n0 : ℝ := ((chartMultiIndices k).card : ℝ) with hn0
  refine ⟨nι * n1 * M * (n0 + V), mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) hM0) (add_nonneg (Nat.cast_nonneg _) hV0), fun c hc ρ hρ => ?_⟩
  have hρp : ∀ i, IsEndPeriodic en.region (fun y => ρ y i) := fun i => (hρ i).1
  choose G hG using fun i => (hρ i).2
  have hJ : ∀ i, IsWordJet en.region.strip k (fun y => ρ y i) (G i) := fun i ab hab =>
    (hG i ab hab).1
  have hS0 : ∀ i, IsWordJet en.region.strip (k - 1) (G i (1, 0))
      (fun ab => G i (ab + (1, 0))) := fun i => by
    have h : IsWordJet en.region.strip (k - 1 + 1) (fun y => ρ y i) (G i) := by
      rw [hk1]
      exact hJ i
    simpa using h.shift hUo 0
  have hS1 : ∀ i, IsWordJet en.region.strip (k - 1) (G i (0, 1))
      (fun ab => G i (ab + (0, 1))) := fun i => by
    have h : IsWordJet en.region.strip (k - 1 + 1) (fun y => ρ y i) (G i) := by
      rw [hk1]
      exact hJ i
    simpa using h.shift hUo 1
  set u : PlaneCoord → ι → ℝ := fun y => c + Real.exp (-δ * en.region.distance y) • ρ y with hu
  set du : Fin 2 → PlaneCoord → ι → ℝ := fun d y i => Real.exp (-δ * (σ * (y 1 - N))) *
    (G i (if d = 0 then (1, 0) else (0, 1)) y - δ * (σ * (planeDir d) 1) * ρ y i) with hdu
  set η : PlaneCoord → ι → ℝ := fun y => en.op.onJet y (u y) (fun d => du d y) with hη
  set w : ι → PlaneCoord → ℝ := fun i y => ∑ j,
    (en.op.A y 0 i j * G j (1, 0) y + en.op.A y 1 i j * G j (0, 1) y + en.op.B y i j * ρ y j +
      -(δ * σ) * (en.op.A y 1 i j * ρ y j) + E i j y * c j) with hw
  set H : ι → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => ∑ j,
    (evalTerms (termsXY (fun y => en.op.A y 0 i j) ab.2 ab.1) (fun cd => G j (cd + (1, 0))) y +
      evalTerms (termsXY (fun y => en.op.A y 1 i j) ab.2 ab.1) (fun cd => G j (cd + (0, 1))) y +
      evalTerms (termsXY (fun y => en.op.B y i j) ab.2 ab.1) (G j) y +
      -(δ * σ) * evalTerms (termsXY (fun y => en.op.A y 1 i j) ab.2 ab.1) (G j) y +
      evalTerms (termsXY (E i j) ab.2 ab.1) (constJet (c j)) y) with hH
  have hWJ : ∀ i, IsWordJet en.region.strip (k - 1) (w i) (H i) := by
    intro i
    refine IsWordJet.sum hUo Finset.univ _ _ fun j _ => ?_
    have hGr := (hJ j).mono (Nat.sub_le k 1)
    exact ((((((hS0 j).mul hUo (hAs 0 i j)).add hUo ((hS1 j).mul hUo (hAs 1 i j))).add hUo
      (hGr.mul hUo (hBs i j))).add hUo ((hGr.mul hUo (hAs 1 i j)).smul hUo (-(δ * σ)))).add hUo
      ((IsWordJet.const en.region.strip (k - 1) (c j)).mul hUo (hEs i j)))
  -- the weak equation
  have hdu : ∀ d i, chartWeakDeriv en.region.strip (planeDir d) (fun y => u y i)
      (fun y => du d y i) := by
    intro d i
    have hρd : chartWeakDeriv en.region.strip (planeDir d) (fun y => ρ y i)
        (G i (if d = 0 then (1, 0) else (0, 1))) := by
      have hm : (if d = 0 then ((1, 0) : ℕ × ℕ) else (0, 1)) ∈ chartMultiIndices k := by
        refine extMem_idx.mpr ?_
        split <;> simpa using hk
      have h := (hJ i).step hUo (v := planeDir d) (m := (0, 0))
        (m' := if d = 0 then (1, 0) else (0, 1)) (extMem_idx.mpr (Nat.zero_le _)) hm
        (by fin_cases d <;> rfl)
      exact extWd_congr h (hJ i).ae_zero.symm EventuallyEq.rfl
    set L : PlaneCoord →L[ℝ] ℝ := (-δ * σ) • EuclideanSpace.proj (1 : Fin 2) with hL
    obtain ⟨a, ha⟩ : ∃ a : PlaneCoord → ℝ,
        a = fun y => Real.exp (-δ * (σ * (y 1 - N))) := ⟨_, rfl⟩
    have haL : a = fun y => Real.exp (L y + δ * σ * N) := by
      rw [ha]
      funext y
      have : L y = -δ * σ * y 1 := by simp [hL]
      rw [this]
      congr 1
      ring
    have has : ∀ m : ℕ, ContDiffOn ℝ m a en.region.strip := fun m => by
      rw [haL]
      exact (Real.contDiff_exp.comp (L.contDiff.add contDiff_const)).contDiffOn
    have hfd : ∀ y, fderiv ℝ a y (planeDir d) = a y * (-δ * σ * (planeDir d) 1) := by
      intro y
      have h := (L.hasFDerivAt.add_const (δ * σ * N) (x := y)).exp
      have h' : HasFDerivAt a (Real.exp (L y + δ * σ * N) • L) y := by
        rw [haL]
        exact h
      rw [h'.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
      have e1 : L (planeDir d) = -δ * σ * (planeDir d) 1 := by simp [hL]
      rw [e1, haL]
    have hmul := weakMultiplier _ hUo (planeDir d) a _ _ has hρd
    have hsum := weakAdd hUo (weakConst en.region.strip (planeDir d) (c i)) hmul
    refine extWd_congr hsum (Filter.Eventually.of_forall fun y => ?_)
      (Filter.Eventually.of_forall fun y => ?_)
    · show c i + a y * ρ y i = c i + Real.exp (-δ * en.region.distance y) * ρ y i
      rw [hregion, hdist, ha]
    · show 0 + (a y * G i (if d = 0 then (1, 0) else (0, 1)) y +
          ρ y i * fderiv ℝ a y (planeDir d)) =
        Real.exp (-δ * (σ * (y 1 - N))) *
          (G i (if d = 0 then (1, 0) else (0, 1)) y - δ * (σ * (planeDir d) 1) * ρ y i)
      rw [hfd]
      simp only [ha]
      ring
  have hweak : en.op.WeakEquation en.region.strip u η :=
    weakEquation_of_weakDeriv en.op hUo hell u du η hdu (Filter.Eventually.of_forall fun y => rfl)
  -- the weighted image
  set f : PlaneCoord → ι → ℝ := fun y => Real.exp (δ * en.region.distance y) • η y with hf
  have hfw : ∀ y i, f y i = w i y := by
    intro y i
    have e1 : η y i = ∑ j, (en.op.A y 0 i j * du 0 y j + en.op.A y 1 i j * du 1 y j +
        en.op.B y i j * u y j) := by
      simp only [hη, ChartFirstOrder.onJet, Pi.add_apply, Finset.sum_apply, Matrix.mulVec,
        Fin.sum_univ_two, Finset.sum_add_distrib]
      rfl
    show Real.exp (δ * en.region.distance y) * η y i = w i y
    rw [e1, Finset.mul_sum, hregion, hdist]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : (planeDir 0) 1 = 0 := by simp [planeDir]
    have h1 : (planeDir 1) 1 = 1 := by simp [planeDir]
    have huj : u y j = c j + Real.exp (-δ * (σ * (y 1 - N))) * ρ y j := by
      show c j + Real.exp (-δ * en.region.distance y) * ρ y j = _
      rw [hregion, hdist]
    have hd0 : du 0 y j = Real.exp (-δ * (σ * (y 1 - N))) * G j (1, 0) y := by
      show Real.exp (-δ * (σ * (y 1 - N))) * (G j (1, 0) y - δ * (σ * (planeDir 0) 1) * ρ y j) = _
      rw [h0]
      ring
    have hd1 : du 1 y j = Real.exp (-δ * (σ * (y 1 - N))) * (G j (0, 1) y - δ * σ * ρ y j) := by
      show Real.exp (-δ * (σ * (y 1 - N))) * (G j (0, 1) y - δ * (σ * (planeDir 1) 1) * ρ y j) = _
      rw [h1, mul_one]
    rw [huj, hd0, hd1, ← hEc c hc y i j]
    have hx : Real.exp (δ * (σ * (y 1 - N))) * Real.exp (-δ * (σ * (y 1 - N))) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    linear_combination (en.op.A y 0 i j * G j (1, 0) y +
      en.op.A y 1 i j * (G j (0, 1) y - δ * σ * ρ y j) + en.op.B y i j * ρ y j) * hx
  have hfae : ∀ i, w i =ᵐ[volume.restrict en.region.strip] fun y => f y i := fun i =>
    Filter.Eventually.of_forall fun y => (hfw y i).symm
  -- periodicity
  have hperf : ∀ i, IsEndPeriodic en.region (fun y => f y i) := by
    intro i
    have hρa : ∀ᵐ y ∂volume.restrict en.region.strip, ∀ j, ρ (y + planeDir 0) j = ρ y j :=
      ae_all_iff.2 fun j => hρp j
    have hG1 : ∀ᵐ y ∂volume.restrict en.region.strip, ∀ j,
        G j (1, 0) (y + planeDir 0) = G j (1, 0) y :=
      ae_all_iff.2 fun j => (hJ j).periodic hUo (planeDir 0) hinv (hρp j)
        (extMem_idx.mpr (by simpa using hk))
    have hG2 : ∀ᵐ y ∂volume.restrict en.region.strip, ∀ j,
        G j (0, 1) (y + planeDir 0) = G j (0, 1) y :=
      ae_all_iff.2 fun j => (hJ j).periodic hUo (planeDir 0) hinv (hρp j)
        (extMem_idx.mpr (by simpa using hk))
    show ∀ᵐ y ∂volume.restrict en.region.strip, f (y + planeDir 0) i = f y i
    filter_upwards [hρa, hG1, hG2, ae_restrict_mem hUo.measurableSet] with y h1 h2 h3 hy
    rw [hfw, hfw]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hA : ∀ d, en.op.A (y + planeDir 0) d = en.op.A y d := hen.periodic_A y hy
    have hB : en.op.B (y + planeDir 0) = en.op.B y := hen.periodic_B y hy
    rw [h1 j, h2 j, h3 j, hA 0, hA 1, hB, hEp i j y hy]
  -- measurability
  have hGm : ∀ j, ∀ cd ∈ chartMultiIndices k,
      AEStronglyMeasurable (G j cd) (volume.restrict en.region.strip) := fun j cd hcd =>
    jet_aesm hUo (hJ j) hk hcd
  have hGLp : ∀ j, ∀ cd ∈ chartMultiIndices k, Memℒp (G j cd) 2 μP := by
    intro j cd hcd
    refine ⟨(hGm j cd hcd).mono_measure hμle, ?_⟩
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h := (hG j cd hcd).2
    rw [← h2, lintegral_nnnorm_rpow_eq _ exponent_two, h2] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h
  have hshift : ∀ (ab : ℕ × ℕ) (u' : ℕ × ℕ), u'.1 + u'.2 ≤ 1 → ab ∈ chartMultiIndices (k - 1) →
      ab + u' ∈ chartMultiIndices k := by
    intro ab u' hu' hab
    have := extMem_idx.mp hab
    refine extMem_idx.mpr ?_
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have hterms : ∀ (a : PlaneCoord → ℝ), SmoothOnAll en.region.strip a →
      ∀ ab ∈ chartMultiIndices (k - 1), ∀ F : ℕ × ℕ → PlaneCoord → ℝ,
      (∀ cd ∈ chartMultiIndices (k - 1),
        AEStronglyMeasurable (F cd) (volume.restrict en.region.strip)) →
      AEStronglyMeasurable (evalTerms (termsXY a ab.2 ab.1) F)
        (volume.restrict en.region.strip) := by
    intro a ha ab hab F hF
    refine evalTerms_aemeasurable hUo.measurableSet _
      (fun t ht => (smooth_termsXY hUo ha ab.2 ab.1 t ht 0).continuousOn) F fun t ht => ?_
    have hi := index_termsXY a ab.2 ab.1 t ht
    have h := extMem_idx.mp hab
    exact hF _ (extMem_idx.mpr (by omega))
  have hHm : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1),
      AEStronglyMeasurable (H i ab) (volume.restrict en.region.strip) := by
    intro i ab hab
    have e : H i ab = fun y => ∑ j,
        (evalTerms (termsXY (fun y => en.op.A y 0 i j) ab.2 ab.1)
            (fun cd => G j (cd + (1, 0))) y +
          evalTerms (termsXY (fun y => en.op.A y 1 i j) ab.2 ab.1)
            (fun cd => G j (cd + (0, 1))) y +
          evalTerms (termsXY (fun y => en.op.B y i j) ab.2 ab.1) (G j) y +
          -(δ * σ) * evalTerms (termsXY (fun y => en.op.A y 1 i j) ab.2 ab.1) (G j) y +
          evalTerms (termsXY (E i j) ab.2 ab.1) (constJet (c j)) y) := rfl
    rw [e]
    refine Finset.aestronglyMeasurable_sum (μ := volume.restrict en.region.strip) Finset.univ
      fun j _ => ?_
    have hGr : ∀ cd ∈ chartMultiIndices (k - 1),
        AEStronglyMeasurable (G j cd) (volume.restrict en.region.strip) := fun cd hcd =>
      hGm j cd (by simpa using hshift cd (0, 0) (by simp) hcd)
    have t1 := hterms _ (hAs 0 i j) ab hab (fun cd => G j (cd + (1, 0)))
      (fun cd hcd => hGm j _ (hshift cd (1, 0) (by simp) hcd))
    have t2 := hterms _ (hAs 1 i j) ab hab (fun cd => G j (cd + (0, 1)))
      (fun cd hcd => hGm j _ (hshift cd (0, 1) (by simp) hcd))
    have t3 := hterms _ (hBs i j) ab hab (G j) hGr
    have t4 := (hterms _ (hAs 1 i j) ab hab (G j) hGr).const_mul (-(δ * σ))
    have t5 := hterms _ (hEs i j) ab hab (constJet (c j)) (fun _ _ => aestronglyMeasurable_const)
    exact (((t1.add t2).add t3).add t4).add t5
  -- the pointwise bound
  set S : PlaneCoord → ℝ := fun y => ∑ j, ∑ cd ∈ chartMultiIndices k, |G j cd y| with hSdef
  set Tc : PlaneCoord → ℝ := fun y => ∑ j, |c j| * wE y with hTc
  have hbound : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1), ∀ y ∈ en.region.strip,
      |H i ab y| ≤ M * (S y + Tc y) := by
    intro i ab hab y hy
    have hterm : ∀ j,
        |evalTerms (termsXY (fun y => en.op.A y 0 i j) ab.2 ab.1) (fun cd => G j (cd + (1, 0))) y +
          evalTerms (termsXY (fun y => en.op.A y 1 i j) ab.2 ab.1) (fun cd => G j (cd + (0, 1))) y +
          evalTerms (termsXY (fun y => en.op.B y i j) ab.2 ab.1) (G j) y +
          -(δ * σ) * evalTerms (termsXY (fun y => en.op.A y 1 i j) ab.2 ab.1) (G j) y +
          evalTerms (termsXY (E i j) ab.2 ab.1) (constJet (c j)) y| ≤
        M * ((∑ cd ∈ chartMultiIndices k, |G j cd y|) + |c j| * wE y) := by
      intro j
      set s := ∑ cd ∈ chartMultiIndices k, |G j cd y| with hs
      have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hlow : ∑ cd ∈ chartMultiIndices (k - 1), |G j cd y| ≤ s := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun cd hcd => ?_) fun _ _ _ => abs_nonneg _
        simpa using hshift cd (0, 0) (by simp) hcd
      have h1 := hK0 i j ab hab (fun cd => G j (cd + (1, 0))) y hy
      have h2 := hK1 i j ab hab (fun cd => G j (cd + (0, 1))) y hy
      have h3 := hKB i j ab hab (G j) y hy
      have h4 := hK1 i j ab hab (G j) y hy
      have h5 := hKE i j ab hab (constJet (c j)) y hy
      rw [mul_one] at h1 h2 h3 h4
      rw [sum_constJet] at h5
      have h1' := h1.trans (mul_le_mul_of_nonneg_left
        (sum_shift_le (1, 0) rfl hk (fun cd => |G j cd y|) (fun _ => abs_nonneg _))
        (hK00 i j ab hab))
      have h2' := h2.trans (mul_le_mul_of_nonneg_left
        (sum_shift_le (0, 1) rfl hk (fun cd => |G j cd y|) (fun _ => abs_nonneg _))
        (hK10 i j ab hab))
      have h3' := h3.trans (mul_le_mul_of_nonneg_left hlow (hKB0 i j ab hab))
      have h4' := h4.trans (mul_le_mul_of_nonneg_left hlow (hK10 i j ab hab))
      have h4'' : |-(δ * σ) * evalTerms (termsXY (fun y => en.op.A y 1 i j) ab.2 ab.1) (G j) y| ≤
          |δ * σ| * (K1 i j ab hab * s) := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left h4' (abs_nonneg _)
      have hTv := hTM i j ⟨ab, hab⟩
      simp only [hT] at hTv
      have hw0 : 0 ≤ |c j| * wE y := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      have h0 := hK00 i j ab hab
      have h10 := hK10 i j ab hab
      have hB0 := hKB0 i j ab hab
      have hE0 := hKE0 i j ab hab
      have hd10 : 0 ≤ |δ * σ| * K1 i j ab hab := mul_nonneg (abs_nonneg _) h10
      have h5' : |evalTerms (termsXY (E i j) ab.2 ab.1) (constJet (c j)) y| ≤
          KE i j ab hab * (|c j| * wE y) := h5.trans (le_of_eq (by ring))
      have hsumA : K0 i j ab hab + K1 i j ab hab + |δ * σ| * K1 i j ab hab + KB i j ab hab ≤ M := by
        linarith
      have hsumE : KE i j ab hab ≤ M := by linarith
      calc _ ≤ K0 i j ab hab * s + K1 i j ab hab * s + KB i j ab hab * s +
            |δ * σ| * (K1 i j ab hab * s) + KE i j ab hab * (|c j| * wE y) := by
            refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add
              ((abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add h1' h2')) h3'))
              h4'')) h5')
        _ = (K0 i j ab hab + K1 i j ab hab + |δ * σ| * K1 i j ab hab + KB i j ab hab) * s +
            KE i j ab hab * (|c j| * wE y) := by ring
        _ ≤ M * s + M * (|c j| * wE y) :=
            add_le_add (mul_le_mul_of_nonneg_right hsumA hs0)
              (mul_le_mul_of_nonneg_right hsumE hw0)
        _ = M * (s + |c j| * wE y) := by ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
  -- the L² bound
  have hSLp : Memℒp S 2 μP := by
    refine memℒp_finset_sum _ fun j _ => memℒp_finset_sum _ fun cd hcd => ?_
    exact (hGLp j cd hcd).norm
  have hTLp : Memℒp Tc 2 μP :=
    memℒp_finset_sum _ fun j _ => hwELp.const_mul _
  set R : ι → ℝ := fun j => endSobolevNorm en.region k (fun y => ρ y j) with hR
  have hR0 : ∀ j, 0 ≤ R j := fun j => ENNReal.toReal_nonneg
  have hGR : ∀ j, ∀ cd ∈ chartMultiIndices k, (eLpNorm (G j cd) 2 μP).toReal ≤ R j := by
    intro j
    exact (endNorm_jet (dir := en.direction) (N := N) (hG j)
      (fun cd hcd => (hGm j cd hcd).mono_measure hμle)).1
  have hSn : (eLpNorm S 2 μP).toReal ≤ n0 * ∑ j, R j := by
    have h1 : eLpNorm S 2 μP ≤ ∑ j, ∑ cd ∈ chartMultiIndices k, eLpNorm (G j cd) 2 μP := by
      have e : S = ∑ j, ∑ cd ∈ chartMultiIndices k, fun y => ‖G j cd y‖ := by
        funext y
        simp only [hSdef, Finset.sum_apply, Real.norm_eq_abs]
      rw [e]
      refine (eLpNorm_sum_le (fun j _ => ?_) one_le_two).trans (Finset.sum_le_sum fun j _ => ?_)
      · exact Finset.aestronglyMeasurable_sum' _ fun cd hcd => (hGLp j cd hcd).1.norm
      · refine (eLpNorm_sum_le (fun cd hcd => (hGLp j cd hcd).1.norm) one_le_two).trans
          (Finset.sum_le_sum fun cd _ => le_of_eq (eLpNorm_norm _))
    have hfin : ∀ j, ∀ cd ∈ chartMultiIndices k, eLpNorm (G j cd) 2 μP ≠ ⊤ := fun j cd hcd =>
      (hGLp j cd hcd).eLpNorm_ne_top
    have hfin' : ∀ j, (∑ cd ∈ chartMultiIndices k, eLpNorm (G j cd) 2 μP) ≠ ⊤ := fun j =>
      (ENNReal.sum_lt_top.2 fun cd hcd => (hfin j cd hcd).lt_top).ne
    refine (ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun j _ => (hfin' j).lt_top).ne h1).trans ?_
    rw [ENNReal.toReal_sum fun j _ => hfin' j, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [ENNReal.toReal_sum (hfin j)]
    refine (Finset.sum_le_sum (hGR j)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hTn : (eLpNorm Tc 2 μP).toReal ≤ V * ∑ j, |c j| := by
    have e : Tc = (∑ j, |c j|) • wE := by
      funext y
      simp only [hTc, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    have hs0 : 0 ≤ ∑ j, |c j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [e, eLpNorm_const_smul, ENNReal.toReal_mul]
    have h2 : (‖∑ j, |c j|‖₊ : ℝ≥0∞).toReal = ∑ j, |c j| := by
      rw [ENNReal.coe_toReal, coe_nnnorm, Real.norm_of_nonneg hs0]
    exact le_of_eq (by rw [mul_comm]; exact congrArg (V * ·) h2)
  have hHb : ∀ i, ∀ ab ∈ chartMultiIndices (k - 1), Memℒp (H i ab) 2 μP ∧
      (eLpNorm (H i ab) 2 μP).toReal ≤ M * (n0 * (∑ j, R j) + V * ∑ j, |c j|) := by
    intro i ab hab
    have hg : Memℒp (fun y => M * (S y + Tc y)) 2 μP := (hSLp.add hTLp).const_mul M
    have hae : ∀ᵐ y ∂μP, ‖H i ab y‖ ≤ M * (S y + Tc y) := by
      have h : ∀ᵐ y ∂volume.restrict en.region.strip, ‖H i ab y‖ ≤ M * (S y + Tc y) :=
        ae_restrict_of_forall_mem hUo.measurableSet fun y hy => by
          rw [Real.norm_eq_abs]
          exact hbound i ab hab y hy
      exact h.filter_mono (ae_mono hμle)
    have hmeas := (hHm i ab hab).mono_measure hμle
    refine ⟨hg.of_le hmeas (hae.mono fun y hy => hy.trans (le_abs_self _)), ?_⟩
    have h1 : eLpNorm (H i ab) 2 μP ≤ eLpNorm (fun y => M * (S y + Tc y)) 2 μP :=
      eLpNorm_mono_ae_real hae
    refine (ENNReal.toReal_mono hg.eLpNorm_ne_top h1).trans ?_
    have h2 : (eLpNorm (fun y => M * (S y + Tc y)) 2 μP).toReal =
        M * (eLpNorm (S + Tc) 2 μP).toReal := by
      have e : (fun y => M * (S y + Tc y)) = M • (S + Tc) := by
        funext y
        simp
      rw [e, eLpNorm_const_smul, ENNReal.toReal_mul]
      have h3 : (‖M‖₊ : ℝ≥0∞).toReal = M := by
        rw [ENNReal.coe_toReal, coe_nnnorm, Real.norm_of_nonneg hM0]
      exact congrArg (· * (eLpNorm (S + Tc) 2 μP).toReal) h3
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have h4 := eLpNorm_add_le hSLp.1 hTLp.1 (one_le_two (α := ℝ≥0∞))
    have h5 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨hSLp.eLpNorm_ne_top, hTLp.eLpNorm_ne_top⟩) h4
    rw [ENNReal.toReal_add hSLp.eLpNorm_ne_top hTLp.eLpNorm_ne_top] at h5
    exact h5.trans (add_le_add hSn hTn)
  -- assembly
  have hJet : ∀ i, HasEndWeakJet en.region (k - 1) (fun y => f y i) (H i) := by
    intro i ab hab
    refine ⟨(chartWeakDerivWord_congr _ _ (hfae i) _).mp (hWJ i ab hab), ?_⟩
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    show ∫⁻ y in en.region.period, (‖H i ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) < ⊤
    rw [← h2, lintegral_nnnorm_rpow_eq _ exponent_two, h2]
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).2 (hHb i ab hab).1.eLpNorm_lt_top
  refine ⟨η, ⟨du, hdu, fun y => rfl⟩, hweak, fun i => ⟨hperf i, H i, hJet i⟩, ?_⟩
  set X : ℝ := (∑ i, |c i|) + ∑ j, R j with hX
  have hvec : endSobolevNormVec en.region k ρ = ∑ j, R j := rfl
  rw [hvec]
  have hsR : 0 ≤ ∑ j, R j := Finset.sum_nonneg fun j _ => hR0 j
  have hsc : 0 ≤ ∑ j, |c j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hone : ∀ i, endSobolevNorm en.region (k - 1) (fun y => f y i) ≤
      n1 * (M * (n0 * (∑ j, R j) + V * ∑ j, |c j|)) := by
    intro i
    have h := (endNorm_jet (dir := en.direction) (N := N) (hJet i)
      (fun ab hab => (hHb i ab hab).1.1)).2
    refine h.trans ((Finset.sum_le_sum fun ab hab => (hHb i ab hab).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have hfinal : n0 * (∑ j, R j) + V * ∑ j, |c j| ≤ (n0 + V) * X := by
    have h1 : 0 ≤ n0 * ∑ j, |c j| := mul_nonneg (Nat.cast_nonneg _) hsc
    have h2 : 0 ≤ V * ∑ j, R j := mul_nonneg hV0 hsR
    have e : (n0 + V) * X = n0 * (∑ j, R j) + V * (∑ j, |c j|) +
        (n0 * (∑ j, |c j|) + V * ∑ j, R j) := by
      rw [hX]
      ring
    rw [e]
    linarith
  calc endSobolevNormVec en.region (k - 1) f
      ≤ ∑ _i : ι, n1 * (M * (n0 * (∑ j, R j) + V * ∑ j, |c j|)) :=
        Finset.sum_le_sum fun i _ => hone i
    _ = nι * (n1 * (M * (n0 * (∑ j, R j) + V * ∑ j, |c j|))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ nι * (n1 * (M * ((n0 + V) * X))) := by
        have h1 : (0 : ℝ) ≤ nι := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hfinal hM0) h2) h1
    _ = nι * n1 * M * (n0 + V) * X := by ring

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
