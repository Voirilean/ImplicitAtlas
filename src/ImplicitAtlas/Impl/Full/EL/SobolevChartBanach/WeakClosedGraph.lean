import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-! Closedness of the local weak derivative graph used in Pardon's Sobolev model. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem lp_locallyIntegrableOn {U : Set PlaneCoord} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (a : Lp ℝ p (volume.restrict U)) :
    LocallyIntegrableOn (a : PlaneCoord → ℝ) U volume := by
  intro x hx
  let K := Metric.closedBall x 1
  have hK : IsCompact K := isCompact_closedBall x 1
  haveI : IsFiniteMeasure ((volume.restrict U).restrict K) :=
    ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hK.measure_lt_top (μ := volume.restrict U)⟩
  refine ⟨K ∩ U, inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x zero_lt_one))
    self_mem_nhdsWithin, ?_⟩
  simpa only [IntegrableOn, Measure.restrict_restrict hK.isClosed.measurableSet] using
    ((Lp.memℒp a).restrict K).integrable hp

private theorem direction_compactSupport {φ : PlaneCoord → ℝ}
    (hφ : HasCompactSupport φ) (v : PlaneCoord) :
    HasCompactSupport (fun x => fderiv ℝ φ x v) := by
  apply hφ.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply support_fderiv_subset ℝ
  intro hzero
  exact hx (by simp [hzero])

/-- Hölder's bound for the integral pairing with a fixed test function. -/
private theorem pairing_bound {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ≥0∞}
    (hpq : 1 / (1 : ℝ≥0∞) = 1 / p + 1 / q)
    {a ψ : X → ℝ} (ha : Memℒp a p μ) (hψ : Memℒp ψ q μ) :
    Integrable (fun x => a x * ψ x) μ ∧
      ‖∫ x, a x * ψ x ∂μ‖ ≤ (eLpNorm a p μ).toReal * (eLpNorm ψ q μ).toReal := by
  have hm : AEStronglyMeasurable (fun x => a x * ψ x) μ := ha.1.mul hψ.1
  have hb : eLpNorm (fun x => a x * ψ x) 1 μ ≤ eLpNorm a p μ * eLpNorm ψ q μ := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (eLpNorm_smul_le_mul_eLpNorm (𝕜 := ℝ) (E := ℝ) (p := 1)
        (φ := a) (f := ψ) hψ.1 ha.1 hpq)
  have hfin : eLpNorm a p μ * eLpNorm ψ q μ ≠ ⊤ := ENNReal.mul_ne_top ha.2.ne hψ.2.ne
  have hprod : Memℒp (fun x => a x * ψ x) 1 μ :=
    ⟨hm, hb.trans_lt (lt_top_iff_ne_top.mpr hfin)⟩
  refine ⟨memℒp_one_iff_integrable.mp hprod, ?_⟩
  calc
    _ ≤ ∫ x, ‖a x * ψ x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x => a x * ψ x) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact integral_norm_eq_lintegral_enorm hm
    _ ≤ _ := by simpa only [ENNReal.toReal_mul] using ENNReal.toReal_mono hfin hb

private theorem pairing_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ≥0∞}
    (hpq : 1 / (1 : ℝ≥0∞) = 1 / p + 1 / q)
    (a : ℕ → Lp ℝ p μ) (A : Lp ℝ p μ)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
      (eLpNorm (fun x => a n x - A x) p μ).toReal < ε)
    {ψ : X → ℝ} (hψ : Memℒp ψ q μ) :
    Tendsto (fun n => ∫ x, a n x * ψ x ∂μ) atTop
      (𝓝 (∫ x, A x * ψ x ∂μ)) := by
  let C := (eLpNorm ψ q μ).toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := ha (ε / (C + 1)) (div_pos hε (by linarith))
  refine ⟨m, fun n hn => ?_⟩
  have hdiff : Memℒp (fun x => a n x - A x) p μ := (Lp.memℒp (a n)).sub (Lp.memℒp A)
  rw [dist_eq_norm, ← integral_sub (pairing_bound hpq (Lp.memℒp (a n)) hψ).1
    (pairing_bound hpq (Lp.memℒp A) hψ).1]
  simp only [← sub_mul]
  refine (pairing_bound hpq hdiff hψ).2.trans_lt ?_
  change (eLpNorm (fun x => a n x - A x) p μ).toReal * C < ε
  have hlt := (lt_div_iff₀ (show 0 < C + 1 by linarith)).mp (hm n hn)
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x => a n x - A x) p μ)]

theorem weakDerivLimit (U : Set PlaneCoord) (_hU : IsOpen U) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (v : PlaneCoord)
    (f g : ℕ → Lp ℝ p (volume.restrict U)) (F G : Lp ℝ p (volume.restrict U))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
      (eLpNorm (fun x => f n x - F x) p (volume.restrict U)).toReal < ε)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ n : ℕ, m ≤ n →
      (eLpNorm (fun x => g n x - G x) p (volume.restrict U)).toReal < ε)
    (hd : ∀ n, chartWeakDeriv U v (f n) (g n)) : chartWeakDeriv U v F G := by
  have hp₁ : 1 ≤ p := hp.1.le
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  have hpq : 1 / (1 : ℝ≥0∞) = 1 / p + 1 / q := by
    simp only [one_div, inv_one, q, inv_inv]
    rw [add_comm, tsub_add_cancel_of_le]
    simpa using ENNReal.inv_le_inv.mpr hp₁
  refine ⟨lp_locallyIntegrableOn hp₁ F, lp_locallyIntegrableOn hp₁ G, ?_⟩
  intro φ hφ
  have hφq : Memℒp φ q (volume.restrict U) :=
    (hφ.1 0).continuous.memℒp_of_hasCompactSupport hφ.2.1
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    ((hφ.1 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφq : Memℒp (fun x => fderiv ℝ φ x v) q (volume.restrict U) :=
    hdφ.memℒp_of_hasCompactSupport (direction_compactSupport hφ.2.1 v)
  have h₁ := pairing_tendsto hpq f F hf hdφq
  have h₂ := (pairing_tendsto hpq g G hg hφq).neg
  exact tendsto_nhds_unique h₁ <| h₂.congr fun n => ((hd n).2.2 φ hφ).symm

end ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
