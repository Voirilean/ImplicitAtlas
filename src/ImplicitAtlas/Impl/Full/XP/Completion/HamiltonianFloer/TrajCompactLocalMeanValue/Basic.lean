import ImplicitAtlas.Specs.Full.HF.TrajCompactLocalSplit
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Perturbed Mean-Value Inequality for Rescaled Floer Maps

Pardon, arXiv:1309.2370v6, Appendices B.9, C.9; McDuff–Salamon (2nd ed.), Lemma 4.3.1 & §8.1.

Given a Gromov graph-trick closed symplectic target `G : RescaledGraphTarget σ`, we apply the
already-proved interior mean-value inequality `GW.GromovLocal.Interior.Basic.proved G.M_big G.J_big`
to the lifted `J_big`-holomorphic map `G.lift ℓ t₀ r u` on a uniformly shrunk ball `B(z, α ρ)`
(chosen so the `+ r²` inhomogeneous energy contribution on `B(z, α ρ)` is at most `δ₀ / 2`), and
transfer energy and energy density via `G.density_upper` and `G.density_lower`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalMeanValue.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLocalSplit

theorem proved : TrajCompactLocalMeanValueStep := by
  intro E _ _ _ X _ _ M n σ G
  letI := G.instNormedAddCommGroup
  letI := G.instNormedSpace
  letI := G.instFiniteDimensional
  letI := G.instTopologicalSpace
  letI := G.instChartedSpace
  have hInt : GW.GromovInteriorFacts G.J_big :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Basic.proved G.M_big G.J_big
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hmv⟩ := hInt.meanValue
  have hCu : 0 < G.C_upper := G.C_upper_pos
  have hCl : 0 < G.C_lower := G.C_lower_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  let δ : ℝ := δ₀ / (2 * G.C_upper)
  have hδ : 0 < δ := by positivity
  let α : ℝ := min 1 (δ₀ / (2 * G.C_upper * Real.pi + 1))
  have hα_pos : 0 < α := lt_min one_pos (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_bound : G.C_upper * (Real.pi * α ^ 2) ≤ δ₀ / 2 := by
    have hα_le : α ≤ δ₀ / (2 * G.C_upper * Real.pi + 1) := min_le_right _ _
    have hden : 0 < 2 * G.C_upper * Real.pi + 1 := by positivity
    have h1 : α * (2 * G.C_upper * Real.pi + 1) ≤ δ₀ := (le_div_iff₀ hden).mp hα_le
    have h2 : α ^ 2 ≤ α := by nlinarith
    have h3 : 0 ≤ G.C_upper * Real.pi := by positivity
    nlinarith
  let C : ℝ := G.C_lower * max (C₀ * G.C_upper / α ^ 2) (C₀ * G.C_upper * Real.pi + 1)
  have hC : 0 < C := by
    have h1 : 0 < C₀ * G.C_upper / α ^ 2 := by positivity
    exact mul_pos hCl (lt_of_lt_of_le h1 (le_max_left _ _))
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro ℓ t₀ r hℓ u z ρ hρ hρ1 hF hE
  have hr0 : 0 ≤ r := hℓ.1
  have hr1 : r ≤ 1 := hℓ.2.1
  let ρ' : ℝ := α * ρ
  have hρ'_pos : 0 < ρ' := mul_pos hα_pos hρ
  have hρ'_le : ρ' ≤ ρ := mul_le_of_le_one_left (le_of_lt hρ) hα_le1
  have hsub : Metric.ball z ρ' ⊆ Metric.ball z ρ := Metric.ball_subset_ball hρ'_le
  let U : ℂ → G.X_big := G.lift ℓ t₀ r u
  have hhol_big : GW.HolomorphicOn G.J_big U (Metric.ball z ρ) :=
    G.lift_holomorphic ℓ t₀ r u (Metric.ball z ρ) Metric.isOpen_ball hℓ hF
  have hhol' : GW.HolomorphicOn G.J_big U (Metric.ball z ρ') :=
    ⟨hhol_big.1.mono hsub, fun w hw => hhol_big.2 w (hsub hw)⟩
  have hVol : volume (Metric.ball z ρ') = ENNReal.ofReal (Real.pi * ρ' ^ 2) := by
    rw [Complex.volume_ball, ENNReal.ofReal_mul (le_of_lt hpi),
      ENNReal.ofReal_pow (le_of_lt hρ'_pos), ENNReal.ofReal_eq_coe_nnreal (le_of_lt hpi), mul_comm]
    rfl
  have hEn_big_le :
      GW.localEnergy G.J_big U (Metric.ball z ρ') ≤
        ENNReal.ofReal G.C_upper *
          (rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ) +
            ENNReal.ofReal (Real.pi * r ^ 2 * ρ' ^ 2)) := by
    calc GW.localEnergy G.J_big U (Metric.ball z ρ')
        = ∫⁻ w in Metric.ball z ρ', ENNReal.ofReal (GW.energyDensity G.J_big U w) := rfl
      _ ≤ ∫⁻ w in Metric.ball z ρ',
            ENNReal.ofReal G.C_upper *
              (ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u w) + ENNReal.ofReal (r ^ 2)) := by
          refine MeasureTheory.setLIntegral_mono_ae' measurableSet_ball ?_
          filter_upwards with w hw
          have hd := G.density_upper ℓ t₀ r u (Metric.ball z ρ) Metric.isOpen_ball hℓ hF w (hsub hw)
          calc ENNReal.ofReal (GW.energyDensity G.J_big U w)
              ≤ ENNReal.ofReal (G.C_upper * (rescaledFloerDensity σ ℓ t₀ r u w + r ^ 2)) :=
                ENNReal.ofReal_le_ofReal hd
            _ = ENNReal.ofReal G.C_upper *
                  ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u w + r ^ 2) :=
                ENNReal.ofReal_mul (le_of_lt hCu)
            _ ≤ ENNReal.ofReal G.C_upper *
                  (ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u w) + ENNReal.ofReal (r ^ 2)) :=
                mul_le_mul_left' ENNReal.ofReal_add_le _
      _ = ENNReal.ofReal G.C_upper *
            ∫⁻ w in Metric.ball z ρ',
              (ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u w) + ENNReal.ofReal (r ^ 2)) :=
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal G.C_upper *
            ((∫⁻ w in Metric.ball z ρ', ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u w)) +
             ∫⁻ _ in Metric.ball z ρ', ENNReal.ofReal (r ^ 2)) := by
          rw [MeasureTheory.lintegral_add_right _ measurable_const]
      _ ≤ ENNReal.ofReal G.C_upper *
            (rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ) +
              ENNReal.ofReal (Real.pi * r ^ 2 * ρ' ^ 2)) := by
          gcongr
          · exact MeasureTheory.lintegral_mono_set hsub
          · rw [MeasureTheory.setLIntegral_const, hVol, ← ENNReal.ofReal_mul (sq_nonneg r)]
            apply le_of_eq
            congr 1
            ring
  have hEn_big_le_δ₀ : GW.localEnergy G.J_big U (Metric.ball z ρ') ≤ ENNReal.ofReal δ₀ := by
    have h1 :
        ENNReal.ofReal G.C_upper *
          (rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ) +
            ENNReal.ofReal (Real.pi * r ^ 2 * ρ' ^ 2)) ≤
        ENNReal.ofReal (G.C_upper * (δ + Real.pi * r ^ 2 * ρ' ^ 2)) := by
      have hnonneg : 0 ≤ Real.pi * r ^ 2 * ρ' ^ 2 := by positivity
      calc ENNReal.ofReal G.C_upper *
              (rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ) +
                ENNReal.ofReal (Real.pi * r ^ 2 * ρ' ^ 2))
          ≤ ENNReal.ofReal G.C_upper *
              (ENNReal.ofReal δ + ENNReal.ofReal (Real.pi * r ^ 2 * ρ' ^ 2)) := by
            gcongr
        _ = ENNReal.ofReal G.C_upper * ENNReal.ofReal (δ + Real.pi * r ^ 2 * ρ' ^ 2) := by
            rw [← ENNReal.ofReal_add (le_of_lt hδ) hnonneg]
        _ = ENNReal.ofReal (G.C_upper * (δ + Real.pi * r ^ 2 * ρ' ^ 2)) := by
            rw [← ENNReal.ofReal_mul (le_of_lt hCu)]
    have h2 : G.C_upper * (δ + Real.pi * r ^ 2 * ρ' ^ 2) ≤ δ₀ := by
      have hCuδ : G.C_upper * δ = δ₀ / 2 := by
        dsimp only [δ]
        field_simp [ne_of_gt hCu]
        ring
      have hr_sq : r ^ 2 ≤ 1 := by
        have : r * r ≤ 1 * 1 := mul_le_mul hr1 hr1 hr0 zero_le_one
        linarith [sq r]
      have hρ_sq : ρ ^ 2 ≤ 1 := by
        have : ρ * ρ ≤ 1 * 1 := mul_le_mul hρ1 hρ1 (le_of_lt hρ) zero_le_one
        linarith [sq ρ]
      have hρ'_sq : ρ' ^ 2 ≤ α ^ 2 := by
        dsimp only [ρ']
        rw [mul_pow]
        exact mul_le_of_le_one_right (sq_nonneg α) hρ_sq
      have hprod : r ^ 2 * ρ' ^ 2 ≤ α ^ 2 := by
        calc r ^ 2 * ρ' ^ 2 ≤ 1 * ρ' ^ 2 := mul_le_mul_of_nonneg_right hr_sq (sq_nonneg ρ')
          _ = ρ' ^ 2 := one_mul _
          _ ≤ α ^ 2 := hρ'_sq
      have hterm : G.C_upper * (Real.pi * r ^ 2 * ρ' ^ 2) ≤ δ₀ / 2 := by
        have h3 : G.C_upper * (Real.pi * r ^ 2 * ρ' ^ 2) ≤ G.C_upper * (Real.pi * α ^ 2) := by
          have hCuPi : 0 ≤ G.C_upper * Real.pi := by positivity
          calc G.C_upper * (Real.pi * r ^ 2 * ρ' ^ 2)
              = (G.C_upper * Real.pi) * (r ^ 2 * ρ' ^ 2) := by ring
            _ ≤ (G.C_upper * Real.pi) * α ^ 2 := mul_le_mul_of_nonneg_left hprod hCuPi
            _ = G.C_upper * (Real.pi * α ^ 2) := by ring
        linarith
      calc G.C_upper * (δ + Real.pi * r ^ 2 * ρ' ^ 2)
          = G.C_upper * δ + G.C_upper * (Real.pi * r ^ 2 * ρ' ^ 2) := by ring
        _ ≤ δ₀ / 2 + δ₀ / 2 := by linarith
        _ = δ₀ := by ring
    exact le_trans (le_trans hEn_big_le h1) (ENNReal.ofReal_le_ofReal h2)
  have hmv_z :
      GW.energyDensity G.J_big U z ≤
        C₀ * (GW.localEnergy G.J_big U (Metric.ball z ρ')).toReal / ρ' ^ 2 :=
    hmv U z ρ' hρ'_pos hhol' hEn_big_le_δ₀
  have hE_ne_top : rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hEn_toReal :
      (GW.localEnergy G.J_big U (Metric.ball z ρ')).toReal ≤
        G.C_upper *
          ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal +
            Real.pi * r ^ 2 * ρ' ^ 2) := by
    have hrhs_ne_top :
        ENNReal.ofReal G.C_upper *
          (rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ) +
            ENNReal.ofReal (Real.pi * r ^ 2 * ρ' ^ 2)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hE_ne_top, ENNReal.ofReal_ne_top⟩)
    have hmono := ENNReal.toReal_mono hrhs_ne_top hEn_big_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hCu),
      ENNReal.toReal_add hE_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at hmono
    exact hmono
  have hlow :
      rescaledFloerDensity σ ℓ t₀ r u z ≤
        G.C_lower * (GW.energyDensity G.J_big U z + r ^ 2) :=
    G.density_lower ℓ t₀ r u (Metric.ball z ρ) Metric.isOpen_ball hℓ hF z (Metric.mem_ball_self hρ)
  have hmv_bound :
      GW.energyDensity G.J_big U z ≤
        (C₀ * G.C_upper / α ^ 2) *
            ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2) +
          (C₀ * G.C_upper * Real.pi) * r ^ 2 := by
    have h1 :
        C₀ * (GW.localEnergy G.J_big U (Metric.ball z ρ')).toReal / ρ' ^ 2 ≤
          C₀ * (G.C_upper *
            ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal +
              Real.pi * r ^ 2 * ρ' ^ 2)) / ρ' ^ 2 := by
      gcongr
    have h2 :
        C₀ * (G.C_upper *
          ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal +
            Real.pi * r ^ 2 * ρ' ^ 2)) / ρ' ^ 2 =
          (C₀ * G.C_upper / α ^ 2) *
              ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2) +
            (C₀ * G.C_upper * Real.pi) * r ^ 2 := by
      dsimp only [ρ']
      field_simp [ne_of_gt hα_pos, ne_of_gt hρ]
      ring
    linarith
  have hE_div_nonneg :
      0 ≤ (rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2 := by
    positivity
  have hM1 : C₀ * G.C_upper / α ^ 2 ≤ max (C₀ * G.C_upper / α ^ 2) (C₀ * G.C_upper * Real.pi + 1) :=
    le_max_left _ _
  have hM2 : C₀ * G.C_upper * Real.pi + 1 ≤ max (C₀ * G.C_upper / α ^ 2) (C₀ * G.C_upper * Real.pi + 1) :=
    le_max_right _ _
  have hstep :
      GW.energyDensity G.J_big U z + r ^ 2 ≤
        max (C₀ * G.C_upper / α ^ 2) (C₀ * G.C_upper * Real.pi + 1) *
          ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2 + r ^ 2) := by
    have ht1 :
        (C₀ * G.C_upper / α ^ 2) *
            ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2) ≤
          max (C₀ * G.C_upper / α ^ 2) (C₀ * G.C_upper * Real.pi + 1) *
            ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2) :=
      mul_le_mul_of_nonneg_right hM1 hE_div_nonneg
    have ht2 :
        (C₀ * G.C_upper * Real.pi + 1) * r ^ 2 ≤
          max (C₀ * G.C_upper / α ^ 2) (C₀ * G.C_upper * Real.pi + 1) * r ^ 2 :=
      mul_le_mul_of_nonneg_right hM2 (sq_nonneg r)
    linarith
  calc rescaledFloerDensity σ ℓ t₀ r u z
      ≤ G.C_lower * (GW.energyDensity G.J_big U z + r ^ 2) := hlow
    _ ≤ G.C_lower * (max (C₀ * G.C_upper / α ^ 2) (C₀ * G.C_upper * Real.pi + 1) *
          ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2 + r ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (le_of_lt hCl)
    _ = C * ((rescaledFloerEnergy σ ℓ t₀ r u (Metric.ball z ρ)).toReal / ρ ^ 2 + r ^ 2) := by
        dsimp only [C]
        ring

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalMeanValue.Basic
end
