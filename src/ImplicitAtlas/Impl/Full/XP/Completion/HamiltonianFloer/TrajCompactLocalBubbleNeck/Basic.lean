import ImplicitAtlas.Specs.Full.HF.TrajCompactLocalSplit
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Bubble-neck oscillation bound for rescaled Floer maps (`XT3_HF_TRAJ_COMPACT_LOCAL_BUBBLE_NECK`)

Pardon, arXiv:1309.2370v6, Appendix B.11; McDuff–Salamon (2nd ed.), Lemma 4.7.3.

Given a Gromov graph-trick closed symplectic target `G : RescaledGraphTarget σ`, we lift any
rescaled Floer map `u` on an annulus `{z | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂}` to the `G.J_big`-holomorphic
map `G.lift ℓ t₀ r u`. Since `volume {z | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} ≤ 4 * ρ₂ ^ 2`, the pointwise
upper bound `energyDensity ≤ C_upper * (rescaledFloerDensity + r ^ 2)` integrates to
`C_upper * rescaledFloerEnergy + 4 * C_upper * (r * ρ₂) ^ 2`. Choosing `δ = δ_big / (2 * C_upper)`
and `r₀ = √(δ_big / (8 * C_upper))` makes the lifted energy `≤ δ_big` whenever
`rescaledFloerEnergy ≤ δ` and `r * ρ₂ ≤ r₀`, so `GW.LocalFacts.neck` on `(G.M_big, G.J_big)`
applied to `(Prod.map G.projX G.projX) ⁻¹' N` yields `(u z, u w) ∈ N`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBubbleNeck.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLocalSplit

private lemma volume_annulus_le_four_sq {ρ₁ ρ₂ : ℝ} (hρ₂ : 0 ≤ ρ₂) :
    volume ({z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂}) ≤ ENNReal.ofReal (4 * ρ₂ ^ 2) := by
  have hsub : {z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂} ⊆ Metric.ball (0 : ℂ) ρ₂ := by
    intro z hz
    simpa [Metric.mem_ball, dist_zero_right] using hz.2
  have hball : volume (Metric.ball (0 : ℂ) ρ₂) = ENNReal.ofReal (ρ₂ ^ 2 * Real.pi) := by
    rw [Complex.volume_ball, ENNReal.ofReal_mul (sq_nonneg ρ₂), ENNReal.ofReal_pow hρ₂]
    congr 1
    exact (ENNReal.ofReal_coe_nnreal (p := NNReal.pi)).symm
  calc
    volume ({z : ℂ | ρ₁ < ‖z‖ ∧ ‖z‖ < ρ₂})
        ≤ volume (Metric.ball (0 : ℂ) ρ₂) := measure_mono hsub
    _ = ENNReal.ofReal (ρ₂ ^ 2 * Real.pi) := hball
    _ ≤ ENNReal.ofReal (4 * ρ₂ ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith [Real.pi_lt_four, sq_nonneg ρ₂]

/-- Proof of `TrajCompactLocalBubbleNeckStep` (`XT3_HF_TRAJ_COMPACT_LOCAL_BUBBLE_NECK`). -/
theorem proved : TrajCompactLocalBubbleNeckStep := by
  intro E _ _ _ X _ _ M n σ G
  letI := G.instNormedAddCommGroup
  letI := G.instNormedSpace
  letI := G.instTopologicalSpace
  letI := G.instChartedSpace
  have hLF : GW.LocalFacts G.J_big :=
    ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic.proved G.M_big G.J_big
  obtain ⟨δ_big, hδ_big, hneck⟩ := hLF.neck
  have hC : 0 < G.C_upper := G.C_upper_pos
  refine ⟨δ_big / (2 * G.C_upper), by positivity, ?_⟩
  intro N hN_open hN_diag
  let N_big : Set (G.X_big × G.X_big) := (Prod.map G.projX G.projX) ⁻¹' N
  have hN_big_open : IsOpen N_big :=
    hN_open.preimage (G.projX_continuous.prodMap G.projX_continuous)
  have hN_big_diag : Set.diagonal G.X_big ⊆ N_big := by
    intro p hp
    have heq : p.1 = p.2 := hp
    show (G.projX p.1, G.projX p.2) ∈ N
    rw [heq]
    exact hN_diag rfl
  obtain ⟨T, hT, hT_spec⟩ := hneck N_big hN_big_open hN_big_diag
  let r₀ : ℝ := Real.sqrt (δ_big / (8 * G.C_upper))
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr₀_sq : r₀ ^ 2 = δ_big / (8 * G.C_upper) :=
    Real.sq_sqrt (by positivity)
  refine ⟨T, r₀, hT, hr₀_pos, ?_⟩
  intro ℓ t₀ r hℓ _hr u ρ₁ ρ₂ hρ₁ hrρ₂ hFl hEn z w hz1 hz2 hw1 hw2
  have hρ₂_pos : 0 < ρ₂ := by
    have h1 : 0 < Real.exp T * ρ₁ := mul_pos (Real.exp_pos T) hρ₁
    have h2 : 0 < Real.exp (-T) * ρ₂ := lt_trans (lt_trans h1 hz1) hz2
    exact (mul_pos_iff_of_pos_left (Real.exp_pos (-T))).mp h2
  let A : Set ℂ := {q : ℂ | ρ₁ < ‖q‖ ∧ ‖q‖ < ρ₂}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  let U : ℂ → G.X_big := G.lift ℓ t₀ r u
  have hU_holo : GW.HolomorphicOn G.J_big U A :=
    G.lift_holomorphic ℓ t₀ r u A hA_open hℓ hFl
  have hU_dens : ∀ q ∈ A,
      GW.energyDensity G.J_big U q ≤
        G.C_upper * (rescaledFloerDensity σ ℓ t₀ r u q + r ^ 2) :=
    G.density_upper ℓ t₀ r u A hA_open hℓ hFl
  have hU_en : GW.localEnergy G.J_big U A ≤ ENNReal.ofReal δ_big := by
    have hmono :
        GW.localEnergy G.J_big U A ≤
          ∫⁻ q in A,
            (ENNReal.ofReal G.C_upper * ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u q) +
              ENNReal.ofReal (G.C_upper * r ^ 2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA_open.measurableSet] with q hq
      have h1 : GW.energyDensity G.J_big U q ≤
          G.C_upper * rescaledFloerDensity σ ℓ t₀ r u q + G.C_upper * r ^ 2 := by
        linarith [hU_dens q hq]
      calc
        ENNReal.ofReal (GW.energyDensity G.J_big U q)
            ≤ ENNReal.ofReal (G.C_upper * rescaledFloerDensity σ ℓ t₀ r u q + G.C_upper * r ^ 2) :=
          ENNReal.ofReal_le_ofReal h1
        _ ≤ ENNReal.ofReal (G.C_upper * rescaledFloerDensity σ ℓ t₀ r u q) +
              ENNReal.ofReal (G.C_upper * r ^ 2) :=
          ENNReal.ofReal_add_le
        _ = ENNReal.ofReal G.C_upper * ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u q) +
              ENNReal.ofReal (G.C_upper * r ^ 2) := by
          rw [ENNReal.ofReal_mul (le_of_lt hC)]
    have hsplit :
        (∫⁻ q in A,
            (ENNReal.ofReal G.C_upper * ENNReal.ofReal (rescaledFloerDensity σ ℓ t₀ r u q) +
              ENNReal.ofReal (G.C_upper * r ^ 2))) =
          ENNReal.ofReal G.C_upper * rescaledFloerEnergy σ ℓ t₀ r u A +
            ENNReal.ofReal (G.C_upper * r ^ 2) * volume A := by
      rw [lintegral_add_right' _ aemeasurable_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        setLIntegral_const]
      rfl
    have hterm1 :
        ENNReal.ofReal G.C_upper * rescaledFloerEnergy σ ℓ t₀ r u A ≤
          ENNReal.ofReal (δ_big / 2) := by
      calc
        ENNReal.ofReal G.C_upper * rescaledFloerEnergy σ ℓ t₀ r u A
            ≤ ENNReal.ofReal G.C_upper * ENNReal.ofReal (δ_big / (2 * G.C_upper)) :=
          mul_le_mul_left' hEn _
        _ = ENNReal.ofReal (G.C_upper * (δ_big / (2 * G.C_upper))) :=
          (ENNReal.ofReal_mul (le_of_lt hC)).symm
        _ = ENNReal.ofReal (δ_big / 2) := by
          congr 1
          field_simp [ne_of_gt hC]
          ring
    have hterm2 :
        ENNReal.ofReal (G.C_upper * r ^ 2) * volume A ≤
          ENNReal.ofReal (δ_big / 2) := by
      have hvol : volume A ≤ ENNReal.ofReal (4 * ρ₂ ^ 2) :=
        volume_annulus_le_four_sq (le_of_lt hρ₂_pos)
      have hsq : (r * ρ₂) ^ 2 ≤ r₀ ^ 2 := by
        have hnn : 0 ≤ r * ρ₂ := mul_nonneg hℓ.1 (le_of_lt hρ₂_pos)
        nlinarith [hrρ₂, hr₀_pos]
      have hreal : G.C_upper * r ^ 2 * (4 * ρ₂ ^ 2) ≤ δ_big / 2 := by
        have hmul : 4 * G.C_upper * (r * ρ₂) ^ 2 ≤ 4 * G.C_upper * r₀ ^ 2 := by
          nlinarith [hC, hsq]
        have heq : 4 * G.C_upper * r₀ ^ 2 = δ_big / 2 := by
          rw [hr₀_sq]
          field_simp [ne_of_gt hC]
          ring
        linarith
      calc
        ENNReal.ofReal (G.C_upper * r ^ 2) * volume A
            ≤ ENNReal.ofReal (G.C_upper * r ^ 2) * ENNReal.ofReal (4 * ρ₂ ^ 2) :=
          mul_le_mul_left' hvol _
        _ = ENNReal.ofReal (G.C_upper * r ^ 2 * (4 * ρ₂ ^ 2)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (δ_big / 2) :=
          ENNReal.ofReal_le_ofReal hreal
    calc
      GW.localEnergy G.J_big U A
          ≤ ENNReal.ofReal G.C_upper * rescaledFloerEnergy σ ℓ t₀ r u A +
              ENNReal.ofReal (G.C_upper * r ^ 2) * volume A := by
        rw [← hsplit]
        exact hmono
      _ ≤ ENNReal.ofReal (δ_big / 2) + ENNReal.ofReal (δ_big / 2) :=
        add_le_add hterm1 hterm2
      _ = ENNReal.ofReal (δ_big / 2 + δ_big / 2) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal δ_big := by
        congr 1
        ring
  have hmem : (U z, U w) ∈ N_big :=
    hT_spec U ρ₁ ρ₂ hρ₁ hU_holo hU_en z w hz1 hz2 hw1 hw2
  change (G.projX (U z), G.projX (U w)) ∈ N at hmem
  simpa [U, G.projX_lift] using hmem

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalBubbleNeck.Basic
end
