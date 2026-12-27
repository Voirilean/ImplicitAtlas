import ImplicitAtlas.Specs.Full.GW.GromovLocalFacts

/-!
# Pointwise decay of the energy density on small-energy annuli

McDuff–Salamon, proof of Lemma 4.7.3: the decay of the energy of small-energy annuli combined
with the mean value inequality on discs of radius `‖z‖ / 2`.  The punctured-disc form is the
estimate behind removal of singularities (Theorem 4.1.2).
-/

noncomputable section
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Neck

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M}

theorem holomorphicOn_mono {u : ℂ → X} {U V : Set ℂ} (h : HolomorphicOn J u U) (hVU : V ⊆ U) :
    HolomorphicOn J u V :=
  ⟨h.1.mono hVU, fun w hw => h.2 w (hVU hw)⟩

theorem localEnergy_mono {u : ℂ → X} {U V : Set ℂ} (hVU : V ⊆ U) :
    localEnergy J u V ≤ localEnergy J u U :=
  MeasureTheory.lintegral_mono_set hVU

/-- On an annulus of small energy the energy density decays exponentially in the logarithmic
distance `s` to the two ends. -/
theorem density_decay (hI : GromovInteriorFacts J) (hD : GromovAnnulusDecay J) :
    ∃ δ K μ : ℝ, 0 < δ ∧ 0 < K ∧ 0 < μ ∧ ∀ (u : ℂ → X) (r R s : ℝ), 0 < r → Real.log 2 ≤ s →
      HolomorphicOn J u {z | r < ‖z‖ ∧ ‖z‖ < R} →
      localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} ≤ ENNReal.ofReal δ →
      ∀ z : ℂ, Real.exp s * r ≤ ‖z‖ → ‖z‖ ≤ Real.exp (-s) * R →
        energyDensity J u z ≤
          K * (localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R}).toReal * Real.exp (-(μ * s)) /
            ‖z‖ ^ 2 := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hmv⟩ := hI.meanValue
  obtain ⟨δ₂, C₂, μ, hδ₂, hC₂, hμ, hdec⟩ := hD
  refine ⟨min δ₁ δ₂, 4 * C₁ * C₂ * Real.exp (μ * Real.log 2), μ, lt_min hδ₁ hδ₂, by positivity,
    hμ, fun u r R s hr hs hu hE z hz1 hz2 => ?_⟩
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hr) hz1
  have hR : 0 < R := pos_of_mul_pos_right (lt_of_lt_of_le hz0 hz2) (Real.exp_pos _).le
  have hσ : 0 ≤ s - Real.log 2 := by linarith
  have h2 : Real.exp (s - Real.log 2) = Real.exp s / 2 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h3 : Real.exp (-(s - Real.log 2)) = 2 * Real.exp (-s) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg,
      div_eq_mul_inv]
  have hinner : Metric.ball z (‖z‖ / 2) ⊆
      {w : ℂ | Real.exp (s - Real.log 2) * r < ‖w‖ ∧
        ‖w‖ < Real.exp (-(s - Real.log 2)) * R} := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h4 : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le z w
    have h5 : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
    constructor
    · calc Real.exp (s - Real.log 2) * r = Real.exp s * r / 2 := by rw [h2]; ring
        _ ≤ ‖z‖ / 2 := by linarith
        _ < ‖w‖ := by linarith
    · calc ‖w‖ < 2 * ‖z‖ := by linarith
        _ ≤ 2 * (Real.exp (-s) * R) := by linarith
        _ = Real.exp (-(s - Real.log 2)) * R := by rw [h3]; ring
  have hsub : {w : ℂ | Real.exp (s - Real.log 2) * r < ‖w‖ ∧
      ‖w‖ < Real.exp (-(s - Real.log 2)) * R} ⊆ {w : ℂ | r < ‖w‖ ∧ ‖w‖ < R} := by
    intro w hw
    constructor
    · exact lt_of_le_of_lt (le_mul_of_one_le_left hr.le (Real.one_le_exp hσ)) hw.1
    · exact lt_of_lt_of_le hw.2
        (mul_le_of_le_one_left hR.le (Real.exp_le_one_iff.2 (neg_nonpos.2 hσ)))
  have hfin : localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hball1 : localEnergy J u (Metric.ball z (‖z‖ / 2)) ≤ ENNReal.ofReal δ₁ :=
    (localEnergy_mono (hinner.trans hsub)).trans
      (hE.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  have hball2 : localEnergy J u (Metric.ball z (‖z‖ / 2)) ≤
      ENNReal.ofReal (C₂ * Real.exp (-(μ * (s - Real.log 2)))) *
        localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R} :=
    (localEnergy_mono hinner).trans
      (hdec u r R (s - Real.log 2) hr hσ hu
        (hE.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
  have hEb : (localEnergy J u (Metric.ball z (‖z‖ / 2))).toReal ≤
      C₂ * (Real.exp (μ * Real.log 2) * Real.exp (-(μ * s))) *
        (localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R}).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hball2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    have he : Real.exp (-(μ * (s - Real.log 2))) =
        Real.exp (μ * Real.log 2) * Real.exp (-(μ * s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [he] at h
  have hm := hmv u z (‖z‖ / 2) (by positivity)
    (holomorphicOn_mono hu (hinner.trans hsub)) hball1
  calc energyDensity J u z
      ≤ C₁ * (localEnergy J u (Metric.ball z (‖z‖ / 2))).toReal / (‖z‖ / 2) ^ 2 := hm
    _ ≤ C₁ * (C₂ * (Real.exp (μ * Real.log 2) * Real.exp (-(μ * s))) *
          (localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R}).toReal) / (‖z‖ / 2) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEb hC₁.le) (by positivity)
    _ = 4 * C₁ * C₂ * Real.exp (μ * Real.log 2) *
          (localEnergy J u {z | r < ‖z‖ ∧ ‖z‖ < R}).toReal * Real.exp (-(μ * s)) / ‖z‖ ^ 2 := by
        field_simp
        ring

/-- On a punctured disc of small energy the energy density is bounded by a multiple of
`(‖z‖ / ρ) ^ μ / ‖z‖ ^ 2`. -/
theorem punctured_density_decay (hI : GromovInteriorFacts J) (hD : GromovAnnulusDecay J) :
    ∃ δ K μ : ℝ, 0 < δ ∧ 0 < K ∧ 0 < μ ∧ ∀ (u : ℂ → X) (ρ : ℝ),
      HolomorphicOn J u (Metric.ball 0 ρ \ {0}) →
      localEnergy J u (Metric.ball 0 ρ \ {0}) ≤ ENNReal.ofReal δ →
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ / 2 →
        energyDensity J u z ≤
          K * (localEnergy J u (Metric.ball 0 ρ \ {0})).toReal * (‖z‖ / ρ) ^ μ / ‖z‖ ^ 2 := by
  obtain ⟨δ, K, μ, hδ, hK, hμ, h⟩ := density_decay hI hD
  refine ⟨δ, K, μ, hδ, hK, hμ, fun u ρ hu hE z hz hzρ => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hρ : 0 < ρ := by linarith
  have hq : 0 < ρ / ‖z‖ := div_pos hρ hz0
  have hs : Real.log 2 ≤ Real.log (ρ / ‖z‖) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hz0]
    linarith
  have hsub : {w : ℂ | ‖z‖ ^ 2 / ρ < ‖w‖ ∧ ‖w‖ < ρ} ⊆ Metric.ball 0 ρ \ {0} := by
    intro w hw
    refine ⟨mem_ball_zero_iff.2 hw.2, fun h0 => ?_⟩
    have h1 : (0 : ℝ) < ‖w‖ := lt_of_le_of_lt (by positivity) hw.1
    rw [Set.mem_singleton_iff.1 h0, norm_zero] at h1
    exact lt_irrefl _ h1
  have he1 : Real.exp (Real.log (ρ / ‖z‖)) * (‖z‖ ^ 2 / ρ) = ‖z‖ := by
    rw [Real.exp_log hq, div_mul_div_comm, div_eq_iff (mul_ne_zero hz0.ne' hρ.ne')]
    ring
  have he2 : Real.exp (-Real.log (ρ / ‖z‖)) * ρ = ‖z‖ := by
    rw [Real.exp_neg, Real.exp_log hq, inv_div, div_mul_cancel₀ _ hρ.ne']
  have hA := (localEnergy_mono (J := J) (u := u) hsub).trans hE
  have hmain := h u (‖z‖ ^ 2 / ρ) ρ (Real.log (ρ / ‖z‖)) (by positivity) hs
    (holomorphicOn_mono hu hsub) hA z he1.le he2.ge
  have he3 : Real.exp (-(μ * Real.log (ρ / ‖z‖))) = (‖z‖ / ρ) ^ μ := by
    rw [Real.rpow_def_of_pos (div_pos hz0 hρ)]
    congr 1
    rw [show ‖z‖ / ρ = (ρ / ‖z‖)⁻¹ by rw [inv_div], Real.log_inv]
    ring
  rw [he3] at hmain
  refine hmain.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK.le) (by positivity))
    (by positivity))
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE) (localEnergy_mono hsub)

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Neck
end
