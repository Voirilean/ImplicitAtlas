import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Cauchy `C⁰ → C²` Derivative Bounds for Holomorphic Functions on Discs

Proves that uniform `C⁰` bounds on `ball 0 R₁` for a complex-differentiable function `f : ℂ → ℂ`
imply explicit uniform `C¹` and `C²` bounds (`deriv f` and `deriv (deriv f)`) on any smaller
closed disc `closedBall 0 R₂` (`R₂ < R₁`).
-/

noncomputable section
open Set Filter Metric
open scoped Topology Classical Real

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.CauchyBounds

/-- Cauchy estimate for the first complex derivative at the center of a closed disc. -/
lemma norm_deriv_le_of_norm_le {f : ℂ → ℂ} {c : ℂ} {r M : ℝ}
    (hr : 0 < r) (_hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (closedBall c r))
    (hbound : ∀ w ∈ sphere c r, ‖f w‖ ≤ M) :
    ‖deriv f c‖ ≤ M / r := by
  let r₀ : NNReal := ⟨r, le_of_lt hr⟩
  have hr₀ : (0 : NNReal) < r₀ := hr
  have hdiff : DiffContOnCl ℂ f (ball c (r₀ : ℝ)) :=
    ⟨hf.mono ball_subset_closedBall, hf.continuousOn.mono closure_ball_subset_closedBall⟩
  have hp := hdiff.hasFPowerSeriesOnBall hr₀
  have hderiv : deriv f c = cauchyPowerSeries f c r₀ 1 (fun _ => 1) := by
    have h1 := hp.hasFPowerSeriesAt.hasFDerivAt.hasDerivAt.deriv
    simpa [continuousMultilinearCurryFin1_apply, Fin.snoc] using h1
  rw [hderiv, cauchyPowerSeries_apply]
  simp only [Finset.prod_const_one, smul_eq_mul, mul_one, pow_one, one_div]
  have hr₀_eq : (r₀ : ℝ) = r := rfl
  rw [hr₀_eq]
  have hnorm_int : ‖∮ w in C(c, r), (w - c)⁻¹ * ((w - c)⁻¹ * f w)‖ ≤
      2 * Real.pi * r * (r⁻¹ * (r⁻¹ * M)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hr) ?_
    intro w hw
    have hwc : ‖w - c‖ = r := by simpa [mem_sphere_iff_norm] using hw
    rw [norm_mul, norm_mul, norm_inv, hwc]
    gcongr
    exact hbound w hw
  have hpi : 0 < 2 * Real.pi := by positivity
  calc ‖(2 * ↑Real.pi * Complex.I)⁻¹ * ∮ w in C(c, r), (w - c)⁻¹ * ((w - c)⁻¹ * f w)‖
      = (2 * Real.pi)⁻¹ * ‖∮ w in C(c, r), (w - c)⁻¹ * ((w - c)⁻¹ * f w)‖ := by
        rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I, mul_one]
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (r⁻¹ * (r⁻¹ * M))) := by gcongr
    _ = M / r := by field_simp [ne_of_gt hr, ne_of_gt hpi]; ring

/-- Uniform `C⁰` bound on `ball 0 R₁` for a holomorphic function yields uniform `C¹` and `C²`
bounds on any smaller closed disc `closedBall 0 R₂` (`R₂ < R₁`). -/
lemma holomorphic_c0_to_c2 {f : ℂ → ℂ} {R₁ R₂ M : ℝ}
    (hR₂_lt : R₂ < R₁) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R₁))
    (hbound : ∀ z ∈ ball (0 : ℂ) R₁, ‖f z‖ ≤ M) :
    ∀ z ∈ closedBall (0 : ℂ) R₂,
      ‖deriv f z‖ ≤ 2 * M / (R₁ - R₂) ∧
      ‖deriv (deriv f) z‖ ≤ 16 * M / (R₁ - R₂) ^ 2 := by
  have hgap : 0 < R₁ - R₂ := sub_pos.mpr hR₂_lt
  let ρ : ℝ := (R₁ - R₂) / 2
  have hρ : 0 < ρ := half_pos hgap
  have hρ_half : 0 < ρ / 2 := half_pos hρ
  have hd1_mid : ∀ w ∈ closedBall (0 : ℂ) (R₂ + ρ / 2), ‖deriv f w‖ ≤ M / (ρ / 2) := by
    intro w hw
    have hsub : closedBall w (ρ / 2) ⊆ ball (0 : ℂ) R₁ := by
      intro u hu
      rw [mem_ball_zero_iff]
      rw [mem_closedBall, dist_eq_norm] at hu
      rw [mem_closedBall_zero_iff] at hw
      calc ‖u‖ = ‖(u - w) + w‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w‖ := norm_add_le _ _
        _ ≤ ρ / 2 + (R₂ + ρ / 2) := add_le_add hu hw
        _ < R₁ := by dsimp only [ρ]; linarith
    refine norm_deriv_le_of_norm_le hρ_half hM (hf.mono hsub) (fun u hu => ?_)
    exact hbound u (hsub (sphere_subset_closedBall hu))
  have hdf : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) R₁) :=
    (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn
  intro z hz
  have hsub1 : closedBall z ρ ⊆ ball (0 : ℂ) R₁ := by
    intro u hu
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hu
    rw [mem_closedBall_zero_iff] at hz
    calc ‖u‖ = ‖(u - z) + z‖ := by ring_nf
      _ ≤ ‖u - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ρ + R₂ := add_le_add hu hz
      _ < R₁ := by dsimp only [ρ]; linarith
  have h1 : ‖deriv f z‖ ≤ M / ρ :=
    norm_deriv_le_of_norm_le hρ hM (hf.mono hsub1)
      (fun u hu => hbound u (hsub1 (sphere_subset_closedBall hu)))
  have hsub2 : closedBall z (ρ / 2) ⊆ closedBall (0 : ℂ) (R₂ + ρ / 2) := by
    intro u hu
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hu
    rw [mem_closedBall_zero_iff] at hz
    calc ‖u‖ = ‖(u - z) + z‖ := by ring_nf
      _ ≤ ‖u - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ρ / 2 + R₂ := add_le_add hu hz
      _ = R₂ + ρ / 2 := add_comm _ _
  have hsub2_ball : closedBall z (ρ / 2) ⊆ ball (0 : ℂ) R₁ := by
    intro u hu
    have hu' := hsub2 hu
    rw [mem_closedBall_zero_iff] at hu'
    rw [mem_ball_zero_iff]
    dsimp only [ρ] at hu' ⊢
    linarith
  have h2 : ‖deriv (deriv f) z‖ ≤ (M / (ρ / 2)) / (ρ / 2) :=
    norm_deriv_le_of_norm_le hρ_half (div_nonneg hM (le_of_lt hρ_half)) (hdf.mono hsub2_ball)
      (fun u hu => hd1_mid u (hsub2 (sphere_subset_closedBall hu)))
  refine ⟨?_, ?_⟩
  · calc ‖deriv f z‖ ≤ M / ρ := h1
      _ = 2 * M / (R₁ - R₂) := by dsimp only [ρ]; field_simp [ne_of_gt hgap]; ring
  · calc ‖deriv (deriv f) z‖ ≤ (M / (ρ / 2)) / (ρ / 2) := h2
      _ = 16 * M / (R₁ - R₂) ^ 2 := by dsimp only [ρ]; field_simp [ne_of_gt hgap]; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.CauchyBounds
end
