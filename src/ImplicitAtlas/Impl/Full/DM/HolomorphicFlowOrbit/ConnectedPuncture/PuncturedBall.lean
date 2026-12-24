import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.ContMDiff.Basic

open Set Metric Complex

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.ConnectedPuncture.PuncturedBall

theorem punctured_ball_isConnected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r \ {c}) := by
  let polar : ℝ × ℝ → ℂ := fun p => c + (p.1 : ℂ) * exp ((p.2 : ℂ) * I)
  have himage : ball c r \ {c} = polar '' (Ioo 0 r ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨hw, hcenter⟩
      rw [mem_ball, dist_eq_norm] at hw
      have hne : w - c ≠ 0 := sub_ne_zero.mpr (by simpa using hcenter)
      refine ⟨(‖w - c‖, arg (w - c)), ⟨⟨norm_pos_iff.mpr hne, hw⟩, mem_univ _⟩, ?_⟩
      change c + (‖w - c‖ : ℂ) * exp ((arg (w - c) : ℂ) * I) = w
      rw [Complex.norm_eq_abs, abs_mul_exp_arg_mul_I]
      ring
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
      have hnorm : ‖polar (ρ, θ) - c‖ = ρ := by
        change ‖c + (ρ : ℂ) * exp ((θ : ℂ) * I) - c‖ = ρ
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le,
          Complex.norm_eq_abs, abs_exp_ofReal_mul_I, mul_one]
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, hnorm]
        exact hρ.2
      · intro he
        have heq : polar (ρ, θ) = c := mem_singleton_iff.mp he
        rw [heq, sub_self, norm_zero] at hnorm
        exact hρ.1.ne hnorm
  rw [himage]
  have hcont : Continuous polar := by
    dsimp [polar]
    fun_prop
  exact ⟨⟨polar (r / 2, 0),
    ⟨(r / 2, 0), ⟨⟨half_pos hr, half_lt_self hr⟩, mem_univ _⟩, rfl⟩⟩,
    (isPreconnected_Ioo.prod isPreconnected_univ).image _ hcont.continuousOn⟩

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.ConnectedPuncture.PuncturedBall
