import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic
import ImplicitAtlas.Impl.Homology.AnnulusDisc.Basic

/-!
# Homology ranks of a single annulus

`H₀` comes from path connectedness: the annulus is the image of a vertical strip under `exp`.
`H₁` and `H₂` are the annulus computation of the main line (Hatcher §2.2).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Ann

theorem isPathConnected_annulus (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    IsPathConnected {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b} := by
  have hb : 0 < b := ha.trans hab
  have hstrip : Convex ℝ (Complex.reLm ⁻¹' Set.Ioo (Real.log a) (Real.log b)) :=
    (convex_Ioo _ _).linear_preimage Complex.reLm
  have hne : (Complex.reLm ⁻¹' Set.Ioo (Real.log a) (Real.log b)).Nonempty := by
    obtain ⟨t, ht⟩ := Set.nonempty_Ioo.2 (Real.log_lt_log ha hab)
    exact ⟨(t : ℂ), ht⟩
  have himg : Complex.exp '' (Complex.reLm ⁻¹' Set.Ioo (Real.log a) (Real.log b)) =
      {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have e : ‖Complex.exp z‖ = Real.exp z.re := Complex.abs_exp z
      refine ⟨?_, ?_⟩
      · rw [e]
        exact (Real.log_lt_iff_lt_exp ha).1 hz.1
      · rw [e]
        exact (Real.lt_log_iff_exp_lt hb).1 hz.2
    · intro hw
      have hw0 : w ≠ 0 := norm_pos_iff.1 (ha.trans hw.1)
      have e : (Complex.log w).re = Real.log ‖w‖ := Complex.log_re w
      refine ⟨Complex.log w, ⟨?_, ?_⟩, Complex.exp_log hw0⟩
      · change Real.log a < (Complex.log w).re
        rw [e]
        exact Real.log_lt_log ha hw.1
      · change (Complex.log w).re < Real.log b
        rw [e]
        exact Real.log_lt_log (ha.trans hw.1) hw.2
  rw [← himg]
  exact (hstrip.isPathConnected hne).image Complex.continuous_exp

/-- The homology ranks of an open annulus are `1, 1, 0` in degrees `0, 1, 2`. -/
theorem annulus_ranks (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    (FiniteDimensional ℚ (VFC.HQ 0 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) ∧
      Module.finrank ℚ (VFC.HQ 0 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) = 1) ∧
    (FiniteDimensional ℚ (VFC.HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) ∧
      Module.finrank ℚ (VFC.HQ 1 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) = 1) ∧
    (FiniteDimensional ℚ (VFC.HQ 2 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) ∧
      Module.finrank ℚ (VFC.HQ 2 {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b}) = 0) := by
  have : PathConnectedSpace {x : ℂ | a < ‖x‖ ∧ ‖x‖ < b} :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_annulus a b ha hab)
  obtain ⟨h1, h1r, h2⟩ := ImplicitAtlas.Impl.Homology.AnnulusDisc.annulus_disc.1 a b ha hab
  refine ⟨ImplicitAtlas.Impl.Homology.MayerVietoris.pathConnected_H0, ⟨h1, h1r⟩,
    inferInstance, ?_⟩
  exact Module.finrank_zero_of_subsingleton

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Ann

end
