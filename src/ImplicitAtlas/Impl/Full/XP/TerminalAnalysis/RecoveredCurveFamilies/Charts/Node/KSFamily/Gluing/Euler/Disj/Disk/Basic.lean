import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic
import ImplicitAtlas.Impl.Homology.AnnulusDisc.Basic

/-!
# Homology ranks of an open disc

An open disc in `ℂ` is path connected, so `H₀` has rank one (Hatcher, Proposition 2.7), and it
is contractible, so `H₁` and `H₂` vanish.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Disk

open ImplicitAtlas.Impl.Homology

/-- The rational homology of an open disc: rank one in degree zero and zero in degrees one and
two. -/
theorem disc_ranks (r : ℝ) (hr : 0 < r) :
    (FiniteDimensional ℚ (VFC.HQ 0 (Metric.ball (0 : ℂ) r)) ∧
      Module.finrank ℚ (VFC.HQ 0 (Metric.ball (0 : ℂ) r)) = 1) ∧
    (FiniteDimensional ℚ (VFC.HQ 1 (Metric.ball (0 : ℂ) r)) ∧
      Module.finrank ℚ (VFC.HQ 1 (Metric.ball (0 : ℂ) r)) = 0) ∧
    (FiniteDimensional ℚ (VFC.HQ 2 (Metric.ball (0 : ℂ) r)) ∧
      Module.finrank ℚ (VFC.HQ 2 (Metric.ball (0 : ℂ) r)) = 0) := by
  have : PathConnectedSpace (Metric.ball (0 : ℂ) r) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_ball (0 : ℂ) r).isPathConnected ⟨0, Metric.mem_ball_self hr⟩)
  obtain ⟨h1, h2⟩ := AnnulusDisc.annulus_disc.2 r hr
  exact ⟨MayerVietoris.pathConnected_H0,
    ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩,
    ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj.Disk
