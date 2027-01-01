import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Basic

/-!
# Reduction of `UniformNeckDiff` (Pardon B.8.2)

Combines the three independent flat children (`UniformNeckDiffExist`, `UniformNeckDiffLip`,
`UniformNeckDiffRem`) by taking the minimum uniform radius `R = min R₁ (min R₂ R₃)`, maximum
constant `C = max C₂ C₃`, and intersecting the three `𝓝 0` parameter neighborhoods.
-/

noncomputable section

open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff
open ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Basic

theorem proved : UniformNeckDiff := by
  intro I g w hg hw
  obtain ⟨R₁, hR₁, hp₁⟩ := Exist.Basic.proved I g w hg hw
  obtain ⟨R₂, C₂, hR₂, hC₂, hp₂⟩ := Lip.Basic.proved I g w hg hw
  obtain ⟨R₃, C₃, hR₃, hC₃, hp₃⟩ := Rem.Basic.proved I g w hg hw
  refine ⟨min R₁ (min R₂ R₃), max C₂ C₃,
    lt_min hR₁ (lt_min hR₂ hR₃), lt_of_lt_of_le hC₂ (le_max_left C₂ C₃), ?_⟩
  filter_upwards [hp₁, hp₂, hp₃] with p h1 h2 h3
  intro ξ hξ
  have hξ₁ : ‖ξ‖ ≤ R₁ := le_trans hξ (min_le_left _ _)
  have hξ₂ : ‖ξ‖ ≤ R₂ := le_trans hξ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hξ₃ : ‖ξ‖ ≤ R₃ := le_trans hξ (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨h1 ξ hξ₁, ?_, ?_⟩
  · intro ζ
    obtain ⟨b, hb, hsum⟩ := h2 ξ hξ₂ ζ
    refine ⟨b, hb, le_trans hsum ?_⟩
    have hnn : 0 ≤ ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hC : C₂ ≤ max C₂ C₃ := le_max_left _ _
    calc C₂ * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 = C₂ * (‖ξ‖ ^ 2 * ‖ζ‖ ^ 2) := by ring
      _ ≤ max C₂ C₃ * (‖ξ‖ ^ 2 * ‖ζ‖ ^ 2) := mul_le_mul_of_nonneg_right hC hnn
      _ = max C₂ C₃ * ‖ξ‖ ^ 2 * ‖ζ‖ ^ 2 := by ring
  · intro h hh
    have hh₃ : ‖h‖ ≤ R₃ := le_trans hh (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨b, hb, hsum⟩ := h3 ξ hξ₃ h hh₃
    refine ⟨b, hb, le_trans hsum ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Basic
