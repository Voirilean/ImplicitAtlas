import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeckRem
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.PieceBound

/-!
# Pardon B.8.2 · Uniform Weighted Sobolev Bound for the Neck Quadratic Fréchet Remainder (`Basic`)

Assembles `ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem.UniformNeckRemSobolev` from
`neckRem_piece_uniform_bound`, combining the piece-level `HasPieceNormSq` bounds across
`b = true / false` and all nodes `j : Fin g.D.N`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff ImplicitAtlas.Full.GW.AtlasFamilyResidualNeck
open ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev
open Filter
open scoped Topology Classical BigOperators

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.Basic

/-- Main theorem for `XT3_GW_REG_FAMILY_RESIDUAL_DIFF_NECK_REM_SOBOLEV`:
uniform weighted Sobolev quadratic remainder estimate on necks and ends from `NeckRemFormula`. -/
theorem proved : UniformNeckRemSobolev := by
  intro I g w hg hw R Ψ hRem
  obtain ⟨R', C_piece, hR'_pos, hCp_pos, hev_piece⟩ := neckRem_piece_uniform_bound hg hw hRem
  rcases hRem with ⟨hR_pos, _, _, _, _, _, hev_rem⟩
  let R₀ : ℝ := min R R'
  have hR₀_pos : 0 < R₀ := lt_min hR_pos hR'_pos
  let C : ℝ := max 1 (2 * (Fintype.card (Fin g.D.N) : ℝ) * C_piece)
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨R₀, C, hR₀_pos, hC_pos, ?_⟩
  filter_upwards [hev_rem, hev_piece] with p hp_rem hp_piece
  intro ξ hξ h hh
  have hξ_R : ‖ξ‖ ≤ R := hξ.trans (min_le_left _ _)
  have hh_R : ‖h‖ ≤ R := hh.trans (min_le_left _ _)
  have hξ_R' : ‖ξ‖ ≤ R' := hξ.trans (min_le_right _ _)
  have hh_R' : ‖h‖ ≤ R' := hh.trans (min_le_right _ _)
  have hnode : ∀ j : Fin g.D.N, ∃ bj : ℝ,
      CylSq false (g.D.k - 1) g.D.δ (p.1 j) (g.neckForm p (remForm w p ξ h) j) 0 bj ∧
      bj ≤ 2 * C_piece * ‖h‖ ^ 4 := by
    intro j
    by_cases ha : p.1 j = 0
    · obtain ⟨s₁, hs₁, hs₁_le⟩ := hp_piece ξ hξ_R' h hh_R' j true (Or.inl ha)
      obtain ⟨s₂, hs₂, hs₂_le⟩ := hp_piece ξ hξ_R' h hh_R' j false (Or.inl ha)
      have hrt := hp_rem.2 ξ hξ_R h hh_R j true
      have hrf := hp_rem.2 ξ hξ_R h hh_R j false
      refine ⟨s₁ + s₂, ?_, by linarith⟩
      simp only [CylSq, ha, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s₁, s₂,
        ⟨ha ▸ hrt.1, by simpa [ha] using hrt.2.1, trivial, by simpa [neckKind, ha] using hs₁⟩,
        ⟨ha ▸ hrf.1, by simpa [ha] using hrf.2.1, trivial, by simpa [neckKind, ha] using hs₂⟩,
        rfl⟩
    · obtain ⟨s₁, hs₁, hs₁_le⟩ := hp_piece ξ hξ_R' h hh_R' j true (Or.inr rfl)
      have hrt := hp_rem.2 ξ hξ_R h hh_R j true
      refine ⟨s₁, ?_, by linarith [mul_nonneg hCp_pos.le (pow_nonneg (norm_nonneg h) 4)]⟩
      simp only [CylSq, ha, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0, hrt.1, by simpa [ha] using hrt.2.1, rfl, by simpa [neckKind, ha] using hs₁⟩
  choose b hb_cyl hb_le using hnode
  refine ⟨b, fun j => hb_cyl j, ?_⟩
  calc ∑ j : Fin g.D.N, b j
      ≤ ∑ _j : Fin g.D.N, (2 * C_piece * ‖h‖ ^ 4) := Finset.sum_le_sum fun j _ => hb_le j
    _ = (2 * (Fintype.card (Fin g.D.N) : ℝ) * C_piece) * ‖h‖ ^ 4 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ C * ‖h‖ ^ 4 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg h) 4)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.Basic
