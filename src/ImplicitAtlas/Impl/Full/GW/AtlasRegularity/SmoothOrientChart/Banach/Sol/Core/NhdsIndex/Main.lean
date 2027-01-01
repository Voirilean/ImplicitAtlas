import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreNhdsIndex
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.CompactDiff
import ImplicitAtlas.Impl.Full.GW.NormalizationRealIndex.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.Rellich

/-!
# Proof of `SmoothVerticalKerLowerBound` (`XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_CORE_NHDS_INDEX`)

Assembles the pullback bundle `exists_pullbackBundle`, direct Sobolev realizations
`realizeSource` / `realizeTarget`, the real Riemann–Roch index `normalization_real_index`,
compactness of the zero-order perturbation `compact_diff_bound` + `compact_diff_isCompact`
(using `sourceCompactness`), and Fredholm index stability (`compact_stable` and
`extension_stable`) to establish the kernel dimension lower bound at every smooth regular
point.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.Main

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreNhdsIndex
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

theorem proved : SmoothVerticalKerLowerBound := by
  intro V X _ _ _ _ W atlas J β D_met g n hDM hatlas Idx _ data
  intro hOblig c hc A_idx a _ha_reg hnodes k
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  obtain ⟨k₁, hk₁⟩ := (hOblig A_idx).1 a 2 (by norm_num) 1
  let k₀ : ℕ := max k₁ (max (k + 2) 6)
  have hk₀_le : max (k + 2) 6 ≤ k₀ := le_max_right _ _
  have hk₀_stand : IsStandingOrder k₀ := le_trans (le_max_right (k + 2) 6) hk₀_le
  obtain ⟨M₀, f₀, _, _, _⟩ := hk₁ k₀ (le_max_left _ _)
  refine ⟨k₀, hk₀_le, M₀, f₀, ?_⟩
  obtain ⟨A, _, B, e, center, basePt, hPullbackGeom, hFsm, hchart, hframe, hchart_holo,
      _, htrans, hJ⟩ :=
    exists_pullbackBundle J a.val.domain.curve a.val.u a.val.smooth
  let RW : SobolevRealization B.S B.T k₀ 2 M₀.U :=
    realizeSource hk₀_stand hnodes M₀ B e center hFsm hchart hframe htrans
  let RY : SobolevRealization B.S B.F (k₀ - 1) 2 M₀.Y :=
    realizeTarget hk₀_stand M₀ B e center basePt hFsm hchart hchart_holo hframe htrans hJ
  have hExt : ContinuousExtensionExists B k₀ :=
    (CompactFredholm.proved.1 a.val.domain.curve.N A (Fin (Module.finrank ℝ V)) B k₀
      hk₀_stand).2.2.2.1
  obtain ⟨D, hD, _⟩ := hExt hk₀_stand M₀.U M₀.Y RW RY
  have ⟨hD_fred, hD_idx⟩ :=
    NodalIndex.normalization_real_index J a.val.domain.curve a.val.u β c
      a.val.smooth a.val.represents hc B hPullbackGeom k₀ hk₀_stand M₀.U M₀.Y RW RY D hD
  let Du : M₀.U →L[ℝ] M₀.Y :=
    (fderiv ℝ f₀.F f₀.center).comp (ContinuousLinearMap.inl ℝ M₀.U M₀.E)
  have hbd := compact_diff_bound hatlas M₀ f₀ B e center basePt hchart hchart_holo hframe hJ
    RW rfl RY rfl D hD
  have hrell := @sourceCompactness V X _ _ _ _ W atlas J β D_met g n hDM hatlas Idx _ data
    A_idx a k₀ 2 M₀
  have hK : IsCompactOperator (fun u : M₀.U => (Du - D) u) :=
    compact_diff_isCompact M₀ (Du - D) hbd hrell
  have ⟨hDu_fred, hDu_idx⟩ := CompactFredholm.Stability.compact_stable D (Du - D) hD_fred hK
  have hDu_eq : D + (Du - D) = Du := add_sub_cancel D Du
  rw [hDu_eq] at hDu_fred hDu_idx
  let Dv : M₀.E →L[ℝ] M₀.Y :=
    (fderiv ℝ f₀.F f₀.center).comp (ContinuousLinearMap.inr ℝ M₀.U M₀.E)
  have hcoprod : Du.coprod Dv = fderiv ℝ f₀.F f₀.center := by
    ext <;> simp [Du, Dv]
  have ⟨_, hF_idx⟩ := CompactFredholm.Stability.extension_stable M₀.U M₀.Y M₀.E Du Dv hDu_fred
  rw [hcoprod] at hF_idx
  have hidx_le : operatorIndex (fderiv ℝ f₀.F f₀.center) ≤
      (Module.finrank ℝ (LinearMap.ker (fderiv ℝ f₀.F f₀.center)) : ℤ) := by
    unfold operatorIndex
    have hnn : (0 : ℤ) ≤
        (Module.finrank ℝ (M₀.Y ⧸ LinearMap.range (fderiv ℝ f₀.F f₀.center).toLinearMap) : ℤ) :=
      Nat.cast_nonneg _
    change (Module.finrank ℝ (LinearMap.ker (fderiv ℝ f₀.F f₀.center)) : ℤ) - _ ≤ _
    linarith
  have hnum0 : a.val.domain.curve.numNodes = 0 := by
    simp [NodalCurve.numNodes, hnodes]
  have hgen : a.val.domain.curve.arithmeticGenus = g := a.val.domain.genus_eq
  rw [hgen, hnum0, Nat.cast_zero, zero_mul, add_zero] at hD_idx
  have hdimE : Module.finrank ℝ M₀.E = Module.finrank ℝ (Coeff (FinFam data A_idx)) :=
    M₀.coeff.finrank_eq
  have hdimE_z : (Module.finrank ℝ M₀.E : ℤ) =
      (Module.finrank ℝ (Coeff (FinFam data A_idx)) : ℤ) :=
    congrArg (Nat.cast (R := ℤ)) hdimE
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex.Main
end
