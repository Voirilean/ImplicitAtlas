import ImplicitAtlas.Impl.Full.GW.CokernelComparison.BundleCompactDiffLocal

/-!
# Compact difference between chart vertical linearization and nodal bundle operator

For any `M₆ : Model a 6 2` and `f₆ : Chart M₆` on a possibly nodal curve `a.domain.curve`,
proves that `Du - D_M` is bounded by the lower-order `W^{5,2}` norm and therefore compact,
establishing `fredholmCondition Du` via `CompactFredholm.Stability.compact_stable`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.NhdsIndex
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Ordinary

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

theorem compact_diff_nodal_bound (hatlas : atlas.Holomorphic)
    (M₆ : Model a 6 2) (f₆ : Chart M₆) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle a.domain.curve.N A (Fin (Module.finrank ℝ V)))
    (e : ∀ (_ : A) (z : a.domain.curve.N),
      (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (center : A → X) (basePt : A → a.domain.curve.N)
    (hchart : ∀ b : A, IsOpen (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.S.chart b) (B.S.chart b).source ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.S.chart b).symm (B.S.chart b).target)
    (hchart_holo : ∀ b : A,
      (∀ z ∈ (B.S.chart b).source, z ∈ (chartAt ℂ (basePt b)).source ∧
        B.S.chart b z = plane (chartAt ℂ (basePt b) z)) ∧
      (∀ y ∈ (B.S.chart b).target, plane.symm y ∈ (chartAt ℂ (basePt b)).target ∧
        (B.S.chart b).symm y = (chartAt ℂ (basePt b)).symm (plane.symm y))) :
    letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
    letI : FiniteDimensional ℝ V := J.ac.finite
    letI := M₆.un; letI := M₆.us; letI := M₆.yn; letI := M₆.ys
    (∀ b z, z ∈ (B.S.chart b).source →
      a.u (a.domain.curve.ν z) ∈ (chartAt V (center b)).source ∧
      ∀ v, e b z v = cc (V := V) (center b) (a.u (a.domain.curve.ν z))
        (a.u (a.domain.curve.ν z)) ((fr V).symm v)) →
    (∀ b z, z ∈ (B.S.chart b).source → ∀ v,
      e b z (Matrix.mulVec (B.J.J b (B.S.chart b z)) v) =
        J.ac.endo (a.u (a.domain.curve.ν z)) (e b z v)) →
    ∀ (RY : SobolevRealization B.S B.F 5 2 M₆.Y), RY.sec = targetSec M₆ B e →
    ∀ (D_M : M₆.U →L[ℝ] M₆.Y),
      (∀ (u : M₆.U) (b : A),
        (B.localOperator b).WeakEquation (B.S.core b) (sourceSec M₆ B e u b) (RY.sec (D_M u) b)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M₆.U,
      ‖(fderiv ℝ f₆.F f₆.center).comp (ContinuousLinearMap.inl ℝ M₆.U M₆.E) u - D_M u‖ ≤
        C * M₆.H.norm 5 2 (M₆.H.source (M₆.ξ u)) := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  letI := M₆.un; letI := M₆.us; letI := M₆.yn; letI := M₆.ys
  intro hframe hJ RY hRY D_M hD_M
  let Du : M₆.U →L[ℝ] M₆.Y := (fderiv ℝ f₆.F f₆.center).comp (ContinuousLinearMap.inl ℝ M₆.U M₆.E)
  choose C_b hCb_nn hbd_b using
    compact_diff_nodal_bound_chart hatlas M₆ f₆ B e center basePt hchart hchart_holo hframe hJ RY hRY D_M hD_M
  obtain ⟨c_Y, _, hcY, _, hRY_eq⟩ := RY.norm_equiv
  refine ⟨c_Y⁻¹ * ∑ b : A, C_b b,
    mul_nonneg (inv_nonneg.2 hcY.le) (Finset.sum_nonneg fun b _ => hCb_nn b), fun u => ?_⟩
  have h1 : c_Y * ‖Du u - D_M u‖ ≤ sobolevNorm B.S 5 2 (RY.sec (Du u - D_M u)) := (hRY_eq (Du u - D_M u)).1
  have h2 : sobolevNorm B.S 5 2 (RY.sec (Du u - D_M u)) ≤
      (∑ b : A, C_b b) * M₆.H.norm 5 2 (M₆.H.source (M₆.ξ u)) :=
    (Finset.sum_le_sum fun b _ => hbd_b b u).trans (le_of_eq (Finset.sum_mul _ _ _).symm)
  calc ‖Du u - D_M u‖
      = c_Y⁻¹ * (c_Y * ‖Du u - D_M u‖) := by rw [← mul_assoc, inv_mul_cancel₀ hcY.ne', one_mul]
    _ ≤ c_Y⁻¹ * ((∑ b : A, C_b b) * M₆.H.norm 5 2 (M₆.H.source (M₆.ξ u))) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hcY.le)
    _ = (c_Y⁻¹ * ∑ b : A, C_b b) * M₆.H.norm 5 2 (M₆.H.source (M₆.ξ u)) := by rw [mul_assoc]

/-- Rellich compactness of `M₆.U` into the lower-order `W^{5,2}` seminorm, via `source_compactness`. -/
theorem model_rellich (M₆ : Model a 6 2) :
    ∀ x : ℕ → M₆.U, (∃ R, ∀ m, ‖x m‖ ≤ R) →
      ∃ v : ℕ → ℕ, StrictMono v ∧ ∀ δ > 0, ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
        M₆.H.norm 5 2 (M₆.H.source (M₆.ξ (x (v i) - x (v j)))) < δ := by
  intro x ⟨R, hR⟩
  let e := (modelSourceEquiv M₆).symm
  obtain ⟨v, hv, hc⟩ := source_compactness M₆.H 6 2 admissible_six_two (fun m => e (x m))
    ⟨‖e.toContinuousLinearMap‖ * max R 0, fun m =>
      (e.toContinuousLinearMap.le_opNorm (x m)).trans
        (mul_le_mul_of_nonneg_left ((hR m).trans (le_max_left _ _)) (norm_nonneg _))⟩
  refine ⟨v, hv, fun δ hδ => ?_⟩
  obtain ⟨N, hN⟩ := hc δ hδ
  refine ⟨N, fun i j hi hj => ?_⟩
  have heq : sourceBanachVal M₆.H 6 2 admissible_six_two (e (x (v i)) - e (x (v j))) =
      M₆.ξ (x (v i) - x (v j)) := by
    rw [← map_sub]; exact modelSourceEquiv_symm_val M₆ (x (v i) - x (v j))
  simpa only [heq] using hN i j hi hj

/-- The vertical linearization `Du` of any `W^{6,2}` chart on any nodal curve is Fredholm. -/
theorem chart_vertical_fredholm (hatlas : atlas.Holomorphic) (M₆ : Model a 6 2) (f₆ : Chart M₆) :
    fredholmCondition ((fderiv ℝ f₆.F f₆.center).comp (ContinuousLinearMap.inl ℝ M₆.U M₆.E)) := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  letI := M₆.un; letI := M₆.us; letI := M₆.uc
  letI := M₆.yn; letI := M₆.ys; letI := M₆.yc
  obtain ⟨A, fA, B, e, center, basePt, _, hchart, hframe, hchart_holo, hJ, RY, D_M, hRY, hD_M_fred, hD_M⟩ :=
    exists_nodal_fredholm_op M₆
  letI : Fintype A := fA
  let Du : M₆.U →L[ℝ] M₆.Y := (fderiv ℝ f₆.F f₆.center).comp (ContinuousLinearMap.inl ℝ M₆.U M₆.E)
  have hbd := compact_diff_nodal_bound hatlas M₆ f₆ B e center basePt hchart hchart_holo hframe hJ RY hRY D_M hD_M
  have hK : IsCompactOperator (fun u : M₆.U => (Du - D_M) u) :=
    compact_diff_isCompact M₆ (Du - D_M) hbd (model_rellich M₆)
  have hstab := (CompactFredholm.Stability.compact_stable D_M (Du - D_M) hD_M_fred hK).1
  rwa [add_sub_cancel] at hstab

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
