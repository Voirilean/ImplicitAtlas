import ImplicitAtlas.Impl.Full.GW.CokernelComparison.OperatorExtCLM
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.EllipticWkp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedId

/-!
# `W^{k, p}` elliptic a priori estimate for `sobolevOp`

Proves the global `W^{k, p}` a priori estimate
`‖v‖ ≤ C * (M.H.norm (k - 1) p (M.H.source v) + ‖sobolevOp M c M.H k p hadm v‖)`
for every `AdmissibleExponents k p`, valid for all `k ≥ 1` and `1 < p < ∞`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.HoloJet
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Pert.LocalPert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Holomorphic-chart Cauchy-Riemann identity for `linearizedDbar c w` on smooth directions `w`. -/
theorem holo_chart_crOp_smooth {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (ic : Fin M.H.count) (z₀ : a.domain.curve.N)
    {x : PlaneCoord} (hx_tgt : complexOfPlane x ∈ (chartAt ℂ z₀).target)
    (hx_src : (chartAt ℂ z₀).symm (complexOfPlane x) ∈ (M.H.coord ic).source)
    (hΦ_core : M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x)) ∈ M.H.core ic)
    {w : Directions a} (hw : SmoothDirection a w) (j : Fin M.H.dim) :
    let Φ : PlaneCoord → PlaneCoord :=
      fun x' => M.H.coord ic ((chartAt ℂ z₀).symm (complexOfPlane x'))
    fderiv ℝ (fun x' => M.H.source w ic j (Φ x')) x (planeDir 0) +
      (jMat M ic (Φ x)).mulVec
        (fun j' => fderiv ℝ (fun x' => M.H.source w ic j' (Φ x')) x (planeDir 1)) j =
      ∑ l : Fin 2, (2 * fderiv ℝ Φ x (planeDir 0) l) *
        (M.H.target (linearizedDbar c w) l ic j (Φ x) -
          ∑ j' : Fin M.H.dim, dbarLinA M c ic l j j' (Φ x) * M.H.source w ic j' (Φ x)) := by
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  intro Φ
  have hΦ_diff : DifferentiableAt ℝ Φ x := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (fun x' => (chartAt ℂ z₀).symm (complexOfPlane x')) x :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := z₀)).contMDiffAt
        ((chartAt ℂ z₀).open_target.mem_nhds hx_tgt)).comp x complexOfPlaneCLM.contDiff.contMDiff.contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Φ x :=
      ((M.H.smooth ic).contMDiffAt ((M.H.coord ic).open_source.mem_nhds hx_src)).comp x h1
    exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt (by simp)
  have hyD : Φ x ∈ chartDomain M.H ic := (core_relCompact_chartDomain M.H ic).2 (subset_closure hΦ_core)
  have hw_diff : ∀ j' : Fin M.H.dim, DifferentiableAt ℝ (M.H.source w ic j') (Φ x) := fun j' =>
    ((smoothDirection_contDiffOn hw M.H ic j').contDiffAt
      ((isOpen_chartDomain M.H ic).mem_nhds hyD)).differentiableAt (by simp)
  have hchain : ∀ (j' : Fin M.H.dim) (d : Fin 2),
      fderiv ℝ (fun x' => M.H.source w ic j' (Φ x')) x (planeDir d) =
        fderiv ℝ (M.H.source w ic j') (Φ x) (fderiv ℝ Φ x (planeDir d)) := fun j' d => by
    have hc := (hw_diff j').hasFDerivAt.comp x hΦ_diff.hasFDerivAt
    exact congrArg (fun L => L (planeDir d)) hc.fderiv
  have hdec0 : fderiv ℝ Φ x (planeDir 0) =
      ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l • planeDir l := by
    ext k'; fin_cases k' <;> simp [Fin.sum_univ_two, planeDir]
  have hdec_jDom : ∀ l : Fin 2, jDomChart M ic l (Φ x) =
      ∑ m : Fin 2, jDomChart M ic l (Φ x) m • planeDir m := fun l => by
    ext k'; fin_cases k' <;> simp [Fin.sum_univ_two, planeDir]
  have h1 : fderiv ℝ (fun x' => M.H.source w ic j (Φ x')) x (planeDir 0) =
      ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l *
        fderiv ℝ (M.H.source w ic j) (Φ x) (planeDir l) := by
    rw [hchain j 0]; conv_lhs => rw [hdec0, map_sum]; simp only [_root_.map_smul, smul_eq_mul]
  have h2 : (jMat M ic (Φ x)).mulVec
        (fun j' => fderiv ℝ (fun x' => M.H.source w ic j' (Φ x')) x (planeDir 1)) j =
      ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l *
        (∑ m : Fin 2, jDomChart M ic l (Φ x) m *
          ∑ j' : Fin M.H.dim, jMat M ic (Φ x) j j' *
            fderiv ℝ (M.H.source w ic j') (Φ x) (planeDir m)) := by
    unfold Matrix.mulVec dotProduct
    have hj := holo_chart_jDom_eq M ic z₀ hx_tgt hx_src
    have hinner : ∀ j' : Fin M.H.dim,
        fderiv ℝ (fun x' => M.H.source w ic j' (Φ x')) x (planeDir 1) =
          ∑ l : Fin 2, (fderiv ℝ Φ x (planeDir 0)) l *
            ∑ m : Fin 2, jDomChart M ic l (Φ x) m *
              fderiv ℝ (M.H.source w ic j') (Φ x) (planeDir m) := fun j' => by
      rw [hchain j' 1, hj, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [_root_.map_smul, smul_eq_mul]; congr 1
      conv_lhs => rw [hdec_jDom l, map_sum]; simp only [_root_.map_smul, smul_eq_mul]
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun j' _ => by ring
  have hsub : ∀ l : Fin 2,
      M.H.target (linearizedDbar c w) l ic j (Φ x) -
        (∑ j' : Fin M.H.dim, dbarLinA M c ic l j j' (Φ x) * M.H.source w ic j' (Φ x)) =
      (1 / 2 : ℝ) * (fderiv ℝ (M.H.source w ic j) (Φ x) (planeDir l) +
        ∑ m : Fin 2, jDomChart M ic l (Φ x) m *
          ∑ j' : Fin M.H.dim, jMat M ic (Φ x) j j' *
            fderiv ℝ (M.H.source w ic j') (Φ x) (planeDir m)) := fun l => by
    rw [linearizedDbar_target M c hw ic l j hyD]; unfold linFormula; ring
  simp_rw [hsub]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
