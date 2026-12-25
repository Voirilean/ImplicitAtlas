import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic

/-!
# Norm choices and the transition law for sections along a Floer cylinder

Pardon, arXiv:1309.2370, C.4.  Both ends of the cylinder lie in a smooth tube of the orbit beyond
some cut, and the compact part of one period is covered by finitely many patches.  The transition
rule between two patches is the cocycle identity of the tangent coordinate changes.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped ENNReal ContDiff Topology Manifold

/-- The lifted cylinder map is continuous. -/
theorem continuous_liftMap (X : FloerCylinderInput) : Continuous X.liftMap := by
  have h0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact X.map.u.continuous.comp ((continuous_quotient_mk'.comp h0).prod_mk h1)

/-- The compact part of one period. -/
theorem isCompact_core (N : ℝ) (hN : 0 ≤ N) :
    IsCompact {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ N} := by
  have h0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const h0).inter
      ((isClosed_le h0 continuous_const).inter (isClosed_le h1.abs continuous_const))
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1 + N, fun y hy => ?_⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
      Real.sqrt_le_left (by positivity), Fin.sum_univ_two]
    have ha : y 0 ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2.1]
    have hb : y 1 ^ 2 ≤ N ^ 2 := sq_le_sq' (abs_le.1 hy.2.2).1 (abs_le.1 hy.2.2).2
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith

/-- Every cylinder input admits a choice of the data defining the norms. -/
theorem floerNormChoice_nonempty (X : FloerCylinderInput) : Nonempty (FloerNormChoice X) := by
  classical
  have hA : ∀ b : Bool, Nonempty (FloerTube (floerOrbitAt X.p X.q b)) := fun b =>
    FloerEndMap.floerTubeAnalysis.1 X.target _
  let A := fun b => Classical.choice (hA b)
  obtain ⟨N, hin, hN⟩ := ((eventually_all.2 fun b =>
    FloerEndMap.eventually_inTube X.map b (A b)).and (eventually_ge_atTop (0 : ℝ))).exists
  have hr : ∀ y : PlaneCoord, ∃ r > 0, Metric.closedBall y r ⊆
      X.liftMap ⁻¹' (extChartAt X.target.I (X.liftMap y)).source := fun y =>
    Metric.nhds_basis_closedBall.mem_iff.1
      (((isOpen_extChartAt_source (I := X.target.I) (X.liftMap y)).preimage
        (continuous_liftMap X)).mem_nhds (mem_extChartAt_source (I := X.target.I) _))
  choose r hr0 hrs using hr
  obtain ⟨t, -, ht⟩ := (isCompact_core N hN).elim_nhds_subcover
    (fun y => Metric.ball y (r y)) (fun y _ => Metric.ball_mem_nhds y (hr0 y))
  letI : FiniteDimensional ℝ X.target.E := X.target.σ.finite
  let e : X.target.E ≃L[ℝ] (Fin (Module.finrank ℝ X.target.E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let P : PlaneCoord → FloerPatch X := fun y =>
    { base := X.liftMap y
      dim := Module.finrank ℝ X.target.E
      frame := e
      region := Metric.ball y (r y)
      isOpen_region := Metric.isOpen_ball
      isCompact_closure := (isCompact_closedBall y (r y)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
      inPatch := fun z hz => hrs y (Metric.closure_ball_subset_closedBall hz) }
  refine ⟨{ cut := N
            zero_le_cut := hN
            tube := A
            inTube := hin
            m := t.card
            patch := fun j => P (t.equivFin.symm j).1
            covers := ?_ }⟩
  intro y hy
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
  refine mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, ?_⟩
  change y ∈ Metric.ball (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1
    (r (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1)
  rw [Equiv.symm_apply_apply]
  exact hyz

/-- The transition rule between two patches. -/
theorem floerTransitionLaw : FloerTransitionLaw := by
  intro X P P' ξ y h h'
  letI := X.target.σ.manifold
  have hP : X.liftMap y ∈ (chartAt X.target.B P.base).source := by
    simpa only [extChartAt_source] using h
  have hP' : X.liftMap y ∈ (chartAt X.target.B P'.base).source := by
    simpa only [extChartAt_source] using h'
  unfold FloerPatch.expr FloerChartTransition
  rw [ContinuousLinearEquiv.symm_apply_apply,
    (hasMFDerivAt_extChartAt (I := X.target.I) hP).mfderiv,
    (hasMFDerivAt_extChartAt (I := X.target.I) hP').mfderiv,
    mfderiv_chartAt_eq_tangentCoordChange hP, mfderiv_chartAt_eq_tangentCoordChange hP']
  exact congrArg _ (tangentCoordChange_comp (I := X.target.I)
    ⟨⟨mem_extChartAt_source (I := X.target.I) (X.liftMap y), h⟩, h'⟩).symm

theorem floerNormTransition :
    (∀ x : FloerOperatorDatum, Nonempty (FloerNormChoice x.raw)) ∧ FloerTransitionLaw :=
  ⟨fun x => floerNormChoice_nonempty x.raw, floerTransitionLaw⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm

end
