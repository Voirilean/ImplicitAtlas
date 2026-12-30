import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism
import ImplicitAtlas.Impl.Full.HF.FloerThickening.Residual
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.TreePresentation
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.HigherGenusExtension
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.FaceMap
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.MetricIndependence

set_option synthInstance.maxHeartbeats 200000

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ScratchTrajectoriesSplitV2

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.TreePresentation
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.HigherGenusExtension
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.FaceMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.MetricIndependence

noncomputable def TreePresentationAll : Prop :=
  ∀ (k : ℕ) (T : AN.FloerCylinderTree k),
    Nonempty (FloerCurvePresentation T) ∧
    ∃ (r : ℕ) (L : FloerAuxMarks T r), L.Rigid

structure Genus0DMData (C : DM.CurveMetrics) (A : DM.CurveCharts) : Prop where
  atlas : ∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)),
    DM.atlasComparison C (A 0 (2 + r) h)
  holomorphic : ∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)) (x : DM.StableClasses 0 (2 + r)),
    GW.CurvePatchHolomorphic (A 0 (2 + r) h x)
  lastSection : ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
    DM.lastSectionComparison C 0 (2 + r)
  rigidCurve : ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
    DM.rigidCurveComparison C 0 (2 + r)
  localRemarking : ∀ (ℓ r : ℕ) (hℓ : DM.stableRange 0 (2 + ℓ)) (hr : DM.stableRange 0 (2 + r))
    (x : DM.StableClasses 0 (2 + ℓ)) (y : DM.StableClasses 0 (2 + r)),
    DM.localRemarking (n := 2) (ℓ := ℓ) (r := r) (A 0 (2 + ℓ) hℓ x) (A 0 (2 + r) hr y)
  reorder : ∀ (r s : ℕ) (σ : Equiv.Perm (Fin s)),
    DM.stableRange 0 (2 + r + s) →
    letI := C.curves 0 (2 + r + s)
    Continuous (DM.reorderClass (g := 0) (n := 2 + r) σ)
  continuousFibres0 : ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
    ∀ (M : DM.StableMarked 0 (2 + r)),
      letI := C.points 0 (2 + r)
      Continuous (GW.intoUniversal M)

noncomputable def Genus0UniversalStep : Prop :=
  ∃ (curves0 : ∀ (r : ℕ), DM.stableRange 0 (2 + r) → MetricSpace (DM.StableClasses 0 (2 + r)))
    (points0 : ∀ (r : ℕ), DM.stableRange 0 (2 + r) → MetricSpace (DM.PointedClasses 0 (2 + r)))
    (charts0 : ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
      DM.StableClasses 0 (2 + r) → DM.CurvePatch 0 (2 + r)),
    ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
      (∀ r h, C.curves 0 (2 + r) = curves0 r h) →
      (∀ r h, C.points 0 (2 + r) = points0 r h) →
      (∀ r h, A 0 (2 + r) h = charts0 r h) →
      Genus0DMData C A

noncomputable def Genus0TopologyUniqueStep : Prop :=
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    ∀ (C' : DM.CurveMetrics) (A' : DM.CurveCharts),
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C' (A' 0 (2 + r) h)) →
      GW.ContinuousFibres C' →
      ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
        (C'.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (C.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

noncomputable def GromovBasisAndT2Step : Prop :=
  ContinuationAll →
  CappedGeometryAll →
  RevisedNeckAnalysis →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D ∧
      @T2Space _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

noncomputable def GromovCompactnessStep : Prop :=
  ContinuationAll →
  CappedGeometryAll →
  RevisedNeckAnalysis →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C →
      BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D →
      @CompactSpace _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)

noncomputable def ActionMapStep : Prop :=
  ContinuationAll →
  CappedGeometryAll →
  RevisedNeckAnalysis →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    Genus0TopologyUniqueStep →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      HF08CompactTrajectoryGeometry M →
      (∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
        (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
        (D : GraphMetric (GraphSpace X n)),
        D.curves = C → BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D) →
      ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
        (a : capChangeGroup X) (γm γm' : σ.Orbit 0)
        (γp γp' : σ.Orbit (Fin.last n))
        (hm : Recapped a γm γm') (hp : Recapped a γp γp'),
        ActionStatement σ a γm γm' γp γp' hm hp

noncomputable def ProductMapStep : Prop :=
  ContinuationAll →
  CappedGeometryAll →
  RevisedNeckAnalysis →
  TreePresentationAll →
  ∀ (C : DM.CurveMetrics) (A : DM.CurveCharts),
    Genus0DMData C A →
    GW.ContinuousFibres C →
    Genus0TopologyUniqueStep →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      HF08CompactTrajectoryGeometry M →
      (∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
        (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
        (D : GraphMetric (GraphSpace X n)),
        D.curves = C → BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D) →
      ∀ n m l (e : AN.FloerSimplex.Face m n) (f : AN.FloerSimplex.Face l n)
        τ υ (σ : AN.FloerHamiltonianSimplex M.symp n) h g i j k a b c d p q u v w,
        ProductMapStatement e f τ υ σ h g i j k a b c d p q u v w

/-- Complete 0-`sorry` end-to-end parent reduction assembling `TrajectoriesStep` from the 6
parallel child obligations together with the parent's unconditionally verified
`TreePresentation`, `HigherGenusExtension`, `FaceMap`, and `MetricIndependence` modules. -/
theorem proved_v2_reduction
    (hDM0 : Genus0UniversalStep)
    (hUniq : Genus0TopologyUniqueStep)
    (hBasisT2 : GromovBasisAndT2Step)
    (hComp : GromovCompactnessStep)
    (hAct : ActionMapStep)
    (hProd : ProductMapStep) :
    TrajectoriesStep := by
  intro hCont hCap hNeck
  have hTree : TreePresentationAll := treePresentationAll
  obtain ⟨curves0, points0, charts0, hData0⟩ := hDM0
  let C : DM.CurveMetrics := extendCurveMetrics curves0 points0
  let A : DM.CurveCharts := extendCurveCharts charts0
  have hData : Genus0DMData C A :=
    hData0 C A
      (extendCurveMetrics_curves curves0 points0)
      (extendCurveMetrics_points curves0 points0)
      (extendCurveCharts_eq charts0)
  have hFib : GW.ContinuousFibres C :=
    extendCurveMetrics_continuousFibres curves0 points0 hData.continuousFibres0
  have hUniqPair : ∀ (C₁ C₂ : DM.CurveMetrics) (A₁ A₂ : DM.CurveCharts),
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C₁ (A₁ 0 (2 + r) h)) →
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C₂ (A₂ 0 (2 + r) h)) →
      GW.ContinuousFibres C₁ → GW.ContinuousFibres C₂ →
      ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
        (C₁.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (C₂.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    intro C₁ C₂ A₁ A₂ hA₁ hA₂ hFib₁ hFib₂ r hsr
    exact (hUniq C A hData C₁ A₁ hA₁ hFib₁ r hsr).trans
      (hUniq C A hData C₂ A₂ hA₂ hFib₂ r hsr).symm
  intro E _ _ _ X _ _ M
  have hPres : ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n)
      (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n))
      (D : GraphMetric (GraphSpace X n)),
      D.curves = C → BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D :=
    fun n σ γm γp D hDC => (hBasisT2 hCont hCap hNeck hTree C A hData hFib E X M n σ γm γp D hDC).1
  have hCT : HF08CompactTrajectoryGeometry M := by
    intro n σ γm γp
    obtain ⟨d, hd⟩ := exists_compatible_metric_graphSpace M n
    let D : GraphMetric (GraphSpace X n) := ⟨d, hd, C⟩
    have hBT_D := hBasisT2 hCont hCap hNeck hTree C A hData hFib E X M n σ γm γp D rfl
    have hCP_D := hComp hCont hCap hNeck hTree C A hData hFib E X M n σ γm γp D rfl hBT_D.1
    refine ⟨D, hBT_D.1, ?_, hCP_D, hBT_D.2⟩
    intro D' hB'
    obtain ⟨A', hA', hFib'⟩ := hB'.universal
    have hcompP : ∀ r : ℕ, 0 < r →
        @CompactSpace (DM.PointedClasses 0 (2 + r))
          (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      intro r hr
      have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
      exact (hData.atlas r hsr).2.2.1
    have hpts : ∀ r : ℕ, 0 < r →
        (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (D'.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      intro r hr
      have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
      exact (hUniq C A hData D'.curves A' hA' hFib' r hsr).symm
    exact (gromovTopology_eq_of_points_top_eq M D D' hcompP hpts).symm
  refine ⟨hCT, ?_, ?_, ?_, ?_, ?_⟩
  · intro k T
    obtain ⟨⟨P⟩, _⟩ := hTree k T
    exact ⟨P.marked, P.curve, P.minus, P.plus⟩
  · intro n σ p q
    exact ⟨trajectoryIsoEquivalence σ p q, graphIsIsoInvariant σ p q,
      fun _ a => rawResidualMatchesAN a, fun _ a => residualMatchesAN a⟩
  · intro n m e τ σ h he0 hel γm' γp' γm γp hm hp
    exact faceMapStatement_proved hCT hUniqPair e τ σ h he0 hel γm' γp' γm γp hm hp
  · exact hProd hCont hCap hNeck hTree C A hData hFib hUniq E X M hCT hPres
  · exact hAct hCont hCap hNeck hTree C A hData hFib hUniq E X M hCT hPres

end ScratchTrajectoriesSplitV2
end
