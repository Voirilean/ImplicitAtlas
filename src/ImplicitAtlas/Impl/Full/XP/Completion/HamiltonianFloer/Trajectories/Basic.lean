import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism
import ImplicitAtlas.Impl.Full.HF.FloerThickening.Residual
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.TreePresentation
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.HigherGenusExtension
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.FaceMap
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.MetricIndependence
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompact.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Basic

set_option synthInstance.maxHeartbeats 200000

/-!
# Parent conditional reduction for `XT3_HF_TRAJECTORIES`

Assembles `ImplicitAtlas.Full.HF.HamiltonianFloerSplit.TrajectoriesStep` (Pardon Def. 10.2.3(iv)–(v)
and Appendices B.9, C.9) completely from the six flat parallel child obligations in
`ImplicitAtlas.Full.HF.TrajectoriesSplit` together with the parent modules `TreePresentation`,
`HigherGenusExtension`, `FaceMap`, and `MetricIndependence`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories

open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.TreePresentation
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.HigherGenusExtension
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.FaceMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.MetricIndependence

theorem proved : TrajectoriesStep := by
  intro hCont hCap hNeck
  have hTree : TreePresentationAll := treePresentationAll
  have hDM0 : Genus0UniversalStep :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMGenus0.Basic.proved
  have hUniq : Genus0TopologyUniqueStep :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Basic.proved
  have hBasisT2 : GromovBasisAndT2Step :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Basic.proved
  have hComp : GromovCompactnessStep :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompact.Basic.proved
  have hAct : ActionMapStep :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.Basic.proved
  have hProd : ProductMapStep :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Basic.proved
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

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories
end
