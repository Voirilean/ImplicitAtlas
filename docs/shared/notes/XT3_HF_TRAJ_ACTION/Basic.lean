import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.Recapping

set_option synthInstance.maxHeartbeats 200000

/-!
# Proof of `ActionMapStep` (`XT3_HF_TRAJ_ACTION`, Pardon Def. 10.2.3(v))

Assembles the recapping action `actionModuliMap` and Heine–Cantor Gromov metric independence
`gromovTopology_eq_of_points_top_eq` to prove `ActionStatement` and the leaf obligation
`ImplicitAtlas.Full.HF.TrajectoriesSplit.ActionMapStep`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.Recapping

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.Basic

/-- Complete proof of `ActionStatement` given `CoverStatement M` and topological uniqueness of
`PointedClasses 0 (2 + r)` (`r ≥ 1`). -/
theorem actionStatement_proved
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    (hCov : CoverStatement M)
    (hUniq : ∀ (C₁ C₂ : DM.CurveMetrics) (A₁ A₂ : DM.CurveCharts),
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C₁ (A₁ 0 (2 + r) h)) →
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C₂ (A₂ 0 (2 + r) h)) →
      GW.ContinuousFibres C₁ → GW.ContinuousFibres C₂ →
      ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
        (C₁.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (C₂.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    {n : ℕ} (σ : AN.FloerHamiltonianSimplex M.symp n)
    (a : capChangeGroup X) (γm γm' : σ.Orbit 0) (γp γp' : σ.Orbit (Fin.last n))
    (hm : Recapped a γm γm') (hp : Recapped a γp γp') :
    ActionStatement σ a γm γm' γp γp' hm hp := by
  refine ⟨actionModuliMap hCov hm hp, ?_, ?_⟩
  · intro k t ht
    exact ⟨recapTraj hCov hm hp t, recapTraj_isStable hCov hm hp ht, rfl,
      ⟨recapTraj_match hCov hm hp t⟩⟩
  · intro D D' hB hB'
    obtain ⟨A, hA, hFib⟩ := hB.universal
    obtain ⟨A', hA', hFib'⟩ := hB'.universal
    have hcompP : ∀ r : ℕ, 0 < r →
        @CompactSpace (DM.PointedClasses 0 (2 + r))
          (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      intro r hr
      have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
      exact (hA r hsr).2.2.1
    have hpts : ∀ r : ℕ, 0 < r →
        (D.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (D'.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      intro r hr
      have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
      exact hUniq D.curves D'.curves A A' hA hA' hFib hFib' r hsr
    have htop_eq : gromovTopology (σ := σ) (γm := γm') (γp := γp') D' =
        gromovTopology (σ := σ) (γm := γm') (γp := γp') D :=
      (gromovTopology_eq_of_points_top_eq M D D' hcompP hpts).symm
    rw [htop_eq]
    refine @continuous_def _ _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)
      (gromovTopology (σ := σ) (γm := γm') (γp := γp') D) _ |>.mpr fun V hV => ?_
    rw [floerGromovOpen_iff] at hV ⊢
    intro s hs r L hL
    let s' : StableTrajectory σ γm' γp' :=
      ⟨⟨s.1.1, recapTraj hCov hm hp s.1.2⟩, recapTraj_isStable hCov hm hp s.2⟩
    have hs' : Quot.mk _ s' ∈ V := hs
    obtain ⟨ε, hε, hsub⟩ := hV s' hs' r L hL
    refine ⟨ε, hε, ?_⟩
    rintro x ⟨b, hb, K, hclose⟩
    change actionModuliMap hCov hm hp x ∈ V
    apply hsub
    refine ⟨⟨⟨b.1.1, recapTraj hCov hm hp b.1.2⟩, recapTraj_isStable hCov hm hp b.2⟩, ?_, K, hclose⟩
    rw [← hb]
    rfl

/-- Leaf proof of `ImplicitAtlas.Full.HF.TrajectoriesSplit.ActionMapStep`. -/
theorem proved : ImplicitAtlas.Full.HF.TrajectoriesSplit.ActionMapStep := by
  intro _hCont hCap _hNeck _hTree C A hData _hFib hUniq E _ _ _ X _ _ M _hCT _hPres
    n σ a γm γm' γp γp' hm hp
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
  exact actionStatement_proved (hCap E X M).2.2.1 hUniqPair σ a γm γm' γp γp' hm hp

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.Basic
end
