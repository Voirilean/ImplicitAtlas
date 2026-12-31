import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.GromovContinuity

set_option synthInstance.maxHeartbeats 200000

/-!
# Proof of `ProductMapStep` (`XT3_HF_TRAJ_PRODUCT`, Pardon Def. 10.2.3(iv))

Assembles `prodMap`, `concatProductMatch`, `continuous_prodMap_of_curves_eq`, and
`gromovTopology_eq_of_points_top_eq` to prove `ProductMapStatement` and the leaf obligation
`ImplicitAtlas.Full.HF.TrajectoriesSplit.ProductMapStep`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdIso
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.GromovContinuity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Basic

/-- Leaf proof of `ImplicitAtlas.Full.HF.TrajectoriesSplit.ProductMapStep`. -/
theorem proved : ImplicitAtlas.Full.HF.TrajectoriesSplit.ProductMapStep := by
  intro _hCont _hCap _hNeck _hTree C A hData _hFib hUniq E _ _ _ X _ _ M _hCT hPres
    n m₀ m₁ e₀ e₁ τ₀ τ₁ σ h₀ h₁ he₀ he₁ hmid γm₀ r₀ r₁ γp₁ γm γp hr hm hp
  refine ⟨prodMap h₀ h₁ he₀ he₁ hmid hr hm hp, ?_, ?_⟩
  · intro k₀ k₁ a ha b hb
    exact ⟨concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b,
      concatTraj_isStable h₀ h₁ he₀ he₁ hmid hr hm hp ha hb,
      prodMap_mk h₀ h₁ he₀ he₁ hmid hr hm hp a ha b hb,
      ⟨concatProductMatch h₀ h₁ he₀ he₁ hmid hr hm hp a b⟩⟩
  · intro D₀ D₁ D hB₀ hB₁ hB
    let D₀' : GraphMetric (GraphSpace X m₀) := ⟨D₀.metric, D₀.compatible, C⟩
    let D₁' : GraphMetric (GraphSpace X m₁) := ⟨D₁.metric, D₁.compatible, C⟩
    let D' : GraphMetric (GraphSpace X n) := ⟨D.metric, D.compatible, C⟩
    have htop_eq : ∀ {k : ℕ} {τ : AN.FloerHamiltonianSimplex M.symp k}
        {γ₁ : τ.Orbit 0} {γ₂ : τ.Orbit (Fin.last k)} (G : GraphMetric (GraphSpace X k)),
        BallsPresentGromov (σ := τ) (γm := γ₁) (γp := γ₂) G →
        gromovTopology (σ := τ) (γm := γ₁) (γp := γ₂) G =
          gromovTopology (σ := τ) (γm := γ₁) (γp := γ₂) ⟨G.metric, G.compatible, C⟩ := by
      intro k τ γ₁ γ₂ G hBG
      obtain ⟨AG, hAG, hFibG⟩ := hBG.universal
      have hcompP : ∀ r : ℕ, 0 < r →
          @CompactSpace (DM.PointedClasses 0 (2 + r))
            (G.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
        intro r hr
        exact (hAG r (by unfold DM.stableRange; omega)).2.2.1
      have hpts : ∀ r : ℕ, 0 < r →
          (G.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
            (C.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
        intro r hr
        exact hUniq C A hData G.curves AG hAG hFibG r (by unfold DM.stableRange; omega)
      exact gromovTopology_eq_of_points_top_eq M G ⟨G.metric, G.compatible, C⟩ hcompP hpts
    rw [htop_eq D₀ hB₀, htop_eq D₁ hB₁, htop_eq D hB]
    exact continuous_prodMap_of_curves_eq hData h₀ h₁ he₀ he₁ hmid hr hm hp
      D₀' D₁' D' rfl rfl rfl (hPres m₀ τ₀ γm₀ r₀ D₀' rfl) (hPres m₁ τ₁ r₁ γp₁ D₁' rfl)
      (hPres n σ γm γp D' rfl)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Basic
end
