import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompact.CountableSubcover
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergy.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimit.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.Basic

/-!
# Entry point for `XT3_HF_TRAJ_COMPACT` (`GromovCompactnessStep`)

Assembles `ImplicitAtlas.Full.HF.TrajectoriesSplit.GromovCompactnessStep` (Pardon Def. 10.2.3(iv),
§§B.9, C.9, B.11, C.11) from the six flat child obligations in `TrajCompactSplit` via the
unconditional Lindelöf / sequential cluster-point reduction in `CountableSubcover`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompact.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompact.CountableSubcover

theorem proved : GromovCompactnessStep := by
  intro hCont hCapGeom hNeck hTree C A hData hFib E _ _ _ X _ _ M n σ γm γp D hD hBalls
  have hEF : FloerEnergyFacts σ γm γp :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergy.Basic.proved
      hCont hCapGeom hNeck E X M n σ γm γp
  have hLF : FloerLocalFacts σ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocal.Basic.proved
      hCont hNeck E X M n σ
  refine compactSpace_of_cluster hData M D hD hBalls ?_
  intro x
  obtain ⟨S, hNoConc⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Basic.proved
      hCont hTree C A hData hFib E X M n σ γm γp D hD hBalls hEF hLF x
  obtain ⟨T⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimit.Basic.proved
      hCont hNeck hTree C A hData hFib E X M n σ γm γp D hD hBalls hEF hLF x S hNoConc
  obtain ⟨U⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.Basic.proved
      hCapGeom C A hData hFib E X M n σ γm γp D hD hBalls x S T
  have hgraph : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves S.r)
        ((S.rep (T.ψ m)).1.2.toData.wholeGraph D (S.L (T.ψ m)))
        (U.toTrajectory.toData.wholeGraph D T.L_lim) ε := by
    intro ε hε
    rw [U.wholeGraph_eq]
    exact T.graph_tendsto ε hε
  have hstable : HasStableComponent U.toTrajectory.tree U.toTrajectory.line
      U.toTrajectory.building.map := by
    change HasStableComponent T.limit.tree T.limit.line U.building.map
    rw [U.map_eq]
    exact T.hasStable
  obtain ⟨b, r', L', hL', hconv⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.Basic.proved
      hCont hTree C A hData hFib E X M n σ γm γp D hD hBalls x S T.ψ T.ψmono T.k
      U.toTrajectory T.L_lim T.L_lim_rigid T.base_eq hstable hgraph
  refine ⟨b, r', L', hL', ?_⟩
  intro ε hε N
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hconv ε hε)
  let m₀ := max M₀ N
  have hle : N ≤ S.idx (T.ψ m₀) := by
    have h1 : m₀ ≤ T.ψ m₀ := T.ψmono.id_le m₀
    have h2 : T.ψ m₀ ≤ S.idx (T.ψ m₀) := S.mono.id_le (T.ψ m₀)
    exact le_trans (le_max_right M₀ N) (le_trans h1 h2)
  exact ⟨S.idx (T.ψ m₀), hle, hM₀ m₀ (le_max_left M₀ N)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompact.Basic
end
