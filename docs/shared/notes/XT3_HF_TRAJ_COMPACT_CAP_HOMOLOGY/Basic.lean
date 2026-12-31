import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.InductiveCaps
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.GraphComparison

set_option synthInstance.maxHeartbeats 200000

/-!
# Proof of `TrajCompactCapHomologyStep` (`XT3_HF_TRAJ_COMPACT_CAP_HOMOLOGY`)

Combines:
- `GraphComparison.global_homology_of_limit`: global homology conservation
  `D_p.chain - D_0.chain - ∑ i, pieceChain i ∈ AN.FloerCap.boundaries X` obtained from
  `wholeGraph` Hausdorff convergence, genus-0 DM chart collapse (`ClassCollapse`),
  `C⁰`-close homotopy (`ClassCloseMaps`), and 1-parameter cutoff homotopy (`CutoffHomotopy`);
- `InductiveCaps.cappedLimitLift_of_global_homology`: inductive construction of genuine
  intermediate capped orbits `γ_0 = γm, ..., γ_k = γp` satisfying `AN.FloerSmoothBuilding.homology`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.InductiveCaps
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.GraphComparison

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.Basic

theorem proved : TrajCompactCapHomologyStep := by
  intro _hCG C A hData hCF E _ _ _ X _ _ M n σ γm γp D hDC _hBalls x S T
  obtain ⟨D₀, hD₀⟩ := Quotient.exists_rep γm.cap
  obtain ⟨D_p, hD_p⟩ := Quotient.exists_rep γp.cap
  exact cappedLimitLift_of_global_homology T D₀ hD₀ D_p hD_p
    (global_homology_of_limit C A hData hCF σ γm γp D hDC x S T canonicalTriangleChart D₀ hD₀ D_p hD_p)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.Basic
end
