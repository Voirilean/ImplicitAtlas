import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking.Close

/-! The locked trajectory compactness step for breaking necks. -/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Filter MeasureTheory
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.HF.TrajectoriesSplit ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.HF.TrajCompactLimitSplit

namespace Basic
/-- Pardon §§10.2, C.11. The three successive extractions are retained without
a further choice of representatives, domains or auxiliary marks. -/
theorem proved : TrajCompactLimitBreakingStep := by
  intro C A dm _ E _ _ _ X _ _ M n σ γm γp D hd en loc x S nc Dom ML I
  subst C
  exact to_limit dm en nc loc I

end Basic

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitBreaking
end

