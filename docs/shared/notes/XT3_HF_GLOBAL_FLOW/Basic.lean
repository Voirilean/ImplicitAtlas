import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow.PeriodicFlow
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow.RegularExistence

/-!
# `XT3_HF_GLOBAL_FLOW`: Global two-sided periodic Hamiltonian flow & regular Hamiltonian existence

Pardon arXiv:1309.2370v6 §§10.1, 10.5 & 10.8. Assembles `GlobalFlowStep`:
from `CappedGeometryAll`, every closed symplectic manifold `M` admits both the unique global
two-sided periodicized Hamiltonian flow (`HF08GlobalFlowStatement M`, via `PeriodicFlow`) and a
regular Hamiltonian `(H, F)` (`∃ H F, Regular F`, via `RegularExistence` and `MorseComparison`).
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

theorem proved : ImplicitAtlas.Full.HF.HamiltonianFloerSplit.GlobalFlowStep := by
  intro hcap E _ _ _ X _ _ M
  have hM := hcap E X M
  exact ⟨globalFlow_of_flowStatement hM.2.1, exists_regular_hamiltonian hM⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.GlobalFlow
end
