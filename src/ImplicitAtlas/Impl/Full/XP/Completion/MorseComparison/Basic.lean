import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof
import ImplicitAtlas.Impl.Full.MC.StableManifold.Proof
import ImplicitAtlas.Impl.Full.MC.MorseSmaleGenericity.Proof
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Proof
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Proof
import ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse.Proof
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Proof

/-! Pardon §§10.5–10.7: the Morse comparison statement, assembled from the results on the gradient
flow, stable manifolds, genericity, broken lines, Morse homology, small Hamiltonians and the
same-dimension openness lemma. -/

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

namespace ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison

theorem proved : ImplicitAtlas.Full.MC.MorseComparison := by
  intro E _ _ X _ _ M
  have hflow := ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.proved E X M
  exact ⟨⟨ImplicitAtlas.Impl.Full.MC.MorseSmaleGenericity.proved E X M, hflow.1,
      ImplicitAtlas.Impl.Full.MC.StableManifold.proved E X M⟩,
    ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.proved E X M,
    ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.proved E X M,
    hflow.2.2,
    ImplicitAtlas.Impl.Full.MC.SmallHamiltonianMorse.proved E X M,
    ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.proved⟩

end ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison
