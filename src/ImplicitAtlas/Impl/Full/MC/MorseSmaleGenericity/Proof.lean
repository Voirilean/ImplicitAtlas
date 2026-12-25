import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.CompatibleAlmostComplex.Proof
import ImplicitAtlas.Impl.Full.MC.MorseFunctionExistence.Proof
import ImplicitAtlas.Impl.Full.MC.SmaleTransversality.Proof

/-!
# Existence of a Morse--Smale pair (Pardon, hypothesis of Lemma 10.5.4)

Assembly of the three prerequisites: a compatible almost complex structure, a Morse function with
distinct critical values, and Smale's perturbation theorem for a fixed metric.
-/

namespace ImplicitAtlas.Impl.Full.MC.MorseSmaleGenericity

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X),
      GoodPairStatement M := by
  intro E _ _ X _ _ M
  obtain ⟨J⟩ := CompatibleAlmostComplex.proved E X M
  obtain ⟨f, hf, hinj⟩ := MorseFunctionExistence.proved E X M
  exact SmaleTransversality.proved E X M J f hf hinj

end ImplicitAtlas.Impl.Full.MC.MorseSmaleGenericity
