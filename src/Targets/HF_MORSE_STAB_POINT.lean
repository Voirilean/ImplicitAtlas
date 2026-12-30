import ImplicitAtlas.Specs.Full.HF.MorseEquivariantSubatlas
import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch
import ImplicitAtlas.Impl.Full.HF.MorseStabPoint.Main

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

theorem verify_HF_MORSE_STAB_POINT :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
    (J : MC.CompatibleJ M) (f : X → ℝ) (H : Hamiltonian M) (F : Flow H),
    AutonomousMorseInput f H F →
    ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n), IsAutonomousSimplex J f σ →
    ∀ (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)),
      InvariantStabilizingPointStatement (σ := σ) (γm := γm) (γp := γp) :=
  ImplicitAtlas.Full.HF.MorseStabPoint.invariantStabilizingPoint

end
