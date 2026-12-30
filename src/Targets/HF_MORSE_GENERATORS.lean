import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Specs.Full.HF.MorseEquivariantSubatlas
import ImplicitAtlas.Specs.Full.HF.MorseFixedBranch
import ImplicitAtlas.Impl.Full.HF.SmallMorseGenerators.Main

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

theorem verify_HF_MORSE_GENERATORS :
  HamiltonianFloerSplit.CappedGeometryAll →
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [ConnectedSpace X]
    (M : GW.ClosedSymplectic E X) (J₀ : MC.CompatibleJ M) (H₀ : X → ℝ)
    (F : MC.GradientFlow J₀ H₀), MC.IsMorseSmale F → MC.IsMorse E H₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
      ∃ (H : Hamiltonian M) (flow : Flow H),
        AutonomousMorseInput (smallMorse H₀ ε) H flow ∧
        ∀ (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ), ChernPeriod D M c →
          ∀ (T : TriangleChart) (hT : TriangleStatement X),
            ∃ (capIso : capChangeGroup X ≃+ sphereGroup D x)
              (e : P_H D H x ≃ morseGenerator
                {p | p ∈ MC.criticalLocus E (smallMorse H₀ ε) ∧ Joined x p} (sphereGroup D x)),
              (∀ p, p.val.base.loop = fun _ => (e p).1.val) ∧
              (∀ p, (e p).2 = 0 → ∃ u : Cap p.val.base.loop,
                capClass D u = p.val.cap ∧ ∀ z : CappingDisk, u.val z = (e p).1.val) ∧
              (∀ a p q, Recaps D a p.val q.val ↔
                (e p).1 = (e q).1 ∧ (e q).2 = a + (e p).2) ∧
              (∀ (a : capChangeGroup X) (p q : P_H D H x), Recaps D (capIso a) p.val q.val ↔
                Recapped a (toANOrbit D T hT p) (toANOrbit D T hT q)) ∧
              (∀ p, conleyZehnder D flow p
                ((MC.morseIndex E H₀ (e p).1.val : ℤ) + 2*c (e p).2)) ∧
              ∀ (n : ℕ) (σ : AN.FloerHamiltonianSimplex M.symp n),
                IsAutonomousSimplex J₀ (smallMorse H₀ ε) σ →
                ∃ (V : MorseVertexLabeling (smallMorse H₀ ε) σ)
                  (orbit : ∀ v, σ.Orbit v ≃ P_H D H x),
                  ∀ v p, HEq p (toANOrbit D T hT (orbit v p)) ∧
                    (V.label v p).1.val = (e (orbit v p)).1.val ∧
                    capIso (V.label v p).2 = (e (orbit v p)).2 :=
  ImplicitAtlas.Full.HF.SmallMorseGenerators.smallMorseGenerators

end
