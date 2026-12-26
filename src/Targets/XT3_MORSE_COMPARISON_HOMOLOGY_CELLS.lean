import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Specs.Full.MC.MorseCellFiltration
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Proof

open CategoryTheory
open scoped Classical Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem verify_XT3_MORSE_COMPARISON_HOMOLOGY_CELLS :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f),
      IsMorseSmale F → ∀ (I A : Type) [Fintype I] (lab : I → X × A) (e : I ≃ ↥(criticalLocus E f)),
      (∀ i, (lab i).1 = (e i).val) → (∀ i j, (lab i).2 = (lab j).2) →
      ∃ C : CellFiltration (Comparison.chains X ℤ) (vertexIndex E f lab),
      ∃ ε : ∀ q p : I, vertexIndex E f lab q - vertexIndex E f lab p = 1 →
          MorseSpace J f 0 A (lab q) (lab p) → ℤ,
        (∀ q p h u, ε q p h u = 1 ∨ ε q p h u = -1) ∧
        ∀ (k : ℕ) (q : {i : I // vertexIndex E f lab i = ((k + 1 : ℕ) : ℤ)}),
          ∃ b ∈ C.F (k + 1) (k + 1), ∃ w ∈ C.F k k,
            ((Comparison.chains X ℤ).d (k + 1) k).hom (C.cell (k + 1) q) =
              (∑ p : {i : I // vertexIndex E f lab i = (k : ℤ)},
                (∑ᶠ u : MorseSpace J f 0 A (lab q.1) (lab p.1),
                  ε q.1 p.1 (by have h1 := q.2; have h2 := p.2; omega) u) • C.cell k p) +
              ((Comparison.chains X ℤ).d (k + 1) k).hom b + w :=
  ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.proved
