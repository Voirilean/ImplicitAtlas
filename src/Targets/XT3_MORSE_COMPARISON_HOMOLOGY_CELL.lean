import ImplicitAtlas.Specs.Full.MC.MorseCellFiltration
import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.CellAlgebra

open CategoryTheory
open scoped Classical Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.MC
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem verify_XT3_MORSE_COMPARISON_HOMOLOGY_CELL :
    ∀ (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (P : Type) [Fintype P] (ind : P → ℤ), (∀ p, 0 ≤ ind p) →
      ∀ (C : CellFiltration K ind) (D : RigidTrajectoryData P ind),
      (∀ (k : ℕ) (q : {p : P // ind p = ((k + 1 : ℕ) : ℤ)}),
        ∃ b ∈ C.F (k + 1) (k + 1), ∃ w ∈ C.F k k,
          (K.d (k + 1) k).hom (C.cell (k + 1) q) =
            (∑ p : {p : P // ind p = (k : ℤ)}, reverseCount D q.1 p.1 • C.cell k p) +
              (K.d (k + 1) k).hom b + w) →
      ∃ hc : CancellationStatement D, ∀ n : ℕ,
        Nonempty (↥((Comparison.down D hc).homology n) ≃+ ↥(K.homology n)) :=
  ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.CellAlgebra.proved
