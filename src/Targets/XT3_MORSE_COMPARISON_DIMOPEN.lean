import ImplicitAtlas.Specs.Full.MC.SmallHamiltonian
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_DIMOPEN :
    ∀ (Y : Type) [TopologicalSpace Y] (m : ℕ) (A : TopologicalManifoldWithCorners Y m)
      (K : Set Y) (B : TopologicalManifoldWithCorners ↥K m), SameDimensionOpenStatement Y m A K B :=
  ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.proved
