import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Psi.Basic

open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

theorem verify_XT3_FLOER_AUG_BDRY_PSI :
  ∀ (R : Type) [CommRing R] (S : Type) [PartialOrder S] [Fintype S], CellPsiStatement R S :=
  @ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Psi.proved
