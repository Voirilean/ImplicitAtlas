import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Residue.Basic

open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

theorem verify_XT3_FLOER_AUG_BDRY_RES :
  ∀ (R : Type) [CommRing R] (V : Type) [PartialOrder V] [Fintype V],
    ResidueStatement R V ∧ ResidueClassStatement R V ∧ TopConeStatement R V :=
  @ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Residue.proved
