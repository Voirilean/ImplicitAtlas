import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Witness.Basic

open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

theorem verify_XT3_FLOER_AUG_BDRY_ALG :
  Nonempty (BoolStrata Unit) ∧
    Nonempty (BoolStrata {T : Finset (Fin 2) // T ≠ Finset.univ}) ∧
    ¬ Nonempty (BoolStrata (Fin 2)) :=
  ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Witness.proved
