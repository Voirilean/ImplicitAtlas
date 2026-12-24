import ImplicitAtlas.Specs.Full.DR.DerivedHom
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Pairing.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.Pairing

theorem verify_pr_drm_pairing (R : Type) [CommRing R] :
    DualProjectionNaturalStatement R ∧ FreeHomComparisonStatement R :=
  pairing_main R

end ImplicitAtlas.Full.DR.Pairing