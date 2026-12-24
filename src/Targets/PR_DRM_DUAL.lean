import ImplicitAtlas.Specs.Full.DR.DerivedHom
import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Dual.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.Dual

theorem verify_pr_drm_dual (R : Type) [CommRing R] :
    DualRepresentativeStatement R ∧ fieldDuality :=
  dual_main R

end ImplicitAtlas.Full.DR.Dual