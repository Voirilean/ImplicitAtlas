import ImplicitAtlas.Specs.Full.DR.DerivedHom
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.HomIndependence.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.HomIndependence

theorem verify_pr_drm_hom (R : Type) [CommRing R] :
    HomModelIndependenceStatement R ∧ HomShiftNaturalityStatement R :=
  homotopy_main R

end ImplicitAtlas.Full.DR.HomIndependence