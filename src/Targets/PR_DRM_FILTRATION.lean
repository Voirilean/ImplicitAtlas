import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Filtration.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

universe u

namespace ImplicitAtlas.Full.DR.Filtration

theorem verify_pr_drm_filtration (R : Type) [CommRing R] :
    FreeFiltrationKProjectiveStatement.{u} R :=
  freeFiltration_main R

end ImplicitAtlas.Full.DR.Filtration