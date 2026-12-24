import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Existence.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.Existence

theorem verify_pr_drm_exists (R : Type) [CommRing R] : ModelExistsStatement R :=
  modelExists_main R

end ImplicitAtlas.Full.DR.Existence