import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Bounded.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.Bounded

theorem verify_pr_drm_bounded (R : Type) [CommRing R] : BoundedAboveProjectiveStatement R :=
  bounded_main R

end ImplicitAtlas.Full.DR.Bounded