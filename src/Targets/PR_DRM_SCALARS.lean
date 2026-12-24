import ImplicitAtlas.Specs.Full.DR.ExtensionOfScalars
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Scalars.Result

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.DR.Scalars

theorem verify_pr_drm_scalars (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    DerivedTensorComparisonStatement R S :=
  scalars_main R S

end ImplicitAtlas.Full.DR.Scalars