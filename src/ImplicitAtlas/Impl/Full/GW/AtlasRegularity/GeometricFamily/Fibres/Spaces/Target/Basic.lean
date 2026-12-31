import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresPieces
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Shared.Basic

/-! Pardon, Appendix B.4, Definition B.4.3. Combine the two local inputs with
the assembly theorem on the normalized geometric family. -/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Basic

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces.TargetSpacesExist :=
  ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Shared.Basic.proved.1
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Shared.Basic.proved.2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Basic
