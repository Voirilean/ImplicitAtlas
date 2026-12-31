import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Shared.Basic

/-- Local norm realizations and the geometric cover used in Pardon, Definition B.4.3. -/
theorem proved :
    ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces.Pieces ∧
    ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces.Cover :=
  ⟨ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Basic.proved,
   ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Basic.proved⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Shared.Basic
