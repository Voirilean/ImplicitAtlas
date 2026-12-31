import ImplicitAtlas.Specs.Full.GW.AtlasPlumbing
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Basic

theorem proved : ImplicitAtlas.Full.GW.AtlasFamily.Plumbing :=
  ImplicitAtlas.Full.GW.AtlasPlumbing.reduce
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Tube.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Core.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic.proved

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Basic
