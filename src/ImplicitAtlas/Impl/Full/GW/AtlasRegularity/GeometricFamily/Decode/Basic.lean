import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Assemble
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.Basic

/-!
# Decoding small zeros of the geometric family

`AtlasFamily.Decode` from the regularity and convergence of small zeros of the chart operator.
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Basic

theorem proved : ImplicitAtlas.Full.GW.AtlasFamily.Decode :=
  ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Assemble.main
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Regular.Basic.proved
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.Basic.proved

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Basic
