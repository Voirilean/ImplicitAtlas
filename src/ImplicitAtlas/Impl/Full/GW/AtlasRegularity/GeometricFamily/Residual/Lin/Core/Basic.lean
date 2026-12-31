import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Expression
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Reduction

/-! Pardon (B.6.3), the contribution from one fixed compact disk. -/
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Basic

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyResidual.LinearCoreBound :=
  reduce movingPoints disk_expression

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Basic
