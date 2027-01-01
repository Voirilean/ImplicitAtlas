import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmParts
import ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.Main

theorem verify_XT3_GW_REG_FAMILY_FREDHOLM_ASSEMBLE :
    ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.NearbyIndex →
    ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.CentralSurjective →
    ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Stabilization →
    ImplicitAtlas.Full.GW.AtlasFamily.Fredholm :=
  @ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.Main.proved
