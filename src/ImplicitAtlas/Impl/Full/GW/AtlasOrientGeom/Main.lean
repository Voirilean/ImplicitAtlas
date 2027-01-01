import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.Assemble
import ImplicitAtlas.Impl.Full.GW.SmoothOrientSignRebase.Main

/-!
# Target Entry Point for `XT3_GW_ATLAS_ORIENT_GEOM`

Instantiates `AtlasOrientGeom.proved_of_rebase` with merged
`ImplicitAtlas.Impl.Full.GW.SmoothOrientSignRebase.Main.proved`
(`XT3_GW_REG_SMOOTH_ORIENT_SIGN_REBASE`), delivering `proved : AtlasOrientGeomStatement`
which unifies with `verify_XT3_GW_ATLAS_ORIENT_GEOM` by `isDefEq` without importing `Targets.*`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.Main

/-- Target theorem for `XT3_GW_ATLAS_ORIENT_GEOM`. -/
theorem proved : AtlasOrientGeomStatement :=
  proved_of_rebase (@ImplicitAtlas.Impl.Full.GW.SmoothOrientSignRebase.Main.proved)

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.Main
end
