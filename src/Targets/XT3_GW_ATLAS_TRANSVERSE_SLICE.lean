import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.TransverseSlice.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon Lemma 9.2.7 · 浸入点附近的横截切片 -/
theorem verify_XT3_GW_ATLAS_TRANSVERSE_SLICE :
    TransverseSliceStatement :=
  ImplicitAtlas.Impl.Full.GW.TransverseSlice.Main.proved
