import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFSaturate.Main

open CategoryTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

theorem verify_EQ_MF_SATURATE : ImplicitAtlas.Full.EQ.SaturatedExtension :=
  ImplicitAtlas.Full.EQ.MFSat.saturatedExtension
