import ImplicitAtlas.Specs.Full.EQ.MFPLTriCoreFlags
import ImplicitAtlas.Impl.Full.EQ.MFPLFlagPartition.Main

open ImplicitAtlas.Full.EQ.MFPLTriCore

theorem verify_EQ_MF_PL_FLAG_PARTITION : RayExit → FlagGeometry → OpenPartition :=
  @ImplicitAtlas.Full.EQ.MFPLFlagPartition.proved
