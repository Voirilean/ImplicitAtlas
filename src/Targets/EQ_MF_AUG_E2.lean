import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains
import ImplicitAtlas.Impl.Full.EQ.MFAugE2.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

theorem verify_EQ_MF_AUG_E2 :
  AugmentedE2Statement :=
  @ImplicitAtlas.Full.EQ.MFAugE2.proved
