import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformFamilySplit
import ImplicitAtlas.Specs.Full.EL.FloerPathKersProjectionBridge
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Assemble.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_GLUE_NAT_PATH_KERS_ASSEMBLE
    (h : FloerPathKersProjectionBridge) : FloerPathDeformKersStep :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Assemble.proved h
