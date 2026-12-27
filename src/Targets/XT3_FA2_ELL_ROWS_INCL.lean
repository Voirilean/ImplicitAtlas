import ImplicitAtlas.Specs.Full.EL.WeightedInclusion
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_ELL_ROWS_INCL :
    PullbackNormBound → WeightedInclusionStatement :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.proved
