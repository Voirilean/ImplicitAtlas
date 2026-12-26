import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_ALG :
    FloerConjugationFrameIndependent ∧ FloerComparisonCriteria :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.proved
