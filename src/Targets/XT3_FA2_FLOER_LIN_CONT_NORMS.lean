import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerLinearizationContinuitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_LIN_CONT_NORMS :
    FloerGeometricTrivializationNormsContinuous :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.proved
