import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerLinearizationContinuitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_LIN_CONT_OPER :
    FloerGeometricTrivializationOperatorContinuous :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.proved
