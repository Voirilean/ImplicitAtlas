import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_ELL_ROWS :
    CylindricalEllipticAnalysis ∧ WeightedInclusionStatement ∧ LinearizedPerturbationAnalysis ∧
      EllipticFredholmComparison :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.proved
