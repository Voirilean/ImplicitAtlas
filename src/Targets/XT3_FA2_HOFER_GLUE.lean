import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_GLUE :
    FloerGluingExistence ∧ (∀ h : FamilyDet.PathLifting, FloerGluingSystem h) :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.proved
