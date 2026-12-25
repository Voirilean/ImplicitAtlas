import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Basic

/-- SectionExpAnalysis: compact-normalization exponential charts (B.1.6, B.5.1, C.1.8-9, C.3) -/
theorem verify_XT3_FA_SECEXP :
    ImplicitAtlas.Full.EL.SectionExpAnalysis :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.proved
