import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Basic

/-- Compact normalization elliptic theory and Fredholm stability (B.5.2) -/
theorem verify_XT3_FA_ELL_COMPACT :
    ImplicitAtlas.Full.EL.CompactNormalizationAnalysis ∧ ImplicitAtlas.Full.EL.CompactPerturbationStable ∧
    ImplicitAtlas.Full.EL.FiniteDimensionalExtensionStable ∧ ImplicitAtlas.Full.EL.ClosedFiniteCodimRestrictionStable :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.proved
