import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Basic

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

/-- **PR_ANALYSIS_EL2-ELL-NORM** · formal target of the sub-card (Pardon, arXiv:1309.2370v6, B.5.2, C.4, C.5). -/
theorem verify_PR_ANALYSIS_EL2_ELL_NORM :
    ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
      (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
        LocalOperatorsCompatible B ∧ BanachRealizationExists B k ∧
          PointEvaluationsExist B k ∧ ContinuousExtensionExists B k :=
  normalizationInfrastructure
