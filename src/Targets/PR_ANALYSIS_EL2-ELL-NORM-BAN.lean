import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Banach.Basic

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

theorem verify_PR_ANALYSIS_EL2_ELL_NORM_BAN :
  ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
      BanachRealizationExists B k ∧ PointEvaluationsExist B k :=
  banach_and_points
