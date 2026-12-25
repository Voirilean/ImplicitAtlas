import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Compat.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Banach.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-!
# The analysis infrastructure of the compact normalization

Assembly of the compatibility of the local operators, the Banach realizations with bounded point
values, and the bounded extension of `∇^{0,1}`.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization

open ImplicitAtlas.Full.EL

/-- **PR_ANALYSIS_EL2-ELL-NORM.**  The first four conjuncts of the compact normalization
analysis. -/
theorem normalizationInfrastructure :
    ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
      (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
        LocalOperatorsCompatible B ∧ BanachRealizationExists B k ∧
          PointEvaluationsExist B k ∧ ContinuousExtensionExists B k := by
  intro Surf A ι _ _ _ B k hk
  have h := banach_and_points Surf A ι B k hk
  exact ⟨localOperators_compatible Surf A ι B, h.1, h.2, continuous_extension Surf A ι B k hk⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
