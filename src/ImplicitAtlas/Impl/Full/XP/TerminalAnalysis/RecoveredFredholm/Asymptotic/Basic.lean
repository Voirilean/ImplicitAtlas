import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.ExpChart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport.Basic

/-!
# The analytic statements for the Fredholm package

Angular modes, the main end analysis (spectrum, exponential chart, exponential decay) and the
interior estimate, assembled.
-/

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic

/-- Pardon B.5.2, C.1.6 and C.11. -/
theorem asymptoticAnalysis : AsymptoticAnalysis := by
  refine ⟨fun J => Angular.angularModes J, ?_, Estimate.interiorEstimateClaim⟩
  intro E _ _ F _ I hI M _ _ _ _ V _ _ _ σ J H γ G
  have hb := Transport.transportBijective I hI G
  refine ⟨Spectral.spectralClaim I hI G hb, ExpChart.expChart I hI G hb, fun hV => ?_⟩
  haveI := hV
  exact Decay.decayClaim I hI G

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
