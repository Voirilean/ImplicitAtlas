import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Adjoint.Product

noncomputable section
open MeasureTheory Filter ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_SPEC_SELF_PRODUCT {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (C : ℝ → V →L[ℝ] V) (hC : ContDiff ℝ ∞ C)
    (hp : Function.Periodic C 1)
    (hsk : ∀ t x y, ⟪C t x, y⟫ = -⟪x, C t y⟫) :
    ∀ (u w : OrbitL2 V), IsOrbitDerivative u w →
      IsOrbitDerivative (mulLp C hC.continuous u)
        (mulLp C hC.continuous w +
          mulLp (deriv C) (hC.continuous_deriv Angular.one_le_smooth) u) :=
  weakSkewProduct C hC hp hsk
