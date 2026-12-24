import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Adjoint.Abstract

noncomputable section
open MeasureTheory Filter ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic
open scoped ContDiff Manifold RealInnerProductSpace Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral

theorem verify_PR_ANALYSIS_EL2_ASY_SPEC_SELF_ABSTRACT {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (C K : ℝ → V →L[ℝ] V) (hC : ContDiff ℝ ∞ C)
    (hp : Function.Periodic C 1) (hK : Continuous K)
    (hsq : ∀ t x, C t (C t x) = -x)
    (hsk : ∀ t x y, ⟪C t x, y⟫ = -⟪x, C t y⟫)
    (hmix : ∀ t x y, ⟪K t x, C t y⟫ = -⟪x, deriv C t y + C t (K t y)⟫)
    (hdense : OrbitDomainDense V)
    (A : OrbitOperator V) (hA : ∀ u : ↥(orbitH1 V), A u =
      mulLp C hC.continuous (Angular.der u - mulLp K hK u.val)) :
    OrbitSelfAdjoint A :=
  selfAdjointOfCoefficients C K hC hp hK hsq hsk hmix hdense A hA
