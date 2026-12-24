import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular.Basic

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Angular

theorem verify_PR_ANALYSIS_EL2_ASY_ANG {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (J : V →ₗ[ℝ] V) :
    ImplicitAtlas.Full.EL.OrbitDomainDense V ∧ ImplicitAtlas.Full.EL.AngularModes J :=
  ⟨orbitDomainDense V, angularModes J⟩
