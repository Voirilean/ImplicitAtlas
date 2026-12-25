import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.Basic

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_NORM :
  (∀ x : FloerOperatorDatum, Nonempty (FloerNormChoice x.raw)) ∧ FloerTransitionLaw :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.floerNormTransition
