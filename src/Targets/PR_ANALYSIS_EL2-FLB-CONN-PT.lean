import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Pointwise.Basic

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_CONN_PT :
    ∀ (F : FloerCylinderInput) (C : FloerConnectionData F) (z : ℝ × ℝ)
      (a : F.target.M) (y : F.target.E), y ∈ (F.localChart a).target →
      DifferentiableAt ℝ (F.fieldAt z a) y ∧
        DifferentiableAt ℝ (F.complexAt z.2 a) y ∧
        (∀ w, F.complexAt z.2 a y (F.complexAt z.2 a y w) = -w) ∧
        C.PreservesJ z.2 a y :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.pointwise_identities
