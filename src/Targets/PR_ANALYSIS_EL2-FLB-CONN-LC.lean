import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLB_CONN_LC :
    ∀ F : FloerCylinderInput,
      Nonempty (FloerConnectionData F) ∧
        (∀ (C C' : FloerConnectionData F) (s : ℝ) (a : F.target.M) (y : F.target.E),
          y ∈ (F.localChart a).target → C.lc s a y = C'.lc s a y) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.leviCivita_exists_unique
