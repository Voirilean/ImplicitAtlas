import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_pr_analysis_dm2_charts_smooth_univ :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) ∧
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.exists_unique_classification
