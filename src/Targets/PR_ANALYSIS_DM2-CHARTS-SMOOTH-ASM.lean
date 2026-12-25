import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_pr_analysis_dm2_charts_smooth_asm :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    (∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    ∃ (F : CurveFamilyData g n) (b : F.B),
      (∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅) ∧
      Nonempty (MarkedCurve.Iso (F.obj b).val A.val)) →
    (∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) ∧
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V)) →
    ∃ P : CurvePatch g n, VersalPatch P ∧ DMcoarsePoint (markedRelation g n) A ∈ Set.range P.base :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.versalPatch_of_family
