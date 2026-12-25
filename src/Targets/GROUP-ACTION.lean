import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.GroupAction.Basic

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore

/-- From the local classification of the family, the automorphism group of the central fibre acts
holomorphically and equivariantly on an open neighbourhood of the centre. -/
theorem verify_pr_analysis_dm2_charts_smooth_asm_group_action :
    ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes = ∅ →
    ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅) →
    Nonempty (MarkedCurve.Iso (F.obj b).val A.val) →
    (∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) ∧
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V)) →
    ∃ (V : Set F.B) (hV : IsOpen V) (hVb : b ∈ V) (Pc : PatchCore g n),
      Pc.toCurveFamilyData = ImplicitAtlas.Full.DM.Impl.Deformation.restrictData F V hV ∧
      Nonempty (MarkedCurve.Iso (Pc.obj Pc.centre).val A.val) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.GroupAction.patchCore_of_univ