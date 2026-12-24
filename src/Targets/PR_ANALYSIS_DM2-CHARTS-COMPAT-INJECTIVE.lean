import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Injective.Basic

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Full.XP

/-- PR_ANALYSIS_DM2-CHARTS-COMPAT-INJECTIVE: Deligne–Mumford 1969 §1 Prop. (1.5). -/
theorem verify_pr_analysis_dm2_charts_compat_injective (g n : ℕ)
    (P : CurveFamilyData g n) (Q : CurvePatch g n) (hQ : ImplicitAtlas.Full.WT.HolomorphicPatch Q)
    (b : P.B) (c : Q.B) (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val)
    (L : LocalClassification P (Q.toData hQ) b c e) :
    ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L.U ∧ Set.InjOn L.f V :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Injective.Basic.f_injective_near_c
    g n P Q hQ b c e L

end ImplicitAtlas.Full.XP