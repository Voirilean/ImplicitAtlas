import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodalFamily
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Assembly.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Uniqueness.Basic

/-! The local analytic problem left by the nodal chart construction. -/
noncomputable section
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem nodalChart
    (h : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (F.obj b).val.curve.nodes.Nonempty → KSInjective F b →
      ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
        Nonempty (LocalClassification F Q b c e)) :
    ∀ g n, stableRange g n → ∀ B : StableMarked g n, B.val.curve.nodes.Nonempty →
      ∃ P : CurvePatch g n, VersalPatch P ∧ DMcoarsePoint _ B ∈ range P.base := by
  intro g n hg B hn
  apply Assembly.versalPatch_of_family g n hg B hn nodalKS
  intro k m hk F b hb hKS Q c e
  exact ⟨h k m hk F b hb hKS Q c e,
    Universality.Uniqueness.classification_germ_unique_nodal k m hk F b hb hKS Q c e⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
