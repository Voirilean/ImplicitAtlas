import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_pr_analysis_dm2_asm_isomprop :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) →
    ∀ W : MarkedCurve.Iso (F.obj b).val (F.obj b).val → Set (F.T × F.T),
      (∀ γ, IsOpen (W γ)) →
      (∀ γ x, ((F.realise b x).val, (F.realise b (γ.hom x)).val) ∈ W γ) →
      ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧ ∀ a ∈ V, ∀ c ∈ V,
        ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
          ∃ γ : MarkedCurve.Iso (F.obj b).val (F.obj b).val,
            ∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W γ :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Basic.isom_proper
