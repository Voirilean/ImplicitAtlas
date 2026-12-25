import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore

/-- Restriction of a patch core to an invariant open subset of its base on which the action is full. -/
theorem verify_pr_analysis_dm2_charts_smooth_asm_patchcore (g n : ℕ) (Pc : PatchCore g n) (V : Set Pc.B) (hV : IsOpen V)
    (hVc : Pc.centre ∈ V) (hinv : ∀ γ : Pc.G, ∀ x ∈ V, γ • x ∈ V)
    (hfull : ∀ b' ∈ V, ∀ c ∈ V, ∀ e : MarkedCurve.Iso (Pc.obj b').val (Pc.obj c).val,
      ∃! γ : Pc.G, γ • b' = c ∧
        ∀ x : (Pc.obj b').val.curve.C, γ • (Pc.realise b' x).val = (Pc.realise c (e.hom x)).val) :
    ∃ (Pc' : FullPatchCore g n),
      Pc'.toPatchCore.toCurveFamilyData =
        ImplicitAtlas.Full.DM.Impl.Deformation.restrictData Pc.toCurveFamilyData V hV ∧
      Pc'.G = Pc.G ∧
      ∃ y : Pc'.B, Nonempty (MarkedCurve.Iso (Pc'.obj y).val (Pc.obj Pc.centre).val) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.PatchCore.fullPatchCore_of_full_on_open g n Pc V hV hVc hinv hfull