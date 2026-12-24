import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Full.XP

/-- PR_ANALYSIS_DM2-CHARTS-COMPAT-BIHOLO: Deligne–Mumford 1969 §1 Prop. (1.5), Pardon (B.1.3). -/
theorem verify_pr_analysis_dm2_charts_compat_biholo (g n : ℕ) (P : CurveFamilyData g n)
    (Q : CurvePatch g n) (hQ : ImplicitAtlas.Full.WT.HolomorphicPatch Q) (b : P.B) (c : Q.B)
    (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val) (L : LocalClassification P (Q.toData hQ) b c e) :
    ∃ (gb : PartialHomeomorph Q.B P.B) (w : PartialHomeomorph Q.T P.T),
      c ∈ gb.source ∧ gb.source ⊆ L.U ∧ Set.EqOn (⇑gb) L.f gb.source ∧
      w.source = Q.F.proj ⁻¹' gb.source ∧ w.target = P.F.proj ⁻¹' gb.target ∧
      Set.EqOn (⇑w) L.u w.source ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω gb gb.source ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω gb.symm gb.target ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω w w.source ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω w.symm w.target :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic.local_inverse
    g n P Q hQ b c e L

end ImplicitAtlas.Full.XP