import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Full.XP

/-- PR_ANALYSIS_DM2-CHARTS-COMPAT-PROJ-OPEN: Deligne–Mumford 1969 §1 Lem. (1.4). -/
theorem verify_pr_analysis_dm2_charts_compat_proj_open (g n : ℕ) (Q : CurveFamilyData g n) :
    IsOpenMap Q.F.proj :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic.proj_isOpenMap
    g n Q

end ImplicitAtlas.Full.XP