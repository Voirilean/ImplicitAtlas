import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.KSChart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Orbits

/-! Local classification gives the continuity of the class map for every analytic family. -/
noncomputable section
open scoped Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
variable {g n : ℕ}

theorem analytic_base (hg : stableRange g n) (Q : CurveFamilyData g n) :
    letI := WT.dmTopology g n
    Continuous (fun b => DMcoarsePoint (markedRelation g n) (Q.obj b)) := by
  letI := WT.dmTopology g n
  apply continuous_iff_continuousAt.mpr
  intro b
  obtain ⟨P,hP,c,hc,⟨e⟩⟩ := KSChart.exists_chart g n hg (Q.obj b)
  obtain ⟨L⟩ := KSChart.classify g n hg (P.toData hP.1) c hc Q b e
  have hf : ContinuousAt L.f b := L.holBase.continuousOn.continuousAt (L.isOpen.mem_nhds L.mem)
  apply ((continuous_dmTopology_base g n P hP.1).continuousAt.comp hf).congr
  filter_upwards [L.isOpen.mem_nhds L.mem] with y hy
  obtain ⟨i,_⟩ := L.fibre y hy
  exact (DMcoarsePoint_eq _ (P.obj (L.f y)) (Q.obj y)).mpr
    (markedIso_iff_nonemptyIso.mpr ⟨i.symm⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
