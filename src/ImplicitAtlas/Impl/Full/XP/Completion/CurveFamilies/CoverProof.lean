import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRecoverRecord
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverStabilize

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

theorem prove_record {g n : ℕ} (hg : stableRange g n) (r d : ℕ) : one_record g n r d := by
  intro Γ C hρ he hb F _ V W s hV c h
  obtain ⟨U,hU,G,m,A,R,K,hK,hu⟩ := recover_record C V W s c hb he hρ hV h
  by_cases hG : G = g
  · subst G
    refine ⟨U,hU,m,R.data,K,hK,?_⟩
    intro b hb' x hx
    obtain ⟨z,hz,Z,hn,rfl,hr⟩ := hu b hb' x hx
    obtain ⟨a,ha⟩ := recover_stabilization R z Z hn hg hr
    exact ⟨z,hz,a,congrArg (DMcoarsePoint _) ha⟩
  obtain ⟨_,_,Z,_⟩ := h
  obtain ⟨S,_⟩ := buffered_cfg g n hg Z
  refine ⟨U,hU,0,S.data,∅,isCompact_empty,?_⟩
  intro b hb' x hx
  obtain ⟨z,_,Z',hn,_,hr⟩ := hu b hb' x hx
  exact False.elim (hG (recover_genus R z Z' hn hr))

theorem via_records : ImplicitAtlas.Full.DM.CurveFamilies :=
  after_records fun _ _ hg _ r _ d _ _ _ => prove_record hg r d

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
