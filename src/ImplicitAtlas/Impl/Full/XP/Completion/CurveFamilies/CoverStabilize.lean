import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRecover
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeForget

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {g n m : ℕ} {A : StableMarked g (n+m)}
    (R : Cfg g (n+m) A) (z : R.B) (Z : StableMarked g n)
    (hn : Z.val.curve.nodes = ∅)

theorem recover_stabilization (hg : stableRange g n) (h : recovers R z Z hn) :
    ∃ a : Stabilization (n := n) (r := m) (R.obj z).val, a.target = Z := by
  obtain ⟨hσ,e,he⟩ := h
  let N := normalizeSmooth Z.val.curve hn
  let H := (Bridge.νEquiv R z hσ).symm.trans (e.toEquiv.trans N.toEquiv)
  have hν (x : (R.Q z).Y) : H (R.νfib z x) = N (e x) := by
    change N (e ((Bridge.νEquiv R z hσ).symm (Bridge.νEquiv R z hσ x))) = _
    rw [Equiv.symm_apply_apply]
  let i : MarkedCurve.Iso (dropAux (n := n) (r := m) (R.obj z).val) Z.val :=
    { lift := e
      hom := H
      hom_ν := hν
      hom_mark := fun j => by
        change H (R.fmark z (Fin.castAdd m j)) = Z.val.mark j
        rw [← Bridge.marked_pre,hν,he]
        exact N.apply_symm_apply _ }
  exact ⟨⟨hg,Z,i.hom,Contraction.iso i⟩,rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
