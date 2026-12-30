import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSurface
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeMatch

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {g n G m : ℕ} {A : StableMarked G (n+m)}
    (R : Cfg G (n+m) A) (z : R.B) (Z : StableMarked g n)
    (hn : Z.val.curve.nodes = ∅)

def recovers : Prop :=
  (∀ j, R.σ z j ≠ 0) ∧ ∃ e : (R.Q z).Y ≃ₘ^ω⟮𝓘(ℂ,ℂ),𝓘(ℂ,ℂ)⟯ Z.val.curve.N,
    ∀ j : Fin n, e ((R.Q z).f (show Fib R.S (R.t z) from R.q (Fin.castAdd m j))) =
      (normalizeSmooth Z.val.curve hn).symm (Z.val.mark j)

theorem smooth_normalization (hn : Z.val.curve.nodes = ∅) : ConnectedSpace Z.val.curve.N := by
  letI := Z.val.curve.connected
  let e := normalizeSmooth Z.val.curve hn
  exact e.symm.surjective.connectedSpace e.symm.continuous

theorem smooth_sewn (hσ : ∀ j, R.σ z j ≠ 0) : (R.obj z).val.curve.nodes = ∅ := by
  apply Subset.antisymm _ (empty_subset _)
  rintro x ⟨u,v,hne,hu,hv⟩
  exact False.elim (hne ((Bridge.νEquiv R z hσ).injective (hu.trans hv.symm)))

theorem recover_genus (h : recovers R z Z hn) : G = g := by
  obtain ⟨hσ,e,_⟩ := h
  have hs := smooth_sewn R z hσ
  have h₁ := geometricGenus (R.obj z) hs (smooth_normalization (R.obj z) hs)
  have h₂ := geometricGenus Z hn (smooth_normalization Z hn)
  change Module.finrank ℚ (VFC.HQ 1 (R.Q z).Y) / 2 = G at h₁
  rw [WT.finrank_HQ_congr e.toHomeomorph] at h₁
  exact h₁.symm.trans h₂

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
