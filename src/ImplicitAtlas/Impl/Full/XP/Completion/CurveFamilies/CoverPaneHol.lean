import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCylinder
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPane

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


theorem window_hol {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ,ℂ) ω N] (x : N) {z : ℂ} (hz : z ∈ (window x).target) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (window x).symm z := by
  have ht : z + chartAt ℂ x x ∈ (chartAt ℂ x).target := by
    change z + -(-(chartAt ℂ x x)) ∈ (chartAt ℂ x).target at hz
    simpa only [neg_neg] using hz
  have hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (chartAt ℂ x).symm (z + chartAt ℂ x x) := (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (x := x)).contMDiffAt
    ((chartAt ℂ x).open_target.mem_nhds ht)
  rw [show ((window x).symm : ℂ → N) = (chartAt ℂ x).symm ∘ fun w : ℂ =>
    w + chartAt ℂ x x from funext (window_inv x)]
  exact hh.comp z (contDiff_id.add contDiff_const).contMDiff.contMDiffAt

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)

open Metric

theorem pane_hol (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (l : Site C) {z : ℂ} (hz : z ∈ ringDomain (C.ρ/2) (2*C.ρ)) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (pane C b i l) z := by
  have hs : (window (centres C l)).symm z ∈ screen C :=
    (outside_window hb (by linarith [C.H.pos]) l hz.2.le).mpr hz.1
  exact (backdrop_hol C b i (screen_sub C b hs) (screen_outer C he hs)).comp z
    (window_hol _ (hb.1 l (mem_closedBall_zero_iff.mpr hz.2.le)))

theorem mark_pane_hol (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (a : Fin r) {z : ℂ} (hz : z ∈ ball 0 (2*C.ρ)) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (pane C b i (Sum.inr (Sum.inr a))) z := by
  let l : Site C := Sum.inr (Sum.inr a)
  have hx := pane_inside C b hb (l := l) (by simp [l]) hz
  have ho : (window (centres C l)).symm z ∈ C.S.O := by
    have hbuf : buffered (spots C.S.p C.br C.q) C.S.ρ := he.symm ▸ hb
    apply round_other hbuf (Sum.inr a)
    rw [he]
    exact ⟨z,ball_subset_closedBall hz,rfl⟩
  exact (backdrop_hol C b i hx ho).comp z (window_hol _ (hb.1 l (ball_subset_closedBall hz)))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
