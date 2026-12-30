import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverBackdrop

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)

open Metric
abbrev Site := Spots C.m C.δ r

def pane (l : Site C) (z : ℂ) := backdrop C b i ((window (centres C l)).symm z)

theorem pane_inside (hb : buffered (centres C) C.ρ) {l : Site C}
    (hl : ∀ k, l ≠ Sum.inr (Sum.inl k)) {z : ℂ} (hz : z ∈ ball 0 (2*C.ρ)) :
    (window (centres C l)).symm z ∈ bodyZone C b := by
  unfold bodyZone
  rw [(C.Q b).f_source]
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  rw [half_window] at hk
  obtain ⟨w,hw,he⟩ := hk
  have hw' : ‖w‖ ≤ 2*C.ρ := (mem_closedBall_zero_iff.mp hw).trans (by linarith [C.H.pos])
  exact hl (k.1.val,k.2) (window_eq hb (mem_ball_zero_iff.mp hz).le hw'
    (k := Sum.inr (Sum.inl (k.1.val,k.2))) he.symm).1

theorem pane_cont (hb : buffered (centres C) C.ρ) {l : Site C}
    (hl : ∀ k, l ≠ Sum.inr (Sum.inl k)) : ContinuousOn (pane C b i l) (ball 0 (2*C.ρ)) :=
  (backdrop_cont C b i).comp ((window (centres C l)).continuousOn_symm.mono
    (ball_subset_closedBall.trans (hb.1 l))) (fun _ hz => pane_inside C b hb hl hz)

theorem pane_inj (hb : buffered (centres C) C.ρ) {l : Site C}
    (hl : ∀ k, l ≠ Sum.inr (Sum.inl k)) : InjOn (pane C b i l) (ball 0 (2*C.ρ)) := by
  intro z hz w hw h
  exact (window (centres C l)).symm.injOn (hb.1 l (ball_subset_closedBall hz))
    (hb.1 l (ball_subset_closedBall hw)) (backdrop_inj C b i
      (pane_inside C b hb hl hz) (pane_inside C b hb hl hw) h)

theorem pane_mark (hb : buffered (centres C) C.ρ) {l : Site C}
    (hl : ∀ k, l ≠ Sum.inr (Sum.inl k)) {z : ℂ} (hz : z ∈ ball 0 (2*C.ρ))
    {a : Fin r} (ha : pane C b i l z = q a) : l = Sum.inr (Sum.inr a) ∧ z = 0 := by
  have hm : C.q a ∈ bodyZone C b := (C.ν_mark b a).1
  have ht := backdrop_inj C b i (pane_inside C b hb hl hz) hm
    (ha.trans (identify_mark C b i a).symm)
  have hh : ‖(0 : ℂ)‖ ≤ 2*C.ρ := by rw [norm_zero];linarith [C.H.pos]
  apply window_eq hb (mem_ball_zero_iff.mp hz).le hh
  rw [window_self]
  exact ht

theorem pane_boundary (hb : buffered (centres C) C.ρ) {l : Site C}
    (hl : ∀ k, l ≠ Sum.inr (Sum.inl k)) {z : ℂ} (hz : ‖z‖ = C.ρ/2) :
    pane C b i l z ∉ backdrop C b i '' screen C := by
  have hz' : ‖z‖ < 2*C.ρ := by linarith [C.H.pos]
  rintro ⟨x,hx,he⟩
  have h := backdrop_inj C b i (screen_sub C b hx)
    (pane_inside C b hb hl (mem_ball_zero_iff.mpr hz')) he
  have hh := (outside_window hb (show C.ρ/2 ≤ 2*C.ρ by linarith [C.H.pos])
    l hz'.le).mp (h ▸ hx)
  exact (lt_irrefl _) (hz ▸ hh)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
