import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverProjectionTest
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverWarp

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
  {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ,ℂ) ω T] {m : ℕ} (S : Setup T m) (s : S.B)

theorem matched_pane (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (l : Fin C.m) (j : Fin m) (hρ : S.ρ = C.ρ)
    (ht : s.val j = (C.t b).val l) {x : T} (hx : x ∈ S.D j) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω
      (fun y : Fib S s => pane C b i (.inl l) (S.uc j y)) x := by
  have hw := warp_compatible C.S S (C.t b) s l j (hρ.trans he.symm) ht hx
  have hx' : ‖S.uc j x‖ < C.ρ := hx.2.trans_eq hρ
  have hs : (show Fib C.S (C.t b) from (C.S.uc l).symm (S.uc j x)) ∈ (C.Q b).f.source :=
    pane_inside C b hb (l := .inl l) (fun _ => Sum.inl_ne_inr)
      (mem_ball_zero_iff.mpr (by linarith [C.H.pos]))
  have hf := (C.Q b).f_hol.contMDiffAt ((C.Q b).f.open_source.mem_nhds hs)
  exact (i.lift.contMDiff _).comp (show Fib S s from x)
    (hf.comp (show Fib S s from x) hw)

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    {p : M → RiemannSphere} {L : T → M}

theorem on_matched_pane (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ)
    (l : Fin C.m) (j : Fin m) (hρ : S.ρ = C.ρ)
    (ht : s.val j = (C.t b).val l) {x : T} (hx : x ∈ S.D j)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ y, (p ⁻¹' {y}).Finite)
    {u : ℂ → M} (hc : ContinuousOn u (Metric.ball 0 (2*C.ρ)))
    (hu : InjOn u (Metric.ball 0 (2*C.ρ)))
    (ha : ∀ w ∈ Metric.ball 0 (2*C.ρ), p (u w) = pane C b i (.inl l) w)
    (hl : ∀ y ∈ S.D j, L y = u (S.uc j y)) :
    schlicht (fun y : Fib S s => L y) x := by
  have hi' : MapsTo (S.uc j) (S.D j) (Metric.ball 0 (2*C.ρ)) := by
    intro y hy
    exact mem_ball_zero_iff.mpr (hy.2.trans (by linarith [C.H.pos]))
  have h1 : ContinuousOn L (S.D j) := (hc.comp
    ((S.uc j).continuousOn.mono fun _ hy => hy.1) hi').congr hl
  have h2 : InjOn L (S.D j) := by
    intro y hy w hw hh
    rw [hl _ hy,hl _ hw] at hh
    exact (S.uc j).injOn hy.1 hw.1 (hu (hi' hy) (hi' hw) hh)
  have ho : IsOpen (S.D j) := (S.psi s (.inr j)).open_source
  apply projection_test (Y := Fib S s) (U := S.D j) ho hx h1 h2 hp hfin
  refine (matched_pane C b i S s hb he l j hρ ht hx).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (congrArg p (hl y hy)).trans (ha _ (hi' hy))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
