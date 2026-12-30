import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CancelOverlap
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.RaisedAxis

/-! Cancellation on a plumbing annulus and on a smooth overlap. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
open Principal Transport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {z : ℂ} {f : ℂ × E → ℂ} {g : ℂ → ℂ}
    {a : ℂ → E} {u : ℂ → ℂ} {v : E} {w : ℂ}
    {A B : ℂ × ℂ → ℂ} {x y : ℂ → ℂ} {p q : ℂ → ℂ}

def evalAxis (A B : ℂ × ℂ → ℂ) (x y t : ℂ) :=
  BranchUnit.X (fun z => A (z,t)) (fun z => B (z,t)) x y

set_option maxHeartbeats 1200000 in
theorem cancel_axis (hd : 0 < d)
    (hf : AnalyticAt ℂ f (z,0)) (hg : ∀ᶠ z in 𝓝 z, f (z,0) = g z) (hn : deriv g z ≠ 0)
    (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = z)
    (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0)
    (hx0 : x 0 = g z) (hy0 : y 0 = 0) {r : ℝ} (hr : 0 < r) (hz : g z ∈ ball (0 : ℂ) r)
    (hA : axis r A) (hB : axis r B)
    (hp : DifferentiableOn ℂ p (ball 0 r)) (hq : DifferentiableOn ℂ q (ball 0 r)) (hp0 : p 0 = 0)
    (h0 : flat d (fun t => f (u t,a t) - evalAxis A B (x t) (y t) t))
    (he : -cf d (fun t => f (u t,a t) - evalAxis A B (x t) (y t) t) / deriv g z =
      coefficient f g v z + (p (g z) / deriv g z - w)) :
    flat (d+1) (fun t => f (u t - t^d * w,a t + t^d • v) -
      evalAxis (insertField A p d) (insertField B q d) (x t) (y t) t) := by
  let V : ℂ × ℂ → ℂ := fun b => liftAxis A B p q (x b.1) (y b.1) b.1 b.2
  have hV : AnalyticAt ℂ V (0,0) :=
    lift_analytic (p := ((0 : ℂ),(0 : ℂ))) (t := Prod.fst) (s := Prod.snd) hr hA hB hp hq (hx.comp (f := Prod.fst) analyticAt_fst)
      (hy.comp (f := Prod.fst) analyticAt_fst) analyticAt_fst analyticAt_snd
      (by change x 0 ∈ _; rwa [hx0]) (by change y 0 ∈ _;rw [hy0];exact mem_ball_self hr) rfl rfl
  have hV0 : HasDerivAt (fun s => V (0,s)) (-p (g z)) 0 := by
    simpa only [V,hx0,hy0] using lift_deriv hr hA hB hp0 q hz
  have e : (fun t => f (u t,a t) - V (t,0)) =
      fun t => f (u t,a t) - evalAxis A B (x t) (y t) t := by
    funext t
    simp only [V,liftAxis,evalAxis,zero_mul,add_zero]
  have hz0 : flat d (fun t => f (u t,a t) - V (t,0)) := e.symm ▸ h0
  have he' := congrArg (cf d) e
  have hr := cancel_overlap (V := V) (h := p (g z)) (v := v) (w := w) hd hf hg hn ha ha0 hu hu0 hV hV0 hz0
  rw [he'] at hr
  exact hr he

set_option maxHeartbeats 1200000 in
theorem cancel_disc (hd : 0 < d)
    (hf : AnalyticAt ℂ f (z,0)) (hg : ∀ᶠ z in 𝓝 z, f (z,0) = g z) (hn : deriv g z ≠ 0)
    (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = z)
    (hx : AnalyticAt ℂ x 0) (hx0 : x 0 = g z) (hA : AnalyticAt ℂ A (g z,0))
    (hp : AnalyticAt ℂ p (g z))
    (h0 : flat d (fun t => f (u t,a t) - A (x t,t)))
    (he : -cf d (fun t => f (u t,a t) - A (x t,t)) / deriv g z =
      coefficient f g v z + (p (g z) / deriv g z - w)) :
    flat (d+1) (fun t => f (u t - t^d * w,a t + t^d • v) - (A (x t,t) - t^d * p (x t))) := by
  let V : ℂ × ℂ → ℂ := fun b => A (x b.1,b.1) - b.2 * p (x b.1)
  have ht : AnalyticAt ℂ (fun b : ℂ × ℂ => x b.1) (0,0) :=
    hx.comp (f := Prod.fst) analyticAt_fst
  have hV : AnalyticAt ℂ V (0,0) := by
    rw [← hx0] at hA hp
    exact (hA.comp (f := fun b : ℂ × ℂ => (x b.1,b.1)) (ht.prod analyticAt_fst)).sub
      (analyticAt_snd.mul (hp.comp (f := fun b : ℂ × ℂ => x b.1) ht))
  have hV0 : HasDerivAt (fun s => V (0,s)) (-p (g z)) 0 := by
    simpa [V,hx0] using ((hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul_const
      (p (g z))).const_sub (A (g z,0))
  have e : (fun t => f (u t,a t) - V (t,0)) = fun t => f (u t,a t) - A (x t,t) := by
    simp only [V,zero_mul,sub_zero]
  have hz0 : flat d (fun t => f (u t,a t) - V (t,0)) := e.symm ▸ h0
  have he' := congrArg (cf d) e
  have hr := cancel_overlap (V := V) (h := p (g z)) (v := v) (w := w) hd hf hg hn ha ha0 hu hu0 hV hV0 hz0
  rw [he'] at hr
  exact hr he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
