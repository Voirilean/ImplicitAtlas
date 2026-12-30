import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PowerStep
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MovingBranch

/-! The actual normalized linear equation cancels the first possibly
nonzero residual, independently of the lower coefficients. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
open Principal Transport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem cancel_overlap {d : ℕ} (hd : 0 < d) {z : ℂ} {f : ℂ × E → ℂ} {g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (z,0)) (hg : ∀ᶠ x in 𝓝 z, f (x,0) = g x) (hn : deriv g z ≠ 0)
    {a : ℂ → E} {u : ℂ → ℂ} {V : ℂ × ℂ → ℂ} {v : E} {w h : ℂ}
    (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = z)
    (hV : AnalyticAt ℂ V (0,0)) (hV0 : HasDerivAt (fun s => V (0,s)) (-h) 0)
    (hz : flat d (fun t => f (u t,a t) - V (t,0)))
    (he : -cf d (fun t => f (u t,a t) - V (t,0)) / deriv g z =
      coefficient f g v z + (h / deriv g z - w)) :
    flat (d+1) (fun t => f (u t - t^d * w,a t + t^d • v) - V (t,t^d)) := by
  let p : ℂ × ℂ → ℂ × E := fun x => (u x.1 - x.2 * w, a x.1 + x.2 • v)
  let r : ℂ × ℂ → ℂ := fun x => f (p x) - V x
  have hp : AnalyticAt ℂ p (0,0) :=
    ((hu.comp (f := Prod.fst) analyticAt_fst).sub (analyticAt_snd.mul analyticAt_const)).prod
      ((ha.comp (f := Prod.fst) analyticAt_fst).add (analyticAt_snd.smul analyticAt_const))
  have hp0 : p (0,0) = (z,0) := by simp [p,ha0,hu0]
  have hr : AnalyticAt ℂ r (0,0) :=
    ((show AnalyticAt ℂ f (p (0,0)) by rwa [hp0]).comp (f := p) hp).sub hV
  have hr0 : (fun t => r (t,0)) = fun t => f (u t,a t) - V (t,0) := by
    funext t
    simp [r,p]
  apply Principal.cancel hd hr
  · rwa [hr0]
  have hv : HasDerivAt (fun s : ℂ => s • v) v 0 := by
    simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).smul_const v
  have hl := (target_deriv hf hg (by simp : (0 : ℂ) • v = 0) hv w).sub hV0
  have he' : partialBase f z v - deriv g z * w - -h =
      -cf d (fun t => f (u t,a t) - V (t,0)) := by
    unfold coefficient at he
    field_simp at he
    apply mul_right_cancel₀ hn
    linear_combination -he
  rw [hr0,← he']
  simpa only [r,p,hu0,ha0,zero_add] using hl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
