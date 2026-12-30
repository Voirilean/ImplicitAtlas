import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.PowerStep
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.RaisedAxis
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Compensate

/-! The coefficient of the smoothing equation at positive order.
The source smoothing vanishes at the centre, so the new unit terms
do not contribute at this order. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
open Principal

def smoothing {E : Type} (f : E → ℂ) (σ : ℂ → ℂ) (a : ℂ → E)
    (A B : ℂ × ℂ → ℂ) (t : ℂ) :=
  f (a t) - σ t * ((1 - A (0,t)) * (1 - B (0,t)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {f : E → ℂ} {σ : ℂ → ℂ} {a : ℂ → E} {A B : ℂ × ℂ → ℂ}

theorem cancel_parameter (hd : 0 < d) (hf : AnalyticAt ℂ f 0)
    (hs : AnalyticAt ℂ σ 0) (hs0 : σ 0 = 0)
    (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0) (hA : AnalyticAt ℂ A (0,0))
    (hB : AnalyticAt ℂ B (0,0)) (p q : ℂ → ℂ) (v : E)
    (h0 : flat d (smoothing f σ a A B))
    (he : fderiv ℂ f 0 v = -cf d (smoothing f σ a A B)) :
    flat (d+1) (smoothing f σ (fun t => a t + t^d • v)
      (insertField A p d) (insertField B q d)) := by
  let k := fun b : ℂ × ℂ => a b.1 + b.2 • v
  let r : ℂ × ℂ → ℂ := fun b => f (k b) - σ b.1 *
    ((1 - (A (0,b.1) + b.2 * dslope p 0 0)) * (1 - (B (0,b.1) + b.2 * dslope q 0 0)))
  have hk : AnalyticAt ℂ k (0,0) :=
    (ha.comp (f := Prod.fst) analyticAt_fst).add (analyticAt_snd.smul analyticAt_const)
  have h1 : AnalyticAt ℂ (fun b : ℂ × ℂ => ((0 : ℂ),b.1)) (0,0) :=
    analyticAt_const.prod analyticAt_fst
  have hr : AnalyticAt ℂ r (0,0) := by
    have hf' : AnalyticAt ℂ f (k (0,0)) := by simp only [k,ha0,zero_smul,add_zero]; exact hf
    exact (hf'.comp (f := k) hk).sub ((hs.comp (f := Prod.fst) analyticAt_fst).mul
      ((analyticAt_const.sub ((hA.comp (f := fun b : ℂ × ℂ => (0,b.1)) h1).add
        (analyticAt_snd.mul analyticAt_const))).mul
      (analyticAt_const.sub ((hB.comp (f := fun b : ℂ × ℂ => (0,b.1)) h1).add
        (analyticAt_snd.mul analyticAt_const)))))
  have hr0 : (fun t => r (t,0)) = smoothing f σ a A B := by
    funext t
    simp [r,k,smoothing]
  apply Principal.cancel hd hr
  · rwa [hr0]
  have hv : HasDerivAt (fun s : ℂ => s • v) v 0 := by
    simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).smul_const v
  have hf' : DifferentiableAt ℂ f ((0 : ℂ) • v) := by rw [zero_smul];exact hf.differentiableAt
  rw [hr0,← he]
  simpa only [Function.comp_def,r,k,hs0,zero_mul,sub_zero,ha0,zero_add,zero_smul] using
    hf'.hasFDerivAt.comp_hasDerivAt 0 hv

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
