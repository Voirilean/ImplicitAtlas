import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchGerm
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstCocycle

/-! First derivative of the exact node change along a moving overlap,
including the variation of the opposite coordinate. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
open BranchUnit

theorem weighted {u g : ℂ → ℂ} (hu : DifferentiableAt ℂ u (g 0))
    (hg : DifferentiableAt ℂ g 0) :
    HasDerivAt (fun t : ℂ => t * u (g t)) (u (g 0)) 0 := by
  simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul (hu.comp 0 hg).hasDerivAt

theorem moving {r : ℝ} {u v x y : ℂ → ℂ} {d : ℂ} (hr : 0 < r) (hu : u 0 = 0)
    (hU : DifferentiableOn ℂ u (ball 0 r)) (hV : DifferentiableOn ℂ v (ball 0 r))
    (hx : x 0 ∈ ball (0 : ℂ) r) (hy : y 0 = 0)
    (hd : HasDerivAt x d 0) (he : DifferentiableAt ℂ y 0) :
    HasDerivAt (fun t => X (fun z => field u (z,t)) (fun z => field v (z,t)) (x t) (y t))
      (d - u (x 0)) 0 := by
  have hA := weighted (slope_analytic hr hU _ hx).differentiableAt hd.differentiableAt
  have hB := weighted (slope_analytic hr hV _ (show y 0 ∈ ball (0 : ℂ) r by
    rw [hy]; exact mem_ball_self hr)).differentiableAt he
  have hb : HasDerivAt (fun t : ℂ => t * dslope v 0 0) (dslope v 0 0) 0 := by
    simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul_const (dslope v 0 0)
  have hm := hd.mul (((hA.const_sub 1).mul (hb.const_sub 1)).div (hB.const_sub 1) (by simp))
  convert hm using 1
  simp [hy,← factor u hu (x 0)]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem source_deriv {f : ℂ × E → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (z,0)) (v : E) :
    HasDerivAt (fun t : ℂ => f (z,t • v)) (partialBase f z v) 0 := by
  have h : HasDerivAt (fun t : ℂ => (z,t • v)) ((0 : ℂ),v) 0 :=
    (hasDerivAt_const (0 : ℂ) z).prod (by
      simpa using (hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).smul_const v)
  have ha : DifferentiableAt ℂ f (z,(0 : ℂ) • v) := by rw [zero_smul]; exact hf.differentiableAt
  have ha' : DifferentiableAt ℂ f ((fun t : ℂ => (z,t • v)) 0) := ha
  simpa only [Function.comp_def,zero_smul,partialBase] using
    (ha'.hasFDerivAt.comp_hasDerivAt 0 h)

theorem target_deriv {f : ℂ × E → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (z,0))
    {g : ℂ → ℂ} (h0 : ∀ᶠ x in 𝓝 z, f (x,0) = g x) {a : ℂ → E}
    {v : E} (ha : a 0 = 0) (hv : HasDerivAt a v 0) (w : ℂ) :
    HasDerivAt (fun t : ℂ => f (z - t * w,a t)) (partialBase f z v - deriv g z * w) 0 := by
  let k := fun t : ℂ => (z - t * w,a t)
  have hk : HasDerivAt k (-w,v) 0 :=
    HasDerivAt.prod (by simpa using ((hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul_const w).const_sub z) hv
  have hk0 : k 0 = (z,0) := by simp [k,ha]
  have hd : DifferentiableAt ℂ f (k 0) := by rw [hk0];exact hf.differentiableAt
  have hh := hd.hasFDerivAt.comp_hasDerivAt 0 hk
  rw [hk0,vertical hf.differentiableAt h0,mul_neg,add_comm,← sub_eq_add_neg] at hh
  exact hh

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
