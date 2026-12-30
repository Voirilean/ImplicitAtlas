import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.MovingBranch

/-! For each overlap the normalized linear equation gives equality of
first jets for the actual analytic coordinate maps. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
open BranchUnit
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def sameJet (f g : ℂ → ℂ) := f 0 = g 0 ∧ ∃ d, HasDerivAt f d 0 ∧ HasDerivAt g d 0

theorem jet {f f' : ℂ × E → ℂ} {g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (z,0))
    (hf0 : ∀ᶠ x in 𝓝 z, f (x,0) = g x) (hd : deriv g z ≠ 0)
    {a : ℂ → E} {w : E} (ha : a 0 = 0) (hw : HasDerivAt a w 0)
    (v : E) (d s : ℂ)
    (hs : coefficient f' g v z = coefficient f g w z + (s / deriv g z - d))
    {R : ℂ → ℂ} (hR : R 0 = g z) (hr : HasDerivAt R (partialBase f' z v - s) 0) :
    sameJet (fun t => f (z - t*d, a t)) R := by
  have h : partialBase f z w - deriv g z * d = partialBase f' z v - s := by
    unfold coefficient at hs
    field_simp at hs
    linear_combination -hs
  refine ⟨by simpa [ha,hR] using mem_of_mem_nhds hf0,_,?_,hr⟩
  rw [← h]
  exact target_deriv hf hf0 ha hw d

theorem on_disc {f f' : ℂ × E → ℂ} {g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (z,0))
    (hf0 : ∀ᶠ x in 𝓝 z, f (x,0) = g x) (hd : deriv g z ≠ 0)
    (hf' : AnalyticAt ℂ f' (z,0)) (h0 : f' (z,0) = g z)
    {a : ℂ → E} {w : E} (ha : a 0 = 0) (hw : HasDerivAt a w 0)
    (v : E) (d : ℂ) (u : ℂ → ℂ) (hu : DifferentiableAt ℂ u (g z))
    (hs : coefficient f' g v z = coefficient f g w z + (u (g z) / deriv g z - d)) :
    sameJet (fun t => f (z - t*d,a t))
      (fun t => f' (z,t • v) - t * u (f' (z,t • v))) := by
  refine jet hf hf0 hd ha hw v d _ hs (by simp [h0]) ?_
  have h := source_deriv hf' v
  have hm : DifferentiableAt ℂ u (f' (z, (0 : ℂ) • v)) := by rw [zero_smul,h0];exact hu
  simpa [h0] using h.sub (weighted (g := fun t => f' (z,t • v)) hm h.differentiableAt)

theorem on_branch {f f' k : ℂ × E → ℂ} {g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (z,0))
    (hf0 : ∀ᶠ x in 𝓝 z, f (x,0) = g x) (hd : deriv g z ≠ 0)
    (hf' : AnalyticAt ℂ f' (z,0)) (h0 : f' (z,0) = g z)
    (hk : AnalyticAt ℂ k (z,0)) (hk0 : k (z,0) = 0)
    {a : ℂ → E} {w : E} (ha : a 0 = 0) (hw : HasDerivAt a w 0)
    (v : E) (d : ℂ) {r : ℝ} (hr : 0 < r) {u q : ℂ → ℂ} (hu : u 0 = 0)
    (hU : DifferentiableOn ℂ u (ball 0 r)) (hV : DifferentiableOn ℂ q (ball 0 r))
    (hx : g z ∈ ball (0 : ℂ) r)
    (hs : coefficient f' g v z = coefficient f g w z + (u (g z) / deriv g z - d)) :
    sameJet (fun t => f (z - t*d,a t))
      (fun t => X (fun p => field u (p,t)) (fun p => field q (p,t))
        (f' (z,t • v)) (k (z,t • v))) := by
  refine jet hf hf0 hd ha hw v d _ hs (by simp [h0,X,field]) ?_
  have hm := moving (x := fun t => f' (z,t • v)) (y := fun t => k (z,t • v))
    hr hu hU hV (by simpa [h0] using hx) (by simp [hk0])
    (source_deriv hf' v) (source_deriv hk v).differentiableAt
  simpa only [zero_smul,h0] using hm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Transport
