import Mathlib

/-! Testing equality of analytic germs on bounded line directions.
The input coordinate can vary in any neighbourhood of the centre. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem radial_test {f : E × V → ℂ} {x : E} (hf : AnalyticAt ℂ f (x,0))
    (h : ∀ᶠ z in 𝓝 x, ∀ v ∈ closedBall (0 : V) 1, ∀ᶠ t in 𝓝 (0 : ℂ), f (z,t • v) = 0) :
    ∀ᶠ p in 𝓝 (x,(0 : V)), f p = 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have h₁ : ∀ᶠ p in 𝓝 (x,(0 : V)), p.1 ∈ ball x r :=
    continuousAt_fst (ball_mem_nhds _ hr)
  have h₂ : ∀ᶠ p in 𝓝 (x,(0 : V)), p.2 ∈ ball (0 : V) (r/2) :=
    continuousAt_snd (ball_mem_nhds _ (half_pos hr))
  filter_upwards [h₁,h₂,continuousAt_fst.eventually h] with p hp hp' he
  let c : ℂ := (r/2 : ℝ)
  have hc : ‖c‖ = r/2 := by rw [show c = ((r/2 : ℝ) : ℂ) by rfl,Complex.norm_real,
    Real.norm_of_nonneg (half_pos hr).le]
  have hc0 : 0 < ‖c‖ := hc.symm ▸ half_pos hr
  let v := c⁻¹ • p.2
  have hv : v ∈ closedBall (0 : V) 1 := by
    rw [mem_closedBall_zero_iff,show v = c⁻¹ • p.2 by rfl,norm_smul,norm_inv,inv_mul_le_iff₀ hc0,mul_one,hc]
    exact (mem_ball_zero_iff.mp hp').le
  have ha : AnalyticOnNhd ℂ (fun t : ℂ => f (p.1,t • v)) (ball 0 r) := by
    intro t ht
    have hm : (p.1,t • v) ∈ ball (x,(0 : V)) r := by
      rw [mem_ball,Prod.dist_eq,dist_zero_right,norm_smul]
      exact max_lt (mem_ball.mp hp) ((mul_le_of_le_one_right (norm_nonneg _)
        (mem_closedBall_zero_iff.mp hv)).trans_lt (mem_ball_zero_iff.mp ht))
    exact (hs hm).comp (f := fun s : ℂ => (p.1,s • v))
      (analyticAt_const.prod (analyticAt_id.smul analyticAt_const))
  have heq := ha.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self hr) (he v hv)
  have hw := heq (show c ∈ ball (0 : ℂ) r from mem_ball_zero_iff.mpr (hc.trans_lt (half_lt_self hr)))
  simpa only [v,smul_inv_smul₀ (norm_pos_iff.mp hc0),Prod.mk.eta] using hw

theorem test {f : V → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ v ∈ closedBall (0 : V) 1, ∀ᶠ t in 𝓝 (0 : ℂ), f (t • v) = 0) :
    ∀ᶠ v in 𝓝 (0 : V), f v = 0 := by
  have hg : AnalyticAt ℂ (fun p : ℂ × V => f p.2) (0,0) := hf.comp (f := Prod.snd) analyticAt_snd
  have he := radial_test hg (Eventually.of_forall (fun _ => h))
  have hc : ContinuousAt (fun v : V => ((0 : ℂ),v)) 0 := continuousAt_const.prod continuousAt_id
  exact hc.eventually he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
