import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Nonlinear.Solve.Basic

/-! Principal terms of analytic germs. No globally fixed disc of
convergence is necessary. This lets the outer boundary of a working
chart approach a transition point as closely as desired. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {n : ℕ}

def flat (n : ℕ) (u : ℂ → E) : Prop := ∀ k < n, cf k u = 0

theorem big {u : ℂ → E} (hu : AnalyticAt ℂ u 0) (hf : flat n u) :
    u =O[𝓝 0] fun t : ℂ => t ^ n := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (ev_of_analyticAt hu)
  have hd : DifferentiableOn ℂ u (ball 0 r) := fun t ht => (h t ht).differentiableWithinAt
  have hs : closedBall (0 : ℂ) (r/2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℂ) (r/2)).exists_bound_of_continuousOn
    (hd.continuousOn.mono hs)
  have hb := isBigO_of_cf (show 0 < r/2 by positivity) (hd.mono (ball_subset_ball (by linarith)))
    (fun t ht => hC t (ball_subset_closedBall ht)) hf
  exact Asymptotics.IsBigO.of_bound _ (hb.mono fun t ht => by rwa [norm_pow])

theorem zero {u : ℂ → E} (hu : AnalyticAt ℂ u 0)
    (h : u =O[𝓝 0] fun t : ℂ => t ^ n) : flat n u := by
  intro k hk
  obtain ⟨C,hC⟩ := h.bound
  exact cf_eq_zero_of_bound hu (C := C) (M := n)
    (hC.mono fun t ht => by rwa [norm_pow] at ht) hk

theorem difference {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (h : (fun t => u t - v t) =O[𝓝 0] fun t : ℂ => t ^ (n+1)) :
    ∀ k ≤ n, cf k u = cf k v := by
  intro k hk
  have h' := zero (hu.sub hv) h k (Nat.lt_succ_of_le hk)
  change cf k (fun t => u t - v t) = 0 at h'
  rwa [cf_sub hu hv, sub_eq_zero] at h'

theorem compose {f : E → ℂ} {u v : ℂ → E} {x : E} (hf : AnalyticAt ℂ f x)
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) (hu0 : u 0 = x) (hv0 : v 0 = x)
    (h : flat n (fun t => u t - v t)) :
    ∀ k ≤ n, cf k (fun t => f (u t) - f (v t)) =
      fderiv ℂ f x (cf k (fun t => u t - v t)) := by
  obtain ⟨L,ε,hL,hε,hl⟩ := lip_second hf
  have hu' : (fun t => u t - x) =O[𝓝 0] fun t : ℂ => t := by
    simpa only [hu0,sub_zero] using hu.differentiableAt.hasFDerivAt.isBigO_sub
  have hv' : (fun t => v t - x) =O[𝓝 0] fun t : ℂ => t := by
    simpa only [hv0,sub_zero] using hv.differentiableAt.hasFDerivAt.isBigO_sub
  have hprod := (hu'.norm_left.add hv'.norm_left).mul (big (hu.sub hv) h).norm_left
  have h₁ : AnalyticAt ℂ (fun t => f (u t) - f (v t)) 0 :=
    ((show AnalyticAt ℂ f (u 0) by rwa [hu0]).comp hu).sub
      ((show AnalyticAt ℂ f (v 0) by rwa [hv0]).comp hv)
  have h₂ : AnalyticAt ℂ (fun t => fderiv ℂ f x (u t - v t)) 0 :=
    ((fderiv ℂ f x).analyticAt _).comp (hu.sub hv)
  intro k hk
  have hd : AnalyticAt ℂ (fun t => u t - v t) 0 := hu.sub hv
  rw [← cf_clm (fderiv ℂ f x) hd]
  refine difference (n := n) h₁ h₂ ?_ k hk
  refine (Asymptotics.IsBigO.of_bound L ?_).trans
    (hprod.congr_right fun t => (pow_succ' t n).symm)
  have huT : Tendsto u (𝓝 0) (𝓝 x) := hu0 ▸ hu.continuousAt
  have hvT : Tendsto v (𝓝 0) (𝓝 x) := hv0 ▸ hv.continuousAt
  filter_upwards [huT.eventually (ball_mem_nhds _ hε),hvT.eventually (ball_mem_nhds _ hε)]
    with t h1 h2
  refine (hl _ h1 _ h2).trans ?_
  rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) hL

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal
