import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal

/-! A holomorphic motion of the source coordinate preserves the
first potentially nonzero Taylor coefficient. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal
variable {n : ℕ} {R : ℂ × ℂ → ℂ} {y : ℂ} {w : ℂ → ℂ}

theorem motion (h : AnalyticAt ℂ R (y,0))
    (hz : ∀ᶠ z in 𝓝 y, flat n (fun t => R (z,t)))
    (hw : AnalyticAt ℂ w 0) (he : w 0 = y) :
    ∀ k ≤ n, cf k (fun t => R (w t,t)) = cf k (fun t => R (y,t)) := by
  have ha : AnalyticAt ℂ (fun t => R (w t,t)) 0 :=
    (show AnalyticAt ℂ R (w 0,0) by rwa [he]).comp (f := fun t => (w t,t)) (hw.prod analyticAt_id)
  have hb : AnalyticAt ℂ (fun t => R (y,t)) 0 := h.comp (analyticAt_const.prod analyticAt_id)
  refine difference ha hb ?_
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff_ball.mp
    (h.eventually_analyticAt.and (h.continuousAt.norm.eventually (gt_mem_nhds
      (show ‖R (y,0)‖ < ‖R (y,0)‖ + 1 by linarith))))
  obtain ⟨s,hs,hz'⟩ := Metric.eventually_nhds_iff_ball.mp hz
  let ε := min r s
  have hε : 0 < ε := lt_min hr hs
  have ha' : ∀ z ∈ ball y ε, ∀ t ∈ ball (0 : ℂ) ε,
      AnalyticAt ℂ R (z,t) ∧ ‖R (z,t)‖ < ‖R (y,0)‖ + 1 := by
    intro z h1 t h2
    apply hd (z,t)
    rw [mem_ball,Prod.dist_eq]
    exact max_lt ((mem_ball.mp h1).trans_le (min_le_left _ _))
      ((mem_ball.mp h2).trans_le (min_le_left _ _))
  have huni : ∀ t : ℂ, ‖t‖ ≤ ε / 4 → ∀ z ∈ ball y ε,
      ‖R (z,t)‖ ≤ 2 * (‖R (y,0)‖ + 1) * (2 * ‖t‖ / ε) ^ n := by
    intro t ht z hz
    have hd' : DifferentiableOn ℂ (fun a => R (z,a)) (ball 0 ε) := by
      intro a ha
      exact ((ha' z hz a ha).1.differentiableAt.comp (f := fun u => (z,u)) a
        ((differentiableAt_const _).prod differentiableAt_id)).differentiableWithinAt
    exact norm_le_of_cf_eq_zero hε hd' (fun a h => (ha' z hz a h).2.le)
      (hz' z (ball_subset_ball (min_le_right _ _) hz)) ht
  have hwO : (fun t => w t - y) =O[𝓝 0] fun t : ℂ => t := by
    simpa only [he,sub_zero] using hw.differentiableAt.hasFDerivAt.isBigO_sub
  have hprod := (Asymptotics.isBigO_refl (fun t : ℂ => t ^ n) (𝓝 0)).norm_left.mul hwO.norm_left
  refine (Asymptotics.IsBigO.of_bound (2 * (‖R (y,0)‖ + 1) * (2 / ε) ^ n / (ε / 4)) ?_).trans
    (hprod.congr_right fun t => (pow_succ t n).symm)
  have hwt : Tendsto w (𝓝 0) (𝓝 y) := he ▸ hw.continuousAt
  filter_upwards [closedBall_mem_nhds (0 : ℂ) (show 0 < ε / 4 by positivity),
    ball_mem_nhds (0 : ℂ) hε,hwt.eventually (ball_mem_nhds y (show 0 < ε / 4 by positivity))]
    with t h1 h2 h3
  have hd' : DifferentiableOn ℂ (fun z => R (z,t)) (ball y ε) := by
    intro z hz
    exact ((ha' z hz t h2).1.differentiableAt.comp (f := fun u => (u,t)) z
      (differentiableAt_id.prod (differentiableAt_const _))).differentiableWithinAt
  refine (lip_of_bounded hε hd' (huni t (mem_closedBall_zero_iff.mp h1))
    (mem_ball_iff_norm.mp h3)).trans_eq ?_
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),norm_pow]
  have e : (2 * ‖t‖ / ε) ^ n = (2 / ε) ^ n * ‖t‖ ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [e]
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal
