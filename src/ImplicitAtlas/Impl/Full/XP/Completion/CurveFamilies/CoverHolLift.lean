import Mathlib

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

/- Adapt the punctured derivative argument of DM.RiemannDegreeOne.Basic,
lines 283–309 and 435–462 (SHA256
c6411931349604c70a6562322f2428ce297f7e5368cc8c5e7c48fa4571215375),
to continuous parametrized lifts, including ramification. -/
open scoped ContDiff

theorem punctured_derivative {f : ℂ → ℂ} {a : ℂ} (ha : AnalyticAt ℂ f a)
    (hn : ¬ ∀ᶠ z in 𝓝 a, f z = f a) : ∀ᶠ z in 𝓝[≠] a, deriv f z ≠ 0 := by
  have hd : AnalyticAt ℂ (deriv f) a := by
    obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp ha.eventually_analyticAt
    have hh : AnalyticOnNhd ℂ f (Metric.ball a r) := h
    exact hh.deriv _ (Metric.mem_ball_self hr)
  rcases hd.eventually_eq_zero_or_eventually_ne_zero with h|h
  · exfalso
    apply hn
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp (h.and ha.eventually_analyticAt)
    filter_upwards [Metric.ball_mem_nhds _ hr] with z hz
    have ht := (convex_ball a r).norm_image_sub_le_of_norm_deriv_le
      (f := f) (C := 0) (fun w hw => (hb w hw).2.differentiableAt)
      (fun w hw => by rw [(hb w hw).1];simp) (Metric.mem_ball_self hr) hz
    rwa [zero_mul,norm_le_zero_iff,sub_eq_zero] at ht
  exact h

theorem regular_lift {f s : ℂ → ℂ} {a : ℂ} (hc : ContinuousAt s a)
    (ha : AnalyticAt ℂ f (s a)) (hd : deriv f (s a) ≠ 0)
    (hh : DifferentiableAt ℂ (f ∘ s) a) : DifferentiableAt ℂ s a := by
  have h := ha.contDiffAt (n := ω)
  have hs := ((ha.contDiffAt (n := 1)).hasStrictDerivAt le_rfl).hasStrictFDerivAt_equiv hd
  let e := h.toPartialHomeomorph f hs.hasFDerivAt le_top
  have he : s a ∈ e.source := h.mem_toPartialHomeomorph_source hs.hasFDerivAt le_top
  have ht : f (s a) ∈ e.target := e.map_source he
  have hi : DifferentiableAt ℂ e.symm (f (s a)) := by
    have hder : HasDerivAt f (deriv f (s a)) (e.symm (f (s a))) := by
      rw [show e.symm (f (s a)) = s a from e.left_inv he]
      exact ha.differentiableAt.hasDerivAt
    refine (HasDerivAt.of_local_left_inverse (f := f) (g := e.symm)
      (e.continuousAt_symm ht) hder hd ?_).differentiableAt
    filter_upwards [e.open_target.mem_nhds ht] with z hz
    exact e.right_inv hz
  apply (hi.comp a hh).congr_of_eventuallyEq
  filter_upwards [hc.preimage_mem_nhds (e.open_source.mem_nhds he)] with z hz
  exact (e.left_inv hz).symm

theorem analytic_lift {f s : ℂ → ℂ} {a : ℂ}
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt s z)
    (ha : AnalyticAt ℂ f (s a)) (hh : AnalyticAt ℂ (f ∘ s) a)
    (hn : ∀ᶠ z in 𝓝[≠] a, f (s z) ≠ f (s a)) :
    AnalyticAt ℂ s a := by
  have hs := hc.self_of_nhds
  have hf : ¬ ∀ᶠ z in 𝓝 (s a), f z = f (s a) := by
    intro h
    obtain ⟨z,hz,hz'⟩ := ((hs.eventually h).filter_mono nhdsWithin_le_nhds |>.and hn).exists
    exact hz' hz
  have hd := eventually_nhdsWithin_iff.mp (punctured_derivative ha hf)
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hs
  filter_upwards [hn,hc.filter_mono nhdsWithin_le_nhds,
    (hs.eventually ha.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hs.eventually hd).filter_mono nhdsWithin_le_nhds,
    hh.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hne h1 h2 h3 h4
  exact regular_lift h1 h2 (h3 fun h => hne (congrArg f h)) h4.differentiableAt

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
