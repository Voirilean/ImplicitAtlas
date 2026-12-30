import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSeal

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


theorem cap_convex (e : ℕ) (R : ℝ) : Convex ℝ (cap e R) := by
  have hf : ∀ x ∈ cap e R, Metric.closedBall (0 : ℂ) ‖x‖ ⊆ cap e R := by
    intro x hx w hw
    have hh : ‖x^e‖ < R := mem_ball_zero_iff.mp hx
    apply mem_ball_zero_iff.mpr
    change ‖w^e‖ < R
    rw [norm_pow] at hh ⊢
    exact (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hw) e).trans_lt hh
  intro x hx y hy s t hs ht hst
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact hf y hy (convex_closedBall (0 : ℂ) ‖y‖ (mem_closedBall_zero_iff.mpr h)
      (mem_closedBall_zero_iff.mpr le_rfl) hs ht hst)
  exact hf x hx (convex_closedBall (0 : ℂ) ‖x‖ (mem_closedBall_zero_iff.mpr le_rfl)
    (mem_closedBall_zero_iff.mpr h) hs ht hst)

variable {K T Z : Type} [TopologicalSpace T] [TopologicalSpace Z]
    {e : K → ℕ} {R : K → ℝ} {g : K → PartialHomeomorph ℂ T}

theorem centres_injective (he : ∀ k, 0 < e k) (hr : ∀ k, 0 < R k)
    (hs : ∀ k, (g k).source = cap (e k) (R k))
    (hd : Pairwise (fun j k => Disjoint (g j).target (g k).target)) :
    Function.Injective (fun k => g k 0) := by
  have h : ∀ k, g k 0 ∈ (g k).target :=
    fun k => (g k).map_source ((hs k).symm ▸ cap_zero (he k) (hr k))
  intro j k hj
  change g j 0 = g k 0 at hj
  by_contra hn
  exact disjoint_left.mp (hd hn) (h j) (hj.symm ▸ h k)

theorem connected_caps (he : ∀ k, 0 < e k) (hr : ∀ k, 0 < R k)
    (hs : ∀ k, (g k).source = cap (e k) (R k))
    {q : T → Z} (hq : Continuous q) (k : K) :
    IsConnected (q '' (g k).target) := by
  have hh : IsConnected (g k).source := by
    rw [hs]
    exact ⟨⟨0,cap_zero (he k) (hr k)⟩,(cap_convex _ _).isPreconnected⟩
  rw [← (g k).image_source_eq_target]
  exact (hh.image _ (g k).continuousOn).image _ hq.continuousOn

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
