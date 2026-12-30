import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Normalized

/-! Restoration of the original parameter in all four simultaneous equations. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) (σ : Fin D.δ → BaseModel g n → ℂ)
    {x : BaseModel g n → ℕ → Sol D} {C : ℝ} (r : ℝ)

set_option maxHeartbeats 1500000 in
theorem restore_solution (hg : stableRange g n) (hks : KSInjective F b)
    (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (h0 : ∀ j, σ j 0 = 0)
    (hr : 0 < r) (hb : bounded D x C) (hj : joint D P φ X Y)
    (hf : ∀ v, formal D (along D P r v) φ X Y (parameter D σ r v) (x v)) :
    ∃ a U A B, analyticSolution D P φ X Y σ a U A B := by
  have h : controlled D x C := ⟨hb,fun v k => (hf v k).2.1,
    solution D P φ X Y σ r hg hks hj hσ h0 hf⟩
  refine ⟨origin D x ∘ unscale r,fun i => chart D x i ∘ restore r,
    fun j => first D x j ∘ restore r,fun j => second D x j ∘ restore r,
    unscale_preserve r (controlled.base D h),
    fun i _ hz => restore_preserve r (controlled.smooth D h i hz),
    fun j _ hz => restore_preserve r ((controlled.l D h j).sum hz),
    fun j _ hz => restore_preserve r ((controlled.rightAxis D h j).sum hz),
    fun i hm v => mark_zero D h i hm (unscale r v),?_,?_,?_,?_⟩
  · intro j
    have ht : Tendsto (unscale r) (𝓝 (0 : BaseModel g n)) (𝓝 0) := by
      simpa only [unscale_zero] using (unscale_an (V := BaseModel g n) r).continuousAt.tendsto
    filter_upwards [ht.eventually (smoothing_germ D P φ X Y σ r h hf j (hσ j) (h0 j))]
      with v hv
    rw [scaled,unscale_id r hr] at hv
    exact hv
  · intro i j z hz
    filter_upwards [(restore_tendsto r z).eventually (smooth_germ D P φ X Y σ r hj h hf i j hz)]
      with p hp
    rw [pull_restore r hr] at hp
    exact hp
  · intro i j z hz
    filter_upwards [(restore_tendsto r z).eventually (left_germ D P φ X Y σ r hj h hf i j hz)]
      with p hp
    rw [pull_restore r hr,pull_restore r hr] at hp
    exact hp
  intro i j z hz
  filter_upwards [(restore_tendsto r z).eventually (right_germ D P φ X Y σ r hj h hf i j hz)]
    with p hp
  rw [pull_restore r hr,pull_restore r hr] at hp
  exact hp

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
