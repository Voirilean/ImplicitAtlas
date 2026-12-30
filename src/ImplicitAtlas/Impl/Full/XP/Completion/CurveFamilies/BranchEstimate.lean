import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BufferedMotion
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AxisEstimate
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchUnit

/-! A uniform quadratic remainder after subtracting the linear
vertical field on a plumbing axis. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
variable {I P : Type} {l : Filter I} {δ : I → ℝ} {S : Set P}
    {N : I → ℕ} {β : I → ℕ → ℝ} {x : P → ℂ} {y : I → P → ℂ → ℂ} {r : ℝ}

def boundedField (l : Filter I) (S : Set P) (r : ℝ) (N : I → ℕ)
    (β : I → ℕ → ℝ) (u : I → P → ℕ → ℂ → ℂ) :=
  ∀ᶠ i in l, ∀ p ∈ S, ∀ k < N i, DifferentiableOn ℂ (u i p k) (ball 0 r) ∧
    ∀ z ∈ ball (0 : ℂ) r, ‖u i p k z‖ ≤ β i k

def branchField (l : Filter I) (S : Set P) (r : ℝ) (N : I → ℕ)
    (β : I → ℕ → ℝ) (u : I → P → ℕ → ℂ → ℂ) :=
  boundedField l S r N β u ∧ ∀ᶠ i in l, ∀ p ∈ S, ∀ k < N i, u i p k 0 = 0

def slopeSum (n : ℕ) (u : ℕ → ℂ → ℂ) (x t : ℂ) := poly n (fun k => dslope (u k) 0 x) t

variable {u v : I → P → ℕ → ℂ → ℂ}

theorem slope_estimate (h : buffered l δ S r x y)
    (hb : budget l δ N β) (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hr : 0 < r) (hu : branchField l S r N β u) :
    approx l δ S 0 (fun i p => slopeSum (N i) (u i p) (x p))
      (fun i p t => slopeSum (N i) (u i p) (y i p t) t) := by
  apply h.poly hb hδ hn (show 0 ≤ 1/r by positivity)
    (u := fun i p k => dslope (u i p k) 0)
  filter_upwards [hu.1,hu.2] with i hi hi0
  intro p hp k hk
  obtain ⟨hd,hb'⟩ := hi p hp k hk
  refine ⟨(BranchUnit.slope_analytic hr hd).differentiableOn,?_⟩
  intro z hz
  rw [one_div,inv_mul_eq_div]
  exact BranchUnit.slope_bound (hi0 p hp k hk) hd hb' hz

theorem factor {n : ℕ} {u : ℕ → ℂ → ℂ} (hu : ∀ k < n, u k 0 = 0) (x t : ℂ) :
    x * slopeSum n u x t = poly n (fun k => u k x) t := by
  unfold slopeSum poly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [smul_eq_mul,smul_eq_mul,mul_left_comm,BranchUnit.factor (u k) (hu k (Finset.mem_range.mp hk))]

theorem field_estimate {z : I → P → ℂ → ℂ} (hy : buffered l δ S r x y)
    (hz : buffered l δ S r 0 z) (hb : budget l δ N β)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i) (hr : 0 < r)
    (hu : branchField l S r N β u) (hv : branchField l S r N β v) :
    small l δ 2 S (fun i p t =>
      BranchUnit.X (fun w => slopeSum (N i) (u i p) w t)
        (fun w => slopeSum (N i) (v i p) w t) (y i p t) (z i p t) -
      x p + poly (N i) (fun k => u i p k (x p)) t) := by
  have h0 := buffered.fixed l δ (S := S) (x := 0) (fun p hp => mem_ball_self (x := (0 : ℂ)) hr)
  have h₁ := slope_estimate hy hb hδ hn hr hu
  have h₂ := slope_estimate h0 hb hδ hn hr hv
  have h₃ := slope_estimate hz hb hδ hn hr hv
  have h4 := axis_estimate hδ hn (fun p hp => (mem_ball_zero_iff.mp (hy.2.1 p hp)).le)
    hy.1.approx h₁ h₂ h₃
  apply h4.2.congr
  filter_upwards [hu.2] with i hi
  intro p hp t
  simp only [factor (hi p hp),sub_neg_eq_add]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
