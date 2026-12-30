import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SeriesConvergence
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.RegularSolve

/-! Summation on a common multidimensional parameter neighbourhood.
Homogeneity supplies geometric decay even for coefficients of fields
on the entire open chart. -/
noncomputable section
open scoped Topology
open Set Metric Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r C : ℝ}

def sum (u : V → ℕ → E) (v : V) := ∑' k, u v k
def sumField (u : V → ℕ → ℂ → ℂ) (p : ℂ × V) := ∑' k, u p.2 k p.1

theorem decay {u : V → E} {k : ℕ} (hu : ∀ v (t : ℂ), u (t • v) = t^(k+1) • u v)
    (hb : ∀ v ∈ closedBall (0 : V) 1, ‖u v‖ ≤ C)
    {v : V} (hv : v ∈ ball (0 : V) (1/2)) :
    ‖u v‖ ≤ (1/2 : ℝ)^k * (1/2 * C) := by
  have hm : (2 : ℂ) • v ∈ closedBall (0 : V) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Complex.norm_ofNat]
    linarith [mem_ball_zero_iff.mp hv]
  have h := hu ((2 : ℂ) • v) (1/2)
  rw [smul_smul,show (1/2 : ℂ)*2 = 1 by norm_num,one_smul] at h
  rw [h,norm_smul,norm_pow,norm_div,norm_one,Complex.norm_ofNat,pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb _ hm) (by norm_num)) (by positivity)

theorem sum_an [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] {u : V → ℕ → E}
    (hu : ∀ k, regular (k+1) (fun v => u v k)) (hb : ∀ k, ∀ v ∈ closedBall (0 : V) 1, ‖u v k‖ ≤ C) :
    AnalyticOnNhd ℂ (sum u) (ball 0 (1/2)) := by
  have hg := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) < 1 by norm_num)).mul_right (1/2 * C)
  have h : DifferentiableOn ℂ (sum u) (ball 0 (1/2)) := by
    exact differentiableOn_tsum_of_bound (F := fun k v => u v k) isOpen_ball
      (fun k v _ => ((hu k).1 v).differentiableAt.differentiableWithinAt) hg
      (fun k _ hv => decay (hu k).2 (hb k) hv)
  exact fun _ hv => analyticAt_of_differentiableOn isOpen_ball h hv

set_option maxHeartbeats 850000 in
theorem sum_field_an [FiniteDimensional ℂ V] {u : V → ℕ → ℂ → ℂ}
    (hu : ∀ k, regularField (k+1) r (fun v => u v k))
    (hb : ∀ k, ∀ z ∈ ball (0 : ℂ) r, ∀ v ∈ closedBall (0 : V) 1, ‖u v k z‖ ≤ C) :
    AnalyticOnNhd ℂ (sumField u) (ball 0 r ×ˢ ball 0 (1/2)) := by
  have hg := (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 1/2 by norm_num)
    (show (1/2 : ℝ) < 1 by norm_num)).mul_right (1/2 * C)
  have h : DifferentiableOn ℂ (sumField u) (ball 0 r ×ˢ ball 0 (1/2)) := by
    exact differentiableOn_tsum_of_bound (X := ℂ × V) (Y := ℂ) (F := fun k (p : ℂ × V) => u p.2 k p.1)
      (isOpen_ball.prod isOpen_ball)
      (fun k p hp => ((hu k).1 p.1 hp.1 p.2).differentiableAt.differentiableWithinAt) hg
      (fun k p hp => decay (E := ℂ) (V := V) (v := p.2) (k := k) (C := C) (u := fun v => u v k p.1) ((hu k).2 p.1 hp.1) (hb k p.1 hp.1) hp.2)
  exact fun _ hp => analyticAt_of_differentiableOn (isOpen_ball.prod isOpen_ball) h hp

theorem sum_line {u : V → ℕ → E}
    (hu : ∀ k, regular (k+1) (fun v => u v k)) (v : V) (t : ℂ) :
    sum u (t • v) = sumSeries (u v) t := tsum_congr fun k => (hu k).2 v t

theorem sum_field_line {u : V → ℕ → ℂ → ℂ}
    (hu : ∀ k, regularField (k+1) r (fun v => u v k)) (v : V) (t : ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    sumField u (z,t • v) = sumSeries (fun k => u v k z) t := tsum_congr fun k => (hu k).2 z hz v t

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
