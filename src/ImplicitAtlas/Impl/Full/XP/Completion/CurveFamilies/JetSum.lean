import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.JointSum
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TailBound

/-! Comparing full holomorphic sums with the exact truncations
used in the Cousin recursion, also at moving points. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
open Majorant
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {r C : ℝ}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ E] in
theorem sum_origin {u : V → ℕ → E} (hu : ∀ k, regular (k+1) (fun v => u v k)) :
    sum u 0 = 0 := by
  have h := sum_line hu 0 0
  simpa [sumSeries] using h

omit [FiniteDimensional ℂ V] in
theorem sum_field_origin {u : V → ℕ → ℂ → ℂ}
    (hu : ∀ k, regularField (k+1) r (fun v => u v k)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    sumField u (z,0) = 0 := by
  have h := sum_field_line hu 0 0 hz
  simpa [sumSeries] using h

theorem jet_sum {u : V → ℕ → E} (hu : ∀ k, regular (k+1) (fun v => u v k))
    (hb : ∀ k, ∀ v ∈ closedBall (0 : V) 1, ‖u v k‖ ≤ C)
    {v : V} (hv : v ∈ closedBall (0 : V) 1) (m : ℕ) :
    jet m (fun t : ℂ => sum u (t • v)) (poly m (u v)) 0 := by
  have ht : AnalyticAt ℂ (sum u) ((0 : ℂ) • v) := by
    rw [zero_smul]
    exact sum_an hu hb _ (mem_ball_self (by norm_num))
  refine ⟨ht.comp (f := fun t : ℂ => t • v) (analyticAt_id.smul analyticAt_const),
    poly_analytic _ _,by simp only [zero_smul];exact sum_origin hu,by simp [poly],2*C,?_,?_⟩
  · exact mul_nonneg zero_le_two ((norm_nonneg _).trans (hb 0 v hv))
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2)] with t ht
  rw [sum_line hu]
  exact tail (u := u v) (fun k => hb k v hv) ht m

theorem jet_field {u : V → ℕ → ℂ → ℂ}
    (hu : ∀ k, regularField (k+1) r (fun v => u v k))
    (hb : ∀ k, ∀ z ∈ ball (0 : ℂ) r, ∀ v ∈ closedBall (0 : V) 1, ‖u v k z‖ ≤ C)
    {v : V} (hv : v ∈ closedBall (0 : V) 1) (m : ℕ)
    {w : ℂ → ℂ} (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ∈ ball (0 : ℂ) r) :
    jet m (fun t : ℂ => sumField u (w t,t • v)) (fun t => poly m (fun k => u v k (w t)) t) 0 := by
  have ht : AnalyticAt ℂ (sumField u) (w 0,(0 : ℂ) • v) :=
    sum_field_an hu hb _ ⟨hw0,by rw [zero_smul];exact mem_ball_self (by norm_num)⟩
  have hp : AnalyticAt ℂ (fun t => poly m (fun k => u v k (w t)) t) 0 := by
    refine Finset.analyticAt_sum (f := fun k (t : ℂ) => t^(k+1) • u v k (w t))
      (Finset.range m) (fun k _ => ?_)
    have hu' : AnalyticAt ℂ (fun t => u v k (w t)) 0 :=
      ((hu k).1 _ hw0 v).comp (f := fun t => (w t,v)) (hw.prod analyticAt_const)
    exact (analyticAt_id.pow _).smul hu'
  refine ⟨ht.comp (f := fun t : ℂ => (w t,t • v)) (hw.prod (analyticAt_id.smul analyticAt_const)),
    hp,by simp only [zero_smul];exact sum_field_origin hu hw0,by simp [poly],2*C,?_,?_⟩
  · exact mul_nonneg zero_le_two ((norm_nonneg _).trans (hb 0 _ hw0 v hv))
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1/2),
    hw.continuousAt (isOpen_ball.mem_nhds hw0)] with t ht hm
  rw [sum_field_line hu v t hm]
  exact tail (u := fun k => u v k (w t)) (fun k => hb k _ hm v hv) ht m

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Interpolation
