import Mathlib

/-!
Openness of the set of surjective bounded linear operators between real Banach spaces:
a small operator-norm perturbation of a surjective continuous linear map remains surjective.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExists

open Filter Topology

/-- If `T : E →L[ℝ] F` is a surjective continuous linear map between Banach spaces, then every
continuous linear map `S : E →L[ℝ] F` sufficiently close to `T` in operator norm is surjective. -/
theorem surjective_of_norm_sub_lt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (hT : Function.Surjective T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ S : E →L[ℝ] F, ‖S - T‖ < ε → Function.Surjective S := by
  have hopen : IsOpen (T '' Metric.ball (0 : E) 1) :=
    T.isOpenMap hT _ Metric.isOpen_ball
  have h0mem : (0 : F) ∈ T '' Metric.ball (0 : E) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, map_zero T⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  set C : ℝ := 2 / r
  have hC_pos : 0 < C := div_pos two_pos hr_pos
  have hright : ∀ y : F, ∃ x : E, T x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy], by simp [hy]⟩
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hscale_pos : 0 < r / (2 * ‖y‖) := div_pos hr_pos (by positivity)
      have hmem : (r / (2 * ‖y‖)) • y ∈ Metric.ball (0 : F) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hscale_pos.le]
        have : r / (2 * ‖y‖) * ‖y‖ = r / 2 := by field_simp; ring
        rw [this]
        linarith
      obtain ⟨x₀, hx₀_ball, hx₀_eq⟩ := hr_sub hmem
      refine ⟨(2 * ‖y‖ / r) • x₀, ?_, ?_⟩
      · rw [map_smul, hx₀_eq, smul_smul]
        have h1 : 2 * ‖y‖ / r * (r / (2 * ‖y‖)) = 1 := by field_simp
        rw [h1, one_smul]
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [Metric.mem_ball, dist_zero_right] at hx₀_ball
        have hle : 2 * ‖y‖ / r * ‖x₀‖ ≤ 2 * ‖y‖ / r * 1 :=
          mul_le_mul_of_nonneg_left hx₀_ball.le (by positivity)
        calc 2 * ‖y‖ / r * ‖x₀‖ ≤ 2 * ‖y‖ / r * 1 := hle
          _ = C * ‖y‖ := by simp only [C]; ring
  refine ⟨1 / (2 * C), by positivity, fun S hST y => ?_⟩
  have hnorm_le : C * ‖S - T‖ ≤ 1 / 2 := by
    have h1 : ‖S - T‖ ≤ 1 / (2 * C) := hST.le
    calc C * ‖S - T‖ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC_pos.le
      _ = 1 / 2 := by field_simp; ring
  choose f hf_eq hf_norm using hright
  let rem : ℕ → F := Nat.rec y (fun _ r_prev => r_prev - S (f r_prev))
  let x : ℕ → E := fun n => f (rem n)
  have hrem_succ : ∀ n, rem (n + 1) = rem n - S (x n) := fun _ => rfl
  have hrem_step : ∀ n, rem (n + 1) = (T - S) (x n) := fun n => by
    rw [hrem_succ, ContinuousLinearMap.sub_apply, hf_eq]
  have hrem_norm : ∀ n, ‖rem n‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp [rem]
    | succ n ih =>
      rw [hrem_step n, pow_succ]
      have hts : ‖T - S‖ = ‖S - T‖ := by
        rw [← neg_sub S T, norm_neg]
      calc ‖(T - S) (x n)‖ ≤ ‖T - S‖ * ‖x n‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖S - T‖ * ‖f (rem n)‖ := by rw [hts]
        _ ≤ ‖S - T‖ * (C * ‖rem n‖) := mul_le_mul_of_nonneg_left (hf_norm (rem n)) (norm_nonneg _)
        _ = (C * ‖S - T‖) * ‖rem n‖ := by ring
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * ‖y‖) :=
            mul_le_mul hnorm_le ih (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ n * (1 / 2) * ‖y‖ := by ring
  have hx_norm : ∀ n, ‖x n‖ ≤ (C * ‖y‖) * (1 / 2 : ℝ) ^ n := fun n => by
    calc ‖x n‖ ≤ C * ‖rem n‖ := hf_norm (rem n)
      _ ≤ C * ((1 / 2 : ℝ) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hrem_norm n) hC_pos.le
      _ = (C * ‖y‖) * (1 / 2 : ℝ) ^ n := by ring
  have hx_sum : Summable x := by
    refine Summable.of_norm_bounded (g := fun n => (C * ‖y‖) * (1 / 2 : ℝ) ^ n) ?_ hx_norm
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * ‖y‖)
  refine ⟨∑' n, x n, ?_⟩
  have hS_hasSum : HasSum (fun n => S (x n)) (S (∑' n, x n)) :=
    (hx_sum.hasSum).map S S.continuous
  have htelescope : ∀ N : ℕ, ∑ k ∈ Finset.range N, S (x k) = y - rem N := by
    intro N
    induction N with
    | zero => simp [rem]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hrem_succ N]
      abel
  have hrem_tendsto : Tendsto rem atTop (𝓝 0) := by
    refine squeeze_zero_norm hrem_norm ?_
    have hgeom : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hgeom.mul_const ‖y‖
  have hpartial : Tendsto (fun N => ∑ k ∈ Finset.range N, S (x k)) atTop (𝓝 y) := by
    simp_rw [htelescope]
    simpa using tendsto_const_nhds.sub hrem_tendsto
  exact tendsto_nhds_unique hS_hasSum.tendsto_sum_nat hpartial

end ImplicitAtlas.Impl.Full.GW.PerturbationExists
end
