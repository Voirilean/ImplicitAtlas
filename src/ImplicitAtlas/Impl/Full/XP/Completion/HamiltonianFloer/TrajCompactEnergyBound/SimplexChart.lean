import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIdentity
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target

/-!
# Floer Simplex Geometry and Chart Derivative Inverses

Proves compactness and `UniqueDiffOn` for `AN.floerSimplex n`, plus inverse derivative identities
for `chartAt E x₀` and `(chartAt E x₀).symm`.
-/

noncomputable section

open scoped Classical Topology Manifold ContDiff
open Filter Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SimplexChart

open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target

lemma isCompact_floerSimplex (n : ℕ) : IsCompact (AN.floerSimplex n) := by
  have hsub : AN.floerSimplex n ⊆ Set.univ.pi (fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    fun x hx j _ => hx.2 j
  have hcl : IsClosed (AN.floerSimplex n) := by
    have h1 : IsClosed {x : Fin n → ℝ | Monotone x} := by
      have heq : {x : Fin n → ℝ | Monotone x} =
          ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j} := by
        ext x; simp [Monotone]
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) (continuous_apply j)
    have h2 : IsClosed {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} := by
      have heq : {x : Fin n → ℝ | ∀ j, 0 ≤ x j ∧ x j ≤ 1} =
          ⋂ j : Fin n, {x : Fin n → ℝ | 0 ≤ x j} ∩ {x : Fin n → ℝ | x j ≤ 1} := by
        ext x; simp
      rw [heq]
      exact isClosed_iInter fun j =>
        (isClosed_le continuous_const (continuous_apply j)).inter
          (isClosed_le (continuous_apply j) continuous_const)
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

lemma uniqueDiffOn_floerSimplex (n : ℕ) : UniqueDiffOn ℝ (AN.floerSimplex n) := by
  have hconv : Convex ℝ (AN.floerSimplex n) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i j hij => ?_, fun j => ⟨?_, ?_⟩⟩
    · exact add_le_add (mul_le_mul_of_nonneg_left (hx.1 hij) ha)
        (mul_le_mul_of_nonneg_left (hy.1 hij) hb)
    · exact add_nonneg (mul_nonneg ha (hx.2 j).1) (mul_nonneg hb (hy.2 j).1)
    · calc a * x j + b * y j ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx.2 j).2 ha)
              (mul_le_mul_of_nonneg_left (hy.2 j).2 hb)
        _ = 1 := by linarith
  let p : Fin n → ℝ := fun i => ((i : ℝ) + 1) / ((n : ℝ) + 1)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hball : Metric.ball p (1 / (2 * ((n : ℝ) + 1))) ⊆ AN.floerSimplex n := by
    intro q hq
    have hq_i : ∀ i : Fin n, |q i - p i| < 1 / (2 * ((n : ℝ) + 1)) := fun i => by
      have h1 := norm_le_pi_norm (q - p) i
      rw [← dist_eq_norm] at h1
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using h1) (Metric.mem_ball.mp hq)
    refine ⟨fun i j hij => ?_, fun j => ⟨?_, ?_⟩⟩
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hi := (abs_lt.mp (hq_i i)).2
        have hj := (abs_lt.mp (hq_i j)).1
        have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hdiff : p j - p i ≥ 1 / ((n : ℝ) + 1) := by
          simp only [p, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hpos.le
        have hhalf : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
          rw [← add_div, show (1 : ℝ) + 1 = 2 * 1 by norm_num,
            mul_div_mul_left 1 ((n : ℝ) + 1) (by norm_num : (2 : ℝ) ≠ 0)]
        linarith
    · have hj := (abs_lt.mp (hq_i j)).1
      have hpj : 1 / ((n : ℝ) + 1) ≤ p j :=
        div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j.1]) hpos.le
      have hhalf : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    · have hj := (abs_lt.mp (hq_i j)).2
      have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
      have hpj : p j ≤ (n : ℝ) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right hj_le hpos.le
      have hsum : (n : ℝ) / ((n : ℝ) + 1) + 1 / (2 * ((n : ℝ) + 1)) ≤ 1 := by
        rw [div_add_div _ _ hpos.ne' (by positivity), div_le_one (by positivity)]; nlinarith
      linarith
  have hne : (interior (AN.floerSimplex n)).Nonempty :=
    ⟨p, mem_interior.mpr ⟨Metric.ball p _, hball, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩⟩
  exact fun x hx => uniqueDiffWithinAt_convex hconv hne (subset_closure hx)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X]

lemma chart_symm_comp_mfderiv {x₀ x : X} [IsManifold 𝓘(ℝ, E) ∞ X]
    (hx : x ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm ((chartAt E x₀) x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x v) = v := by
  have hy_t : (chartAt E x₀) x ∈ (chartAt E x₀).target := (chartAt E x₀).map_source hx
  have hd1 := symm_mdiff x₀ hy_t
  have hd2 := ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x₀) (n := (⊤ : ℕ∞))).contMDiffAt
    ((chartAt E x₀).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hid : ((chartAt E x₀).symm ∘ chartAt E x₀) =ᶠ[𝓝 x] id := by
    filter_upwards [(chartAt E x₀).open_source.mem_nhds hx] with z hz
    exact (chartAt E x₀).left_inv hz
  have hm : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((chartAt E x₀).symm ∘ chartAt E x₀) x =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id x := hid.mfderiv_eq
  rw [mfderiv_comp x hd1 hd2, mfderiv_id] at hm
  exact DFunLike.congr_fun hm v

lemma chart_comp_symm_mfderiv {x₀ : X} [IsManifold 𝓘(ℝ, E) ∞ X]
    {y : E} (hy : y ∈ (chartAt E x₀).target) (w : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) ((chartAt E x₀).symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm y w) = w := by
  have hd1 := ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x₀) (n := (⊤ : ℕ∞))).contMDiffAt
    ((chartAt E x₀).open_source.mem_nhds ((chartAt E x₀).map_target hy))).mdifferentiableAt (by simp)
  have hd2 := symm_mdiff x₀ hy
  have hid : (chartAt E x₀ ∘ (chartAt E x₀).symm) =ᶠ[𝓝 y] id := by
    filter_upwards [(chartAt E x₀).open_target.mem_nhds hy] with z hz
    exact (chartAt E x₀).right_inv hz
  have hm : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀ ∘ (chartAt E x₀).symm) y =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id y := hid.mfderiv_eq
  rw [mfderiv_comp y hd1 hd2, mfderiv_id] at hm
  exact DFunLike.congr_fun hm w

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.SimplexChart
end
