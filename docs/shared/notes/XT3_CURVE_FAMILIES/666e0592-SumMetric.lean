import Mathlib

/-! Truncate each distance at one and put distinct summands at distance
one. This works for an uncountable family, without separability. -/
noncomputable section
open scoped Classical
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SumMetric
variable {I : Type*} {X : I → Type*} [∀ i, MetricSpace (X i)]

def gap (x y : Σ i, X i) : ℝ :=
  if e : x.1 = y.1 then min 1 (dist (e ▸ x.2 : X y.1) y.2) else 1

theorem same {i : I} (x y : X i) :
    gap (X := X) ⟨i,x⟩ ⟨i,y⟩ = min 1 (dist x y) := by simp [gap]

theorem diff {i j : I} (h : i ≠ j) (x : X i) (y : X j) :
    gap (X := X) ⟨i,x⟩ ⟨j,y⟩ = 1 := by simp [gap,h]

theorem nonneg (x y : Σ i, X i) : 0 ≤ gap x y := by
  unfold gap
  split
  · exact le_min zero_le_one dist_nonneg
  exact zero_le_one

theorem bound (x y : Σ i, X i) : gap x y ≤ 1 := by
  unfold gap
  split
  · exact min_le_left _ _
  exact le_rfl

theorem triangle (x y z : Σ i, X i) : gap x z ≤ gap x y + gap y z := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  obtain ⟨k,z⟩ := z
  by_cases h : i = j
  · subst j
    by_cases h' : i = k
    · subst k
      rw [same,same,same]
      by_cases hxy : 1 ≤ dist x y
      · rw [min_eq_left hxy]
        exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one dist_nonneg))
      by_cases hyz : 1 ≤ dist y z
      · rw [min_eq_left hyz]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one dist_nonneg))
      rw [min_eq_right (le_of_not_ge hxy), min_eq_right (le_of_not_ge hyz)]
      exact (min_le_right _ _).trans (dist_triangle _ _ _)
    rw [diff h' y z]
    exact (bound _ _).trans (le_add_of_nonneg_left (nonneg _ _))
  rw [diff h x y]
  exact (bound _ _).trans (le_add_of_nonneg_right (nonneg _ _))

def metric (X : I → Type*) [∀ i, MetricSpace (X i)] : MetricSpace (Σ i, X i) where
  dist := gap
  dist_self := by rintro ⟨i,x⟩; change gap (X := X) ⟨i,x⟩ ⟨i,x⟩ = 0; rw [same,dist_self,min_eq_right zero_le_one]
  dist_comm := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change gap (X := X) ⟨i,x⟩ ⟨j,y⟩ = gap (X := X) ⟨j,y⟩ ⟨i,x⟩
    by_cases h : i = j
    · subst j
      rw [same,same,dist_comm]
    rw [diff h, diff (Ne.symm h)]
  dist_triangle := triangle
  eq_of_dist_eq_zero := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    by_cases h : i = j
    · subst j
      change gap (X := X) ⟨i,x⟩ ⟨i,y⟩ = 0 at he
      rw [same] at he
      have hxy : x = y := by
        by_contra hn
        exact (ne_of_gt (lt_min zero_lt_one (dist_pos.mpr hn))) he
      rw [hxy]
    change gap (X := X) ⟨i,x⟩ ⟨j,y⟩ = 0 at he
    rw [diff h] at he
    exact (one_ne_zero he).elim

theorem continuous_inclusion (i : I) :
    @Continuous _ _ _ (metric X).toUniformSpace.toTopologicalSpace (Sigma.mk i : X i → Σ i, X i) := by
  letI := metric X
  apply Metric.continuous_iff.mpr
  intro x ε hε
  refine ⟨ε,hε,fun y hy => ?_⟩
  change gap (X := X) ⟨i,y⟩ ⟨i,x⟩ < ε
  exact (same y x).trans_lt ((min_le_right _ _).trans_lt hy)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SumMetric
