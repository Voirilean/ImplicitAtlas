import Mathlib
import ImplicitAtlas.Specs.Full.HF.ContinuationSimplex

/-! Pardon Def. 10.1.3–4, (10.1.1)–(10.1.2).
Elementary facts about the ordered parameter space and the positive-sign flow field. -/

noncomputable section
namespace ImplicitAtlas.Full.HF

/-- The vertices of the ordered simplex lie in the ordered parameter space (10.1.1). -/
theorem vertexPt_mem_orderedParameter {n : ℕ} (i : Fin (n + 1)) :
    vertexPt i ∈ orderedParameter n :=
  (AN.FloerSimplex.vertex i).2

/-- With the positive sign of (10.1.2), the flow field points towards increasing coordinates on
the ordered parameter space: every component of the velocity is non-negative. -/
theorem simplexVelocity_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ orderedParameter n)
    (i : Fin n) : 0 ≤ simplexVelocity x i := by
  have hx' : Monotone x ∧ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := hx
  have h0 := (hx'.2 i).1
  have h1 := (hx'.2 i).2
  have hπ := Real.pi_pos
  exact mul_nonneg hπ.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))

end ImplicitAtlas.Full.HF
end
