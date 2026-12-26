import Mathlib

/-! Concatenation of Euclidean coordinates, in a file without further local instances. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

theorem eu_prod_homeo (a b c : ℕ) (h : a + b = c) : Nonempty
    ((EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ≃ₜ EuclideanSpace ℝ (Fin c)) := by
  have e : Module.finrank ℝ (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin c)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, h]
  exact ⟨(ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) e).toHomeomorph⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
