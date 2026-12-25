import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Boundary

/-!
# Pardon A.6.2 / A.6.8: local models in Euclidean space and the half-space

Assembles the four local-model computations:

(a) `H_k(ℝ^n, ℝ^n ∖ {x}; R) ≅ R` for `k = n` and `0` otherwise;
(b) the same at an interior point of the half-space `ℝ_{≥0} × ℝ^{n-1}`;
(c) `H_n(ℝ_{≥0} × ℝ^{n-1}, (ℝ_{≥0} × ℝ^{n-1}) ∖ {x}; R) = 0` at a boundary point;
(d) `H_k(∂ℝ_{≥0} × ℝ^{n-1}, ∂ ∖ {y}; R) ≅ R` for `k = n - 1` and `0` otherwise.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Full.XP

/-- Pardon A.6.2/A.6.8: the point local homology models of Euclidean space, of
half-space interior points, of half-space boundary points, and of the boundary. -/
theorem local_models_proved : ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n],
    (∀ x : EuclideanSpace ℝ (Fin n),
      Nonempty (pointH R x n ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ n → Subsingleton ↥(pointH R x k)) ∧
    (∀ x : EuclideanHalfSpace n, (0 : ℝ) < x.1 0 →
      Nonempty (pointH R x n ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ n → Subsingleton ↥(pointH R x k)) ∧
    (∀ x : EuclideanHalfSpace n, x.1 0 = 0 →
      Subsingleton ↥(pointH R x n)) ∧
    (∀ y : ↥(boundaryPoints n (EuclideanHalfSpace n)),
      Nonempty (pointH R y (n - 1) ≅ ModuleCat.of R R) ∧
      ∀ k : ℕ, k ≠ n - 1 → Subsingleton ↥(pointH R y k)) := by
  intro R _ n _
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨LocalModels.euclidean_point_iso R x,
      fun k hk => LocalModels.euclidean_point_vanish R x k hk⟩
  · intro x hx
    exact ⟨LocalModels.halfspace_interior_iso R x hx,
      fun k hk => LocalModels.halfspace_interior_vanish R x hx k hk⟩
  · intro x hx
    exact LocalModels.halfspace_boundary_vanish R x hx
  · intro y
    exact ⟨LocalModels.boundary_point_iso R m y,
      fun k hk => LocalModels.boundary_point_vanish R m y k hk⟩

end ImplicitAtlas.Full.XP
end
