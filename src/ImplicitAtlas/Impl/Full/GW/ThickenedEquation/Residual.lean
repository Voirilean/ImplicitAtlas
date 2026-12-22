import Mathlib

/-!
# The residual of the thickened equation (card GW05, auxiliary)

Pardon, *Implicit atlases and virtual fundamental cycles*, arXiv:1309.2370v6, p. 96,
Definition 9.2.3: an `I`-thickened map solves `∂̄ u + ∑_{α ∈ I} λ_α(e_α) = 0` (equation (9.2.1)).
This file isolates the purely linear-algebraic part of that equation: the residual
`b + ∑ᵢ Lᵢ (eᵢ)` of a family of linear maps `Lᵢ : Eᵢ →ₗ[ℝ] Y`, together with the facts used for

* equivariance (`residual_congr`: only the values `Lᵢ eᵢ` matter),
* the identification of the empty index set with the original equation (`residual_of_isEmpty`),
* forgetting entries with vanishing parameter (`residual_restrict`).

Nothing here is geometric.
-/

noncomputable section

namespace ImplicitAtlas.Full.GW

section Residual
variable {I : Type} [Fintype I] {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  {Y : Type} [AddCommGroup Y] [Module ℝ Y]

/-- The residual `b + ∑ᵢ Lᵢ (eᵢ)` of the thickened equation (Pardon (9.2.1)): `b` stands for
the nonlinear term `∂̄ u` and `Lᵢ` for the linear terms `λ_α` pulled back along `(φ_α, u)`. -/
def residual (b : Y) (L : ∀ i, E i →ₗ[ℝ] Y) (e : ∀ i, E i) : Y := b + ∑ i, L i (e i)

/-- The residual only depends on the values `Lᵢ (eᵢ)`; this is what makes termwise
equivariance enough to preserve the equation. -/
theorem residual_congr (b : Y) (L L' : ∀ i, E i →ₗ[ℝ] Y) (e e' : ∀ i, E i)
    (h : ∀ i, L' i (e' i) = L i (e i)) : residual b L' e' = residual b L e := by
  unfold residual
  simp only [h]

/-- The equation `residual b L e = 0` rewritten as `b = -∑ Lᵢ eᵢ`. -/
theorem residual_zero_iff (b : Y) (L : ∀ i, E i →ₗ[ℝ] Y) (e : ∀ i, E i) :
    residual b L e = 0 ↔ b = -∑ i, L i (e i) := by
  unfold residual
  rw [add_eq_zero_iff_eq_neg]

/-- For `I = ∅` the residual is just the nonlinear term. -/
theorem residual_of_isEmpty [IsEmpty I] (b : Y) (L : ∀ i, E i →ₗ[ℝ] Y) (e : ∀ i, E i) :
    residual b L e = b := by
  simp [residual]

/-- With all parameters zero the residual is the nonlinear term. -/
theorem residual_zero_param (b : Y) (L : ∀ i, E i →ₗ[ℝ] Y) : residual b L (fun _ => 0) = b := by
  simp [residual]

/-- Forgetting entries of vanishing parameter does not change the residual. -/
theorem residual_restrict {K : Type} [Fintype K] {F : K → Type} [∀ k, AddCommGroup (F k)]
    [∀ k, Module ℝ (F k)] (f : I ↪ K) (b : Y) (L : ∀ k, F k →ₗ[ℝ] Y) (e : ∀ k, F k)
    (hz : ∀ k, k ∉ Set.range f → e k = 0) :
    residual (E := fun i => F (f i)) b (fun i => L (f i)) (fun i => e (f i)) = residual b L e := by
  unfold residual
  congr 1
  calc ∑ i, L (f i) (e (f i)) = ∑ k ∈ Finset.univ.map f, L k (e k) := by rw [Finset.sum_map]
    _ = ∑ k, L k (e k) := Finset.sum_subset (Finset.subset_univ _) (fun k _ hk => by
        have : e k = 0 := hz k (by simpa using hk)
        simp [this])

end Residual

end ImplicitAtlas.Full.GW

end
