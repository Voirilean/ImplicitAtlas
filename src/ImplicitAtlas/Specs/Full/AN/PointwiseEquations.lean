import Mathlib

/-!
# Pointwise tangent-space formulas of the GW and Floer equations

Pardon, arXiv:1309.2370v6, (B.1.5) (p. 137), (C.1.1) (p. 165) and (C.1.7) (p. 169).

At a point `x` of a nodal curve, `j` is the complex structure of the tangent space `T_x C` and `J`
the almost complex structure of the target tangent space `T_{u(x)} X`.  Tangent vectors are not
given any structure here: `U` stands for `T_x C` and is an arbitrary type; `V` stands for the
target tangent space and carries the real vector space structure.  The derivative `du : U → V` and
the perturbation `L : U → V` (the value of `λ(e)(x₁, …, x_r, ·, u(·))` at `x`) are plain functions.

* **(B.1.5)**, the equation defining `M̄(X)`:  `∂̄u + λ(e)(x₁, …, x_r, ·, u(·)) = 0`.  Here
  `∂̄u = (du)^{0,1} = ½ (du + J ∘ du ∘ j)` is the antilinear part of `du`, and `λ` takes values in
  `Ω^{0,1} ⊗_ℂ TX`: the fibre of this bundle is the space of `ℂ`-antilinear maps `T_x C → T_{u(x)} X`,
  so the perturbation is *already* of type `(0,1)` and is added outside the projection
  (`gwResidual`).
* **(C.1.1)** and **(C.1.7)**, the Floer equation:
  `(du + 2 d(proj_{S¹} A) ⊗ X_H(…) + λ(e)(…))^{0,1}_J = 0`.  The projection to type `(0,1)` is taken
  of the *whole* sum `du + 2 dt ⊗ X_H + λ`, and the factor `2` is that of the source formula
  (`floerResidual`; `dt` is the real-valued one-form `d(proj_{S¹} A)` and `Xh` the value of the
  Hamiltonian vector field).

No compactness, regularity or Fredholm property of any local model enters these definitions; they are
formulas on a single tangent space.

## Contents

* `antilinearPart`, `IsAntilinear`, `gwResidual`, `floerResidual` — the four definitions;
* consistency lemmas (all proved): the projection is the identity on antilinear maps
  (`antilinearPart_of_isAntilinear`), its values are antilinear (`isAntilinear_antilinearPart`), it
  is additive (`antilinearPart_add`), and for an antilinear perturbation the residuals equal the
  projection of the whole sum (`gwResidual_eq_antilinearPart`, `floerResidual_eq`) — which is why
  `λ ∈ Ω^{0,1} ⊗ TX` may be added inside or outside the projection.
-/

noncomputable section

namespace ImplicitAtlas.Full.AN

variable {U V : Type}

/-- The `(0,1)`-part (antilinear part) of a derivative `du : T_x C → T_{u(x)} X`:
`∂̄u = ½ (du + J ∘ du ∘ j)`. -/
def antilinearPart [AddCommGroup V] [Module ℝ V] (j : U → U) (J : V → V) (du : U → V) (v : U) : V :=
  (1 / 2 : ℝ) • (du v + J (du (j v)))

/-- `L : T_x C → T_{u(x)} X` is `ℂ`-antilinear: `L ∘ j = -J ∘ L`.  This describes the fibre of
`Ω^{0,1} ⊗_ℂ TX` at `x`. -/
def IsAntilinear [Neg V] (j : U → U) (J : V → V) (L : U → V) : Prop :=
  ∀ v : U, L (j v) = -J (L v)

/-- **The pointwise Gromov–Witten residual** of (B.1.5): `∂̄u + λ(e)(…)`.  The perturbation `L` is
already a `(0,1)`-form and is added outside the projection. -/
def gwResidual [AddCommGroup V] [Module ℝ V] (j : U → U) (J : V → V) (du L : U → V) (v : U) : V :=
  antilinearPart j J du v + L v

/-- **The pointwise Floer residual** of (C.1.1), (C.1.7): the `(0,1)`-part of the whole sum
`du + 2 dt ⊗ X_H + λ`.  The factor `2` is taken verbatim from the source. -/
def floerResidual [AddCommGroup V] [Module ℝ V] (j : U → U) (J : V → V) (du L : U → V)
    (dt : U → ℝ) (Xh : V) (v : U) : V :=
  antilinearPart j J (fun w => du w + (2 * dt w) • Xh + L w) v

section Lemmas

variable [AddCommGroup V] [Module ℝ V] {j : U → U}

/-- The antilinear part is additive in `du`. -/
theorem antilinearPart_add (J : V →ₗ[ℝ] V) (du₁ du₂ : U → V) (v : U) :
    antilinearPart j (⇑J) (fun w => du₁ w + du₂ w) v =
      antilinearPart j (⇑J) du₁ v + antilinearPart j (⇑J) du₂ v := by
  simp only [antilinearPart, map_add, smul_add]
  abel

/-- **The projection is the identity on antilinear maps.**  (For `J² = -1`.) -/
theorem antilinearPart_of_isAntilinear (J : V →ₗ[ℝ] V) (hJ : ∀ w, J (J w) = -w) {L : U → V}
    (h : IsAntilinear j (⇑J) L) (v : U) : antilinearPart j (⇑J) L v = L v := by
  unfold antilinearPart
  rw [h v, map_neg, hJ, neg_neg, ← two_smul ℝ (L v), smul_smul]
  norm_num

/-- **The antilinear part is antilinear.**  If `J² = -1` and `du ∘ j² = - du` (as for a linear `du`
and `j² = -1`), then `antilinearPart j J du` satisfies `L ∘ j = -J ∘ L`. -/
theorem isAntilinear_antilinearPart (J : V →ₗ[ℝ] V) (hJ : ∀ w, J (J w) = -w) (du : U → V)
    (hj : ∀ v, du (j (j v)) = -du v) : IsAntilinear j (⇑J) (antilinearPart j (⇑J) du) := by
  intro v
  simp only [antilinearPart, hj, map_neg, map_add, map_smul, hJ]
  module

/-- The residual of (B.1.5) vanishes iff the antilinear part of `du` is minus the perturbation. -/
theorem gwResidual_eq_zero_iff (J : V → V) (du L : U → V) (v : U) :
    gwResidual j J du L v = 0 ↔ antilinearPart j J du v = -L v := by
  unfold gwResidual
  exact add_eq_zero_iff_eq_neg

/-- For an antilinear perturbation, adding `λ` outside or inside the projection is the same:
`∂̄u + L = (du + L)^{0,1}`. -/
theorem gwResidual_eq_antilinearPart (J : V →ₗ[ℝ] V) (hJ : ∀ w, J (J w) = -w) {du L : U → V}
    (h : IsAntilinear j (⇑J) L) (v : U) :
    gwResidual j (⇑J) du L v = antilinearPart j (⇑J) (fun w => du w + L w) v := by
  rw [antilinearPart_add J du L v, antilinearPart_of_isAntilinear J hJ h v]
  rfl

/-- For an antilinear perturbation the Floer residual is the antilinear part of `du + 2 dt ⊗ X_H`
plus `L`. -/
theorem floerResidual_eq (J : V →ₗ[ℝ] V) (hJ : ∀ w, J (J w) = -w) {du L : U → V}
    (h : IsAntilinear j (⇑J) L) (dt : U → ℝ) (Xh : V) (v : U) :
    floerResidual j (⇑J) du L dt Xh v =
      antilinearPart j (⇑J) (fun w => du w + (2 * dt w) • Xh) v + L v := by
  unfold floerResidual
  rw [antilinearPart_add J (fun w => du w + (2 * dt w) • Xh) L v,
    antilinearPart_of_isAntilinear J hJ h v]

/-- Without the Hamiltonian term the Floer residual is the antilinear part of `du + L`. -/
theorem floerResidual_of_dt_eq_zero (J : V → V) (du L : U → V) (Xh : V) (v : U) :
    floerResidual j J du L (fun _ => 0) Xh v = antilinearPart j J (fun w => du w + L w) v := by
  simp [floerResidual]

end Lemmas

end ImplicitAtlas.Full.AN

end
