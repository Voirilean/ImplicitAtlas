import ImplicitAtlas.Specs.Full.AN.LocalEquations

/-!
# Elementary properties of the pointwise local equations

Pardon (arXiv:1309.2370v6), (B.1.5), (C.1.1), (C.1.7).  These are the target forms of the card
`AN01`, their normalization without the factor `½`, additivity in the inputs, linearity in the
direction, and the fact that the Floer residual is the GW residual of `du + 2 dt ⊗ X_H`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Impl.Full.AN.LocalEquations

open ImplicitAtlas.Full.AN

variable {U V : Type} [AddCommGroup V] [Module ℝ V] {j : U → U}

/-! ### The target forms -/

/-- The residual (B.1.5) in the form fixed by the target of card `AN01`. -/
theorem gwResidual_apply (j : U → U) (J : V → V) (du L : U → V) (v : U) :
    gwResidual j J du L v = (1 / 2 : ℝ) • (du v + J (du (j v))) + L v := rfl

/-- The residual (C.1.1), (C.1.7) in the form fixed by the target of card `AN01`. -/
theorem floerResidual_apply (j : U → U) (J : V → V) (du L : U → V) (dt : U → ℝ) (Xh : V)
    (v : U) :
    floerResidual j J du L dt Xh v =
      (1 / 2 : ℝ) • ((du v + (2 * dt v) • Xh + L v) +
        J (du (j v) + (2 * dt (j v)) • Xh + L (j v))) := rfl

/-- (B.1.5) as antilinear part plus perturbation. -/
theorem gwResidual_apply' (j : U → U) (J : V → V) (du L : U → V) (v : U) :
    gwResidual j J du L v = antilinearPart j J du v + L v := rfl

/-- (C.1.1), (C.1.7): the perturbation is folded into the antilinear part. -/
theorem floerResidual_apply' (j : U → U) (J : V → V) (du L : U → V) (dt : U → ℝ) (Xh : V)
    (v : U) :
    floerResidual j J du L dt Xh v =
      antilinearPart j J (fun w => du w + (2 * dt w) • Xh + L w) v := rfl

/-! ### Vanishing -/

/-- Vanishing of (B.1.5) without the factor `½`. -/
theorem gwResidual_eq_zero_iff (j : U → U) (J : V → V) (du L : U → V) (v : U) :
    gwResidual j J du L v = 0 ↔ du v + J (du (j v)) = -((2 : ℝ) • L v) := by
  rw [gwResidual_apply, eq_neg_iff_add_eq_zero]
  constructor
  · intro h
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (du v + J (du (j v))) + L v) = (0 : V) := by
      rw [h, smul_zero]
    rw [smul_add, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, two_smul] at h2
    rw [two_smul]
    exact h2
  · intro h
    have hA : du v + J (du (j v)) = -((2 : ℝ) • L v) := (eq_neg_iff_add_eq_zero).2 h
    rw [hA, smul_neg, smul_smul, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_smul,
      neg_add_cancel]

/-- Vanishing of (C.1.1), (C.1.7) without the factor `½`. -/
theorem floerResidual_eq_zero_iff (j : U → U) (J : V → V) (du L : U → V) (dt : U → ℝ) (Xh : V)
    (v : U) :
    floerResidual j J du L dt Xh v = 0 ↔
      (du v + (2 * dt v) • Xh + L v) +
        J (du (j v) + (2 * dt (j v)) • Xh + L (j v)) = 0 := by
  constructor
  · intro h
    have h2 : (2 : ℝ) • floerResidual j J du L dt Xh v = (2 : ℝ) • (0 : V) := by
      rw [h, smul_zero]
    rw [floerResidual_apply, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
      smul_zero] at h2
    exact h2
  · intro h
    rw [floerResidual_apply, h, smul_zero]

/-- Vanishing of (B.1.5) as an equation for the antilinear part. -/
theorem gwResidual_eq_zero_iff' (j : U → U) (J : V → V) (du L : U → V) (v : U) :
    gwResidual j J du L v = 0 ↔ antilinearPart j J du v = -L v := by
  rw [gwResidual_apply', eq_neg_iff_add_eq_zero]

/-- Vanishing of (C.1.1), (C.1.7) as the vanishing of the antilinear part of `du + 2 dt ⊗ X_H + L`. -/
theorem floerResidual_eq_zero_iff' (j : U → U) (J : V → V) (du L : U → V) (dt : U → ℝ) (Xh : V)
    (v : U) :
    floerResidual j J du L dt Xh v = 0 ↔
      antilinearPart j J (fun w => du w + (2 * dt w) • Xh + L w) v = 0 :=
  Iff.rfl

/-- The GW residual with vanishing perturbation is the antilinear part. -/
theorem gwResidual_zero_perturbation (j : U → U) (J : V → V) (du : U → V) (v : U) :
    gwResidual j J du 0 v = antilinearPart j J du v := by
  simp only [gwResidual_apply', Pi.zero_apply, add_zero]

/-- The Floer residual with vanishing time form is the antilinear part of `du + L`. -/
theorem floerResidual_dt_zero (j : U → U) (J : V → V) (du L : U → V) (Xh : V) (v : U) :
    floerResidual j J du L (fun _ => (0 : ℝ)) Xh v = antilinearPart j J (fun w => du w + L w) v := by
  simp only [floerResidual_apply', antilinearPart, mul_zero, zero_smul, add_zero]

/-! ### Additivity in the inputs -/

/-- The GW residual is additive in the perturbation. -/
theorem gwResidual_add_perturbation (j : U → U) (J : V → V) (du L₁ L₂ : U → V) (v : U) :
    gwResidual j J du (fun w => L₁ w + L₂ w) v = gwResidual j J du L₁ v + L₂ v := by
  simp only [gwResidual_apply']
  rw [add_assoc]

/-- The GW residual is additive in the derivative. -/
theorem gwResidual_add_derivative (J : V →ₗ[ℝ] V) (du₁ du₂ L : U → V) (v : U) :
    gwResidual j (⇑J) (fun w => du₁ w + du₂ w) L v
      = gwResidual j (⇑J) du₁ 0 v + gwResidual j (⇑J) du₂ L v := by
  show antilinearPart j (⇑J) (fun w => du₁ w + du₂ w) v + L v = _
  rw [antilinearPart_add J du₁ du₂ v]
  simp only [gwResidual_apply', Pi.zero_apply, add_zero, add_assoc]

/-- The GW residual is homogeneous in the perturbation. -/
theorem gwResidual_smul_perturbation (j : U → U) (J : V → V) (du L : U → V) (c : ℝ) (v : U) :
    gwResidual j J du (fun w => c • L w) v = antilinearPart j J du v + c • L v := rfl

/-- The residual is homogeneous in the direction for linear inputs (the instance of (B.1.5)
on a vector space with `j`, `J`, `du`, `L` linear). -/
theorem gwResidual_smul_direction [AddCommGroup U] [Module ℝ U] (j : U →ₗ[ℝ] U)
    (J : V →ₗ[ℝ] V) (du L : U →ₗ[ℝ] V) (v : U) (c : ℝ) :
    gwResidual (⇑j) (⇑J) (⇑du) (⇑L) (c • v) = c • gwResidual (⇑j) (⇑J) (⇑du) (⇑L) v := by
  simp only [gwResidual_apply, map_smul, smul_add, smul_smul, mul_comm (1 / 2 : ℝ)]

/-! ### The Floer residual is the GW residual of the Hamiltonian deformation -/

/-- Once `L` is `J`-antilinear and `J² = -1`, the Floer residual (C.1.1) is the GW residual
(B.1.5) of `du + 2 dt ⊗ X_H` with the same perturbation. -/
theorem floerResidual_eq_gwResidual (J : V →ₗ[ℝ] V) (hJ : ∀ w, J (J w) = -w) {du L : U → V}
    (h : IsAntilinear j (⇑J) L) (dt : U → ℝ) (Xh : V) (v : U) :
    floerResidual j (⇑J) du L dt Xh v
      = gwResidual j (⇑J) (fun w => du w + (2 * dt w) • Xh) L v := by
  rw [floerResidual_apply', gwResidual_apply']
  show (1 / 2 : ℝ) • (du v + (2 * dt v) • Xh + L v
      + (⇑J) (du (j v) + (2 * dt (j v)) • Xh + L (j v)))
    = (1 / 2 : ℝ) • (du v + (2 * dt v) • Xh + (⇑J) (du (j v) + (2 * dt (j v)) • Xh)) + L v
  have key : du v + (2 * dt v) • Xh + L v
      + (⇑J) (du (j v) + (2 * dt (j v)) • Xh + L (j v))
      = (du v + (2 * dt v) • Xh + (⇑J) (du (j v) + (2 * dt (j v)) • Xh)) + (2 : ℝ) • L v := by
    rw [two_smul]
    simp only [map_add, h v, map_neg, hJ, neg_neg, add_assoc, add_comm, add_left_comm]
  rw [key, smul_add, smul_smul, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, one_smul]

end ImplicitAtlas.Impl.Full.AN.LocalEquations

end
