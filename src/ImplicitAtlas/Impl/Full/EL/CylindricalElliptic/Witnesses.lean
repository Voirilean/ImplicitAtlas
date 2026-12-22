import Mathlib
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic

/-!
# Witnesses for `Specs.Full.EL.CylindricalElliptic` (card EL04W)

Sanity checks that the notions of the specification are not empty and have the intended meaning;
none of them is a Fredholm or Lockhart–McOwen statement.

* `isClassRealization_real`: `IsClassRealization` is satisfied by the identity realization of `ℝ`
  by itself, so the notion of a Banach realization of a space of representatives is consistent.
* `cylindricalDbar_bubble_coeffs`: on a bubble end the (0,1)-operator `½ (∇_s + (2π)⁻¹ J ∇_t)` in
  the parallel transport frame (`Γ = 0`) has exactly the coefficients prescribed by the bubble
  clause of `EndSpectralData.Consistent`: `a₁ = ½`, `a₀ = ½ (2π)⁻¹ J`, `b = 0`.
* `admissibleEndWeights_example`: weights `δ_b = δ_m = ½` against a single orbit of gap `1`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

/-- The identity realization of `ℝ` (representatives are the elements themselves). -/
theorem isClassRealization_real :
    IsClassRealization ℝ (fun x t : ℝ => x = t) (Set.univ : Set ℝ) (fun t => |t|) where
  exists_rep x := ⟨x, rfl⟩
  rep_mem _ _ _ := Set.mem_univ _
  norm_rep x t h := by subst h; exact Real.norm_eq_abs x
  rel_add x y s t hs ht := by subst hs; subst ht; rfl
  rel_smul c x t h := by subst h; rfl
  surj t _ := ⟨t, rfl⟩
  unique x y t hx hy := hx.trans hy.symm

section Dbar

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coefficients of the (0,1)-operator on a bubble end in the parallel transport frame. -/
theorem cylindricalDbar_bubble_coeffs (J : Matrix ι ι ℝ) (y : PlaneCoord) :
    (cylindricalDbar (2 * Real.pi)⁻¹ (fun _ => J) (fun _ => 0) (fun _ => 0) (fun _ => 0)).A y 1 =
        (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) ∧
      (cylindricalDbar (2 * Real.pi)⁻¹ (fun _ => J) (fun _ => 0) (fun _ => 0)
          (fun _ => 0)).A y 0 = ((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • J ∧
      (cylindricalDbar (2 * Real.pi)⁻¹ (fun _ => J) (fun _ => 0) (fun _ => 0)
          (fun _ => 0)).B y = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [cylindricalDbar]
  · simp [cylindricalDbar, smul_smul]
  · simp [cylindricalDbar]

end Dbar

/-- One main end with gap `1` and weights `½`, `½`. -/
theorem admissibleEndWeights_example :
    AdmissibleEndWeights (I := Unit) (fun _ => (1 : ℝ)) (1 / 2) (1 / 2) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun _ => by norm_num⟩

end ImplicitAtlas.Full.EL
end
