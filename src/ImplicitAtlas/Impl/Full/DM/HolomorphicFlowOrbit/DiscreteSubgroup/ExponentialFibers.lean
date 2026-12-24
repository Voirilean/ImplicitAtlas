import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Normed.Ring.Units

/-!
# The complex exponential onto the unit group

`exp : ℂ → ℂˣ` is a continuous open surjection whose fibres are the cosets of `2πiℤ`.
-/

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit

/-- The exponential map to the unit group is a continuous open surjection with fibres the
translates of `2πiℤ`. -/
theorem orbitGammaExpFibers :
    ∃ f : ℂ → ℂˣ, Continuous f ∧ IsOpenMap f ∧ Function.Surjective f ∧
      ∀ z u : ℂ, f z = f u ↔
        ∃ n : ℤ, z - u = (n : ℂ) * ((2 * (Real.pi : ℂ)) * Complex.I) := by
  refine ⟨fun z => Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z), ?_, ?_, ?_, ?_⟩
  · refine Units.continuous_iff.mpr ⟨Complex.continuous_exp, ?_⟩
    have h : Continuous fun z => (Complex.exp z)⁻¹ :=
      Complex.continuous_exp.inv₀ Complex.exp_ne_zero
    exact h.congr fun z => by simp
  · intro U hU
    have h : (fun z => Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)) '' U =
        (Units.val : ℂˣ → ℂ) ⁻¹' (Complex.exp '' U) := by
      ext v
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, h⟩
        exact ⟨z, hz, Units.ext h⟩
    rw [h]
    exact (Complex.isOpenMap_exp U hU).preimage Units.continuous_val
  · intro v
    exact ⟨Complex.log v, Units.ext (Complex.exp_log v.ne_zero)⟩
  · intro z u
    rw [Units.ext_iff, Units.val_mk0, Units.val_mk0, Complex.exp_eq_exp_iff_exists_int]
    exact exists_congr fun n => sub_eq_iff_eq_add'.symm

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit
