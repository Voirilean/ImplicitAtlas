import ImplicitAtlas.Specs.Full.HF.ContinuationSimplex

/-! Pointwise transversality and the sign of the auxiliary flow in (10.1.2). -/
noncomputable section
namespace ImplicitAtlas.Full.MC

def transverseTangents {V : Type} [AddCommGroup V] [Module ℝ V]
    (U S : Submodule ℝ V) : Prop := U ⊔ S = ⊤

theorem transverseTangents_comm {V : Type} [AddCommGroup V] [Module ℝ V]
    (U S : Submodule ℝ V) : transverseTangents U S ↔ transverseTangents S U := by
  unfold transverseTangents
  rw [sup_comm]

/-- In the simplex factor the velocity prescribed in (10.1.2) is minus
the ordinary derivative of the corresponding summand of HF.simplexPotential. -/
theorem simplexVelocity_sign {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    HF.simplexVelocity x i = -deriv (fun t : ℝ => Real.cos (Real.pi * t)) (x i) := by
  have h := ((hasDerivAt_id' (x i)).const_mul Real.pi).cos
  rw [HF.simplexVelocity_eq, h.deriv]
  ring

end ImplicitAtlas.Full.MC
end
