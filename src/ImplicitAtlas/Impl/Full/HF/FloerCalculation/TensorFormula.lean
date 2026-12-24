import ImplicitAtlas.Impl.Full.HF.ArnoldRankComparison.Components

noncomputable section
open scoped Classical TensorProduct DirectSum
namespace ImplicitAtlas.Full.HF
open FA MC.Comparison
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

/-- The direct sum of the actual integral singular homology groups. -/
abbrev HF08IntegralHomology (X : Type) [TopologicalSpace X] :=
  ⨁ k : ℕ, ↥(HZ X k)

section Tensor
variable (S : Type) [Ring S] (V : ℕ → Type) [∀ k, AddCommGroup (V k)]

/-- Mathlib v4.16.0 distributes the tensor product over a direct
sum as a ℤ-linear equivalence. The inverse is actually S-linear:
its summand map is the algebra-tensor extension of inclusion.
This proves the single tensor product formula rather than assuming it. -/
def hf08_tensorDistribute : (⨁ k : ℕ, S ⊗[ℤ] V k) ≃ₗ[S] (S ⊗[ℤ] (⨁ k : ℕ, V k)) := by
  let f : (⨁ k : ℕ, S ⊗[ℤ] V k) →ₗ[S] (S ⊗[ℤ] (⨁ k : ℕ, V k)) :=
    DirectSum.toModule S ℕ (S ⊗[ℤ] (⨁ k : ℕ, V k))
      (fun k => TensorProduct.AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S)
        (DirectSum.lof ℤ ℕ V k))
  let e := (TensorProduct.directSumRight ℤ S V).symm
  have hf : f.restrictScalars ℤ = e.toLinearMap := by
    apply DirectSum.linearMap_ext ℤ
    intro k
    apply TensorProduct.ext
    apply LinearMap.ext₂
    intro r y
    change f (DirectSum.lof ℤ ℕ (fun i => S ⊗[ℤ] V i) k (r ⊗ₜ[ℤ] y)) =
      e (DirectSum.lof ℤ ℕ (fun i => S ⊗[ℤ] V i) k (r ⊗ₜ[ℤ] y))
    rw [show DirectSum.lof ℤ ℕ (fun i => S ⊗[ℤ] V i) k (r ⊗ₜ[ℤ] y) =
      DirectSum.lof S ℕ (fun i => S ⊗[ℤ] V i) k (r ⊗ₜ[ℤ] y) from rfl]
    rw [show f (DirectSum.lof S ℕ (fun i => S ⊗[ℤ] V i) k (r ⊗ₜ[ℤ] y)) =
      r ⊗ₜ[ℤ] DirectSum.lof ℤ ℕ V k y by
      dsimp [f]
      rw [DirectSum.toModule_lof]
      simp]
    exact (TensorProduct.directSumRight_symm_lof_tmul ℤ r k y).symm
  have hfun : (f : _ → _) = e := by
    funext z
    exact DFunLike.congr_fun hf z
  exact LinearEquiv.ofBijective f (hfun ▸ e.bijective)

end Tensor

def hf08SingularTensorIso {X : Type} [TopologicalSpace X] (D : DiskChain) (x : X)
    (c : sphereGroup D x →+ ℤ) (a : sphereGroup D x →+ ℝ) :
    HF08SingularSum D x c a ≃ₗ[HF08Novikov D x c a]
      (HF08Novikov D x c a ⊗[ℤ] HF08IntegralHomology X) :=
  hf08_tensorDistribute (HF08Novikov D x c a) (fun k => ↥(HZ X k))

end ImplicitAtlas.Full.HF
end
