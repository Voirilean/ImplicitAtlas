import ImplicitAtlas.Specs.Full.VA.InvariantComplex

/-! Evaluation of a twisted chain at a vector of its coefficient line.
Pardon, Definition 4.2.4, p. 36. -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R]

namespace Twisted
variable (T : ModuleCat.{0} R) (v : T)

/-- Contract the second factor against v. No choice of trivialization is involved. -/
def contract (M : ModuleCat.{0} R) :
    (M ⊗[R] Module.Dual R T) →ₗ[R] M :=
  (TensorProduct.rid R M).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (Module.Dual.eval R T v)

theorem contract_tmul (M : ModuleCat.{0} R) (x : M) (l : Module.Dual R T) :
    contract R T v M (x ⊗ₜ[R] l) = l v • x := by
  simp [contract]

theorem contract_natural {M N : ModuleCat.{0} R} (f : M ⟶ N)
    (z : M ⊗[R] Module.Dual R T) :
    f.hom (contract R T v M z) = contract R T v N (onLeft R T f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x l => simp [onLeft, contract_tmul]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
end Twisted

variable {ι : Type} (L : GA.Labels.{0,0} ι) (I : Finset ι)
variable (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L I → (C ⟶ C))

/-- First include the fixed chains, then evaluate. The target is the full original complex. -/
def fixedEval (v : GA.ObsLine L I R) : fixedChains R L I C ρ ⟶ C where
  f n :=
    letI : AddCommGroup ↥(fixedPart R L I C ρ n) := Module.addCommMonoidToAddCommGroup R
    ModuleCat.ofHom (Twisted.contract R (GA.ObsLine L I R) v (C.X n) ∘ₗ
    fixedVal R L I C ρ n)
  comm' := by
    intro i j _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact Twisted.contract_natural R (GA.ObsLine L I R) v (C.d i j)
      (fixedVal R L I C ρ i z)

end ImplicitAtlas.Full.VA
end
