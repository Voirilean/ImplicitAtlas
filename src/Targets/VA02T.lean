import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.HA.RelativeShuffle
import ImplicitAtlas.Specs.Full.VA.InvariantComplex

open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι) (I : Finset ι)
example (M L : ModuleCat.{0} R) (G : Type)
    (ρ : G → (M ⊗[R] Module.Dual R L) →ₗ[R] (M ⊗[R] Module.Dual R L))
    (z : M ⊗[R] Module.Dual R L) :
    z ∈ fixedTerm R M L G ρ ↔ ∀ g, ρ g z = z := Iff.rfl
example {W : Type} [AddCommMonoid W] [Module R W] (S : Submodule R W) : asModule R S =
    (letI : AddCommGroup ↥S := Module.addCommMonoidToAddCommGroup R
     ModuleCat.of R ↥S) := rfl


variable (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L I → (C ⟶ C))
example (n : ℕ) (g : GA.Gamma L I) :
    diagonal R L I C ρ n g =
      TensorProduct.map ((ρ g).f n).hom (GA.obsLineAction (R := R) L I g⁻¹).hom.dualMap := rfl
example (n : ℕ) : (fixedChains R L I C ρ).X n =
    asModule R (fixedTerm R (C.X n) (GA.ObsLine L I R) (GA.Gamma L I) (diagonal R L I C ρ n)) :=
  fixedX R L I C ρ n
example (n m : ℕ) (z : (fixedChains R L I C ρ).X n) :
    fixedVal R L I C ρ m (((fixedChains R L I C ρ).d n m).hom z) =
      TensorProduct.map (C.d n m).hom (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R)))
        (fixedVal R L I C ρ n z) := fixedD R L I C ρ n m z
example (D : ChainComplex (ModuleCat.{0} R) ℕ) (σ : GA.Gamma L I → (D ⟶ D))
    (f : C ⟶ D) (h : ∀ g, ρ g ≫ f = f ≫ σ g)
    (n : ℕ) (z : (fixedChains R L I C ρ).X n) :
    fixedVal R L I D σ n (((fixedMap R L I C ρ D σ f h).f n).hom z) =
      TensorProduct.map (f.f n).hom (LinearMap.id (M := Module.Dual R (GA.ObsLine L I R)))
        (fixedVal R L I C ρ n z) := fixedMap_val R L I C ρ D σ f h n z
example (n : ℕ) : Function.Injective (fixedVal R L I C ρ n) := fixedVal_injective R L I C ρ n
example (n : ℕ) : LinearMap.range (fixedVal R L I C ρ n) = fixedTerm R (C.X n) (GA.ObsLine L I R) (GA.Gamma L I) (diagonal R L I C ρ n) := fixedVal_range R L I C ρ n

end ImplicitAtlas.Full.VA
end
