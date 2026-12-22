import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.VA.TwistedPartial

noncomputable section
namespace ImplicitAtlas.Full.VA

open scoped TensorProduct
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R]
example (M L : ModuleCat.{0} R) (G : Type)
    (ρ : G → (M ⊗[R] Module.Dual R L) →ₗ[R] (M ⊗[R] Module.Dual R L))
    (z : M ⊗[R] Module.Dual R L) :
    z ∈ fixedTerm R M L G ρ ↔ ∀ g, ρ g z = z := Iff.rfl
example (I J : Finset ι) (K : KSet X) (n : ℕ) :
    rawChains A R I J K n = (HA.singularPair R (supp A I J K)ᶜ).X n := rfl
example (I J : Finset ι) (K : KSet X) (n : ℕ) :
    (twistedChains A R I J K).X n = asModule R
      (fixedTerm R (rawChains A R I J K n) (GA.ObsLine A.lab Finset.univ R)
        (GA.Gamma A.lab Finset.univ) (twistAction A R I J K n)) :=
  twistedChains_obj A R I J K n
example (I J : Finset ι) (K : KSet X) :
    (partialRel A R I J).obj K =
      ((chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))).extendFunctor (ModuleCat.{0} R)).obj
        (twistedChains A R I J K) := partialRel_obj A R I J K

example {W : Type} [AddCommMonoid W] [Module R W] (S : Submodule R W) : asModule R S =
    (letI : AddCommGroup ↥S := Module.addCommMonoidToAddCommGroup R
     ModuleCat.of R ↥S) := rfl

end ImplicitAtlas.Full.VA
end
