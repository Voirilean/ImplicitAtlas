import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.DR.ProjectiveModels
import ImplicitAtlas.Specs.Full.DR.ExtensionOfScalars

noncomputable section
namespace ImplicitAtlas.Full.DR

open scoped TensorProduct
variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
example (M : ModuleCat.{0} R) : extendTerm S M = ModuleCat.of S (S ⊗[R] M) := rfl
example {M : ModuleCat.{0} R} (u : M →ₗ[R] R) (s : S) (x : M) :
    extendFunctional S u (s ⊗ₜ[R] x) = s * algebraMap R S (u x) :=
  extendFunctional_tmul S u s x

end ImplicitAtlas.Full.DR
end
