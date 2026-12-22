import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.RigidCech
import ImplicitAtlas.Specs.Full.SA.SteenrodChains
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Specs.Full.DR.RelativePairing
import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass

noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R]
example (C : CochainComplex (ModuleCat.{0} R) ℤ) (d : ℤ)
    (u : C.X d →ₗ[R] R) (φ : C.homology d →ₗ[R] R) :
    RepresentsDualClass C d u φ ↔
      (∀ b : C.X (d-1), u (C.d (d-1) d b) = 0) ∧
      ∀ z : C.cycles d, φ (C.homologyπ d z) = u (C.iCycles d z) := Iff.rfl

end ImplicitAtlas.Full.SA
end
