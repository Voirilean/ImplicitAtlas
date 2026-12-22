import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.DerivedLimit

noncomputable section
namespace ImplicitAtlas.Full.SA

open CategoryTheory
variable {R I : Type} [CommRing R] [Preorder I]
example (F : InverseComplex R I) {i j k : I} (h : i ≤ j) (g : j ≤ k) :
    F.step g ≫ F.step h = F.step (h.trans g) := F.step_comp h g
example (F : InverseComplex R I) (n : ℤ) :
    (derivedLimit F).X n ≃ₗ[R] ((q : ℕ) → (σ : Fin (q+1) →o I) →
      (F.obj (σ 0)).X (n - (q : ℤ))) := limitCoordinates F n

end ImplicitAtlas.Full.SA
end
