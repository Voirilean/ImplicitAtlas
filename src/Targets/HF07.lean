import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HF.FreeRankBound

noncomputable section
namespace ImplicitAtlas.Full.HF

example (R : Type) [CommRing R] [Nontrivial R] :
    injectionRankBound R ↔ ∀ (a b : ℕ) (f : (Fin a → R) →ₗ[R] (Fin b → R)),
      Function.Injective f → a ≤ b := Iff.rfl
example (R : Type) [CommRing R] [Nontrivial R] :
    homologyRankBound R ↔ ∀ (m h : ℕ) (d : (Fin m → R) →ₗ[R] (Fin m → R)),
      (∀ x, d (d x) = 0) →
      ∀ q : LinearMap.ker d →ₗ[R] (Fin h → R), Function.Surjective q →
      (∀ x : LinearMap.ker d, q x = 0 ↔ ∃ y, d y = x.val) → h ≤ m := Iff.rfl

end ImplicitAtlas.Full.HF
end
