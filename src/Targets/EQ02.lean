import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EQ.BorelDress
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.Full.EQ.CircleAtlas

noncomputable section
namespace ImplicitAtlas.Full.EQ

example (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (a : Rotation X) (U : Set X) :
    orbitUnits R a U ↔ ∀ x ∈ U, {t | a.act t x = x}.Finite ∧
      IsUnit ((Nat.card ↥{t | a.act t x = x}) : R) := Iff.rfl
example {X E Γ S : Type} [TopologicalSpace X] (a : Rotation X)
    (g : Γ → X → X) (ob : X → E) (reg bd : Set X) (s : X → S) :
    chartActionLaws a g ob reg bd s ↔
      ∀ t x, (∀ h, a.act t (g h x) = g h (a.act t x)) ∧
        ob (a.act t x) = ob x ∧ (a.act t x ∈ reg ↔ x ∈ reg) ∧
        (a.act t x ∈ bd ↔ x ∈ bd) ∧ s (a.act t x) = s x := Iff.rfl
example {X : Type} [TopologicalSpace X] (a : Rotation X)
    (L : X → Type) (f : ∀ x, ↥(rotationStab a x) → L x → L x) :
    trivialStabOnLine a L f ↔ ∀ x t v, f x t v = v := Iff.rfl

end ImplicitAtlas.Full.EQ
end
