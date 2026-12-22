import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EQ.BorelDress

noncomputable section
namespace ImplicitAtlas.Full.EQ

example {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (a : Rotation X) (b : Rotation E) (t : Circle) (x : X) (e : E) :
    borelProjection a b (x,e) = borelProjection a b (a.act t x,b.act t e) :=
  Quot.sound (show diagonalOrbit a b (x,e) (a.act t x,b.act t e) from ⟨t,rfl,rfl⟩)
example {A B C D : Type} [Zero C] [Zero D]
    (d : A → B) (p : A → C) (q : B → D) (z : A) :
    z ∈ dressCut d p q ↔ p z = 0 ∧ q (d z) = 0 := Iff.rfl

end ImplicitAtlas.Full.EQ
end
