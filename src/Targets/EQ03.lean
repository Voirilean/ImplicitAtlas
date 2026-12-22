import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EQ.CircleAtlas
import ImplicitAtlas.Specs.Full.VA.AtlasProduct
import ImplicitAtlas.Specs.Full.EQ.CircleVirtual

noncomputable section
namespace ImplicitAtlas.Full.EQ

example {X : Type} [TopologicalSpace X] (a : Rotation X)
    (K : Set (Quot (fun x y : X => ∃ t : Circle, a.act t x = y))) (x : X) :
    x ∈ orbitSupport a K ↔ Quot.mk (fun x y : X => ∃ t : Circle, a.act t x = y) x ∈ K := Iff.rfl
example (d q : ℤ) (n : ℕ) : circleChainDegree d n q = d + (n : ℤ) - q - 1 := rfl
example {A B C D : Type} (f : A → B) (g : A → C) (h : B → D) (l : C → D) :
    pushGysinSquare f g h l ↔ ∀ z, h (f z) = l (g z) := Iff.rfl

end ImplicitAtlas.Full.EQ
end
