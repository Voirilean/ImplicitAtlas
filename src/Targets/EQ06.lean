import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EQ.BorelDress
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Specs.Full.EQ.PrincipalFaces

noncomputable section
namespace ImplicitAtlas.Full.EQ

example {N E B : Type} (p : E → B) (g : N → B) (z : principalPullback p g) :
    g z.val.1 = p z.val.2 := z.property
example {M X E : Type} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace E]
    (m : Rotation M) (a : Rotation X) (b : Rotation E) (c : M → E) (f : M → X × E) :
    principalGenerator m a b c f ↔ Continuous f ∧ (∀ z, (f z).2 = c z) ∧
      ∀ t z, f (m.act t z) = (a.act t (f z).1, b.act t (f z).2) := Iff.rfl
example (p q : ℤ) : diagonalProductDegree p q = p + q + 1 := rfl

end ImplicitAtlas.Full.EQ
end
