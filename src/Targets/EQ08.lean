import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EQ.OrbitComparison
import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains
import ImplicitAtlas.Specs.Full.EQ.FlowLocalization

noncomputable section
namespace ImplicitAtlas.Full.EQ

example {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : ClosedPieces X) (q : ClosedPieces Y) (r : ClosedPieces Z) (f : X → Y → Z) :
    productPieces p q r f ↔ ∀ x y, r.side (f x y) = (p.side x || q.side y) := Iff.rfl
example {T : Type} (U V : Set T) : splitThickening U V = ((↥(Vᶜ)) ⊕ (↥(Uᶜ))) := rfl
example {P : Type} (X : ℕ → P → P → Type) (s : ∀ n p q, X n p q → Bool) :
    zeroDegeneracy X s ↔ ∀ p q, p ≠ q → (∀ x, s 0 p q x ≠ false) →
      ∀ n x, s n p q x ≠ false := Iff.rfl
example {A B : Type} [Add A] (tr : B → A) (x : A × B) :
    mixedGysin tr x = x.1 + tr x.2 ∧ mixedZero x = x.1 := ⟨rfl,rfl⟩

end ImplicitAtlas.Full.EQ
end
