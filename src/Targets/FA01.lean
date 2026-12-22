import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowIndex

noncomputable section
namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase} {P : Generators Z}
example (t : FlowTriple P) : 0 < t.n ∨ P.action _ t.p < P.action _ t.q := t.allowed
example (t : FlowTriple P) : t.vdim = P.grade _ t.q - P.grade _ t.p + (t.n : ℤ) - 1 := rfl
example (s t : FlowTriple P) : precedes s t ↔
  (s.n < t.n ∧ ∃ (f : Fin (s.n+1) → Fin (t.n+1)) (hf : StrictMono f),
    s.σ = Z.face t.σ f hf) ∨
  ((⟨s.n, s.σ⟩ : Σ n, Z.cell n) = ⟨t.n, t.σ⟩ ∧
   P.action _ t.p ≤ P.action _ s.p ∧ P.action _ s.q ≤ P.action _ t.q ∧
   (P.action _ t.p < P.action _ s.p ∨ P.action _ s.q < P.action _ t.q)) := Iff.rfl

end ImplicitAtlas.Full.FA
end
