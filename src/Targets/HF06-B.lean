import ImplicitAtlas.Specs.Full.HF.MorseRevisedThickening
noncomputable section
namespace ImplicitAtlas.Full.HF
example {B P Pst : Type} {branch : P → B} {unstable morse : Set B} {marks : Set P}
    (C : MorseContractionData (Pst := Pst) branch unstable morse marks) :
    C.contracted = unstable ∧ unstable ⊆ morse ∧ Set.InjOn C.contract marks ∧
    (∀ c ∈ unstable, ∀ x y : P, branch x = c → branch y = c → C.contract x = C.contract y) := by
  refine ⟨C.contracted_eq,C.unstable_morse,C.preserve_marks,?_⟩
  intro c hc
  exact C.collapse c (by rw [C.contracted_eq]; exact hc)
example {P : Type} (onBlock smooth contracted : Set P) (x : P) :
    x ∈ revisedPerturbationDomain onBlock smooth contracted ↔
    (x ∈ onBlock ∧ x ∈ smooth) ∧ x ∉ contracted := Iff.rfl
example {P : Type} (onBlock smooth contracted : Set P) :
    Disjoint (revisedPerturbationDomain onBlock smooth contracted) contracted := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact hx.2 hx'
end ImplicitAtlas.Full.HF
end
