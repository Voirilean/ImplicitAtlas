import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains

/-!
# EQ07 · implementation layer

The card EQ07 is a SPEC card: all definitions of Pardon §§8.7.2–8.7.4 (the augmented model of
the virtual cochain complexes, F-modules of MF-sets, Proposition 8.7.11) live in
`ImplicitAtlas.Specs.Full.EQ.FlowFaceChains`.  This module anchors the implementation directory
of the card; the proofs of the statements (8.7.28)–(8.7.35) and of Proposition 8.7.11 are the
content of the follow-up cards.
-/

namespace ImplicitAtlas.Impl.Full.EQ.FlowFaceChains

open ImplicitAtlas.Full.EQ

/-- Sanity check of the three locked definitions (they are definitional). -/
theorem locked_definitions (M A : Type) (k : A →₀ ℕ) (q : ℕ) {I J E F : Type} (i : I → J) (t : E → F) :
    augmentedSource M A k = (M × ((a : A) → mfSimplex (k a))) ∧
      augmentedDegree q k = q + k.sum (fun _ n => n) ∧
      (principalMono i t ↔ Function.Injective i ∧ Function.Injective t) :=
  ⟨rfl, rfl, Iff.rfl⟩

end ImplicitAtlas.Impl.Full.EQ.FlowFaceChains
