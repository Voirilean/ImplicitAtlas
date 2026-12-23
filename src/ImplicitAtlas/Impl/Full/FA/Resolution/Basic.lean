import ImplicitAtlas.Specs.Full.FA.Resolution

/-!
# Implementation entry for §7.5 (card FA06): named forms of the two definitional targets

The proofs of §7.5 (Proposition 7.5.5 and its lemmas) belong to the later cards.  This module only
records the two definitional unfoldings that the locked target of FA06 checks by `rfl` as named
lemmas, so that downstream cards can `rw` with them instead of repeating `rfl`.  Both are
definitional (`systemBoundary` and `boundaryLifting` are `def`s whose bodies are the displayed
expressions); no proof content is claimed.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

namespace Resolution

/-- `systemBoundary` unfolds to the signed sum (7.5.1): the sum of the product terms over the
vertices `0, …, n` minus the sum of the inner face terms, with the signs `flowSign k g`
(`g = gr p`).  Definitional. -/
theorem systemBoundary_eq {M : Type} [AddCommGroup M] {P : ℕ → Type}
    (n : ℕ) (g : ℤ) (products : ∀ k, P k →₀ M) (faces : ℕ → M) :
    systemBoundary n g products faces =
    (∑ k ∈ Finset.range (n+1), flowSign k g • ((products k).sum fun _ x => x)) -
    (∑ k ∈ Finset.Ico 1 n, flowSign k g • faces k) := rfl

/-- `boundaryLifting π` unfolds to: every system `b : LiftBoundary π σ` of lifted faces of an
`n`-simplex `σ : Z.cell n` (`n ≥ 0`) is realised by a simplex `τ : T.cell n` above `σ` whose faces
are the prescribed ones.  This is Proposition 7.5.5 in face-data form.  Definitional. -/
theorem boundaryLifting_iff {T Z : SemiBase} (π : SemiMap T Z) :
    boundaryLifting π ↔
    ∀ (n : ℕ) (σ : Z.cell n) (b : LiftBoundary π σ), ∃ τ : T.cell n,
      π.app n τ = σ ∧ ∀ m h f hf, T.face τ f hf = b.part m h f hf := Iff.rfl

end Resolution

end ImplicitAtlas.Full.FA
end
