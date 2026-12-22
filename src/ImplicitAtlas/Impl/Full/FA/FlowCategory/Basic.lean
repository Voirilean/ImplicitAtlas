import ImplicitAtlas.Specs.Full.FA.FlowCategory

/-!
# FA03-A: elementary lemmas for flow category diagrams (Definition 7.2.1)

Directly provable consequences of the definitions in
`ImplicitAtlas.Specs.Full.FA.FlowCategory`: `flowFiniteness` for an empty family of spaces, and
injectivity of the free action of `H` on the generators and of its lift to triples.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]

/-- Definition 7.2.1 (iv)–(v) holds vacuously for a family of empty spaces. -/
theorem flowFiniteness_of_isEmpty {P Q : Type*} (a : P → ℝ) (b : Q → ℝ) (X : P → Q → Type*)
    [∀ p q, IsEmpty (X p q)] : flowFiniteness a b X := by
  refine ⟨fun p M => Set.Finite.subset Set.finite_empty ?_, 0, fun _ _ h => isEmptyElim h.some⟩
  intro q hq
  have h' : Nonempty (X p q) ∧ b q < a p + M := hq
  exact absurd h'.1 (fun ne => isEmptyElim ne.some)

/-- The free action of `H` on the generators (Definition 7.2.1 (vi)) is injective in `h`. -/
theorem GeneratorAction.act_injective (ρ : GeneratorAction Z P H) (z : Z.cell 0) (p : P.gen z) :
    Function.Injective (fun g : H => ρ.act z g p) := by
  intro g g' h
  have h : ρ.act z g p = ρ.act z g' p := h
  have h1 : ρ.act z (g'⁻¹ * g) p = p := by
    rw [ρ.act_mul, h, ← ρ.act_mul, inv_mul_cancel, ρ.act_one]
  have h2 : g'⁻¹ * g = 1 := ρ.free z (g'⁻¹ * g) p h1
  calc g = g' * (g'⁻¹ * g) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = g' := by rw [h2, mul_one]

/-- The action on triples (Definition 7.2.1 (vii)) keeps the simplex. -/
theorem GeneratorAction.triple_n (ρ : GeneratorAction Z P H) (g : H) (t : FlowTriple P) :
    (ρ.triple g t).n = t.n := rfl

theorem GeneratorAction.triple_σ (ρ : GeneratorAction Z P H) (g : H) (t : FlowTriple P) :
    (ρ.triple g t).σ = t.σ := rfl

theorem GeneratorAction.triple_p (ρ : GeneratorAction Z P H) (g : H) (t : FlowTriple P) :
    (ρ.triple g t).p = ρ.act _ g t.p := rfl

theorem GeneratorAction.triple_q (ρ : GeneratorAction Z P H) (g : H) (t : FlowTriple P) :
    (ρ.triple g t).q = ρ.act _ g t.q := rfl

/-- Acting by `g⁻¹` after `g` is the identity on triples. -/
theorem GeneratorAction.triple_inv (ρ : GeneratorAction Z P H) (g : H) (t : FlowTriple P) :
    ρ.triple g⁻¹ (ρ.triple g t) = t := by
  rw [← ρ.triple_mul, inv_mul_cancel, ρ.triple_one]

/-- The action on triples (Definition 7.2.1 (vii)) is injective. -/
theorem GeneratorAction.triple_injective (ρ : GeneratorAction Z P H) (g : H) :
    Function.Injective (ρ.triple g) := by
  intro t t' h
  have h' : ρ.triple g⁻¹ (ρ.triple g t) = ρ.triple g⁻¹ (ρ.triple g t') := by rw [h]
  rw [ρ.triple_inv, ρ.triple_inv] at h'
  exact h'

end ImplicitAtlas.Full.FA
end
