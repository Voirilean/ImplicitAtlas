import ImplicitAtlas.Specs.Full.FA.FlowFactorsConcat

/-! Product witnesses in Pardon, Definitions 7.1.6 and 7.1.7. -/

namespace ImplicitAtlas.Full.FA.FlowFactors
variable {Z : SemiBase} {P : Generators Z}
variable (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (a : FlowFactors (t.left k q hl)) (b : FlowFactors (t.right k q hr))

/-- A factorwise condition holds on the concatenation precisely when it holds on
both inputs. This applies both to non-initial values and to membership in the support. -/
theorem concat_forall_factor_iff (Q : FlowTriple P → Prop) :
    (∀ i, Q ((concat t k q hl hr a b).factor i)) ↔
      (∀ j, Q (a.factor j)) ∧ (∀ j, Q (b.factor j)) := by
  constructor
  · intro h
    constructor
    · intro j
      let i : Fin (a.m+b.m) := ⟨j.val, by omega⟩
      rw [← concat_factor_left t k q hl hr a b i j rfl]
      exact h i
    · intro j
      let i : Fin (a.m+b.m) := ⟨a.m+j.val, by omega⟩
      rw [← concat_factor_right t k q hl hr a b i j rfl]
      exact h i
  · rintro ⟨ha,hb⟩ i
    rcases concat_factor t k q hl hr a b i with ⟨j,_,e⟩ | ⟨j,_,e⟩
    · rw [e]
      exact ha j
    · rw [e]
      exact hb j

/-- The witness formulation in Definition 7.1.6 is closed under (7.1.1). -/
theorem product_witness (Q : FlowTriple P → Prop)
    (ha : ∃ u : FlowFactors (t.left k q hl), ∀ i, Q (u.factor i))
    (hb : ∃ v : FlowFactors (t.right k q hr), ∀ i, Q (v.factor i)) :
    ∃ w : FlowFactors t, ∀ i, Q (w.factor i) := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨concat t k q hl hr u v, (concat_forall_factor_iff t k q hl hr u v Q).2 ⟨hu,hv⟩⟩

end ImplicitAtlas.Full.FA.FlowFactors
