import ImplicitAtlas.Specs.Full.FA.DecompositionOrder

/-! Pardon §7.1, (7.1.3)–(7.1.6) and Definition 7.1.7.
The vertex and breakpoint embeddings of a coarsening are determined by its ends. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens
variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {a b : FlowFactors t}

/-- A repeated breakpoint forces a zero-dimensional factor. Its action increases
strictly, so the breakpoint positions, with action as tie-breaker, distinguish the slots. -/
private theorem breakpoint_strictMono (u : FlowFactors t) :
    StrictMono fun i => toLex (u.a i, P.action _ (u.label i)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rcases (u.a_mono (Fin.castSucc_le_succ i)).lt_or_eq with h | h
  · exact Prod.Lex.left _ _ h
  · have ha := (u.admissible i).resolve_left (not_lt_of_ge h.ge)
    change toLex (u.a i.castSucc, P.action _ (u.label i.castSucc)) <
      toLex (u.a i.succ, P.action _ (u.label i.succ))
    rw (occs := .pos [1]) [h]
    exact Prod.Lex.right _ ha

/-- Compare the two embeddings before using proof irrelevance for their laws. -/
theorem witness_unique (c d : Coarsens a b) : c = d := by
  have hj : c.ιj = d.ιj := by
    funext k
    exact b.j_mono.injective ((c.j_comp k).trans (d.j_comp k).symm)
  have ha : c.ιa = d.ιa := by
    funext k
    have pos : a.a (c.ιa k) = a.a (d.ιa k) := by
      apply d.ιj_mono.injective
      rw [← hj, ← c.a_comp, hj, ← d.a_comp]
    have gen := (c.label_comp k).symm.trans (d.label_comp k)
    have act := congrArg (fun z : P.total => P.action z.1 z.2) gen
    apply (breakpoint_strictMono a).injective
    exact congrArg toLex (Prod.ext pos act)
  cases c
  cases d
  cases ha
  cases hj
  rfl

/-- In particular, elementary product and face maps have unique position data. -/
theorem elementary_unique (c d : Coarsens a b)
    (_hc : c.IsProd ∨ c.IsFace) (_hd : d.IsProd ∨ d.IsFace) : c = d :=
  witness_unique c d

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
end
