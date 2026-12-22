import ImplicitAtlas.Specs.Full.FA.FModuleStep

/-! The common-slot case of two elementary products, Pardon §7.1,
(7.1.1) and (7.1.3)–(7.1.6), Definition 7.1.7. -/

namespace ImplicitAtlas.Full.FA.FlowFactors.Coarsens

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P}

/-- Merging at the same slot removes the same breakpoint index, even when
the breakpoint values repeat. Hence both target decompositions agree. -/
theorem prod_same_slot_target {a b₁ b₂ : FlowFactors t}
    (c₁ : Coarsens a b₁) (h₁ : c₁.IsProd)
    (c₂ : Coarsens a b₂) (h₂ : c₂.IsProd)
    (same : (c₁.productPosition h₁).slot.val = (c₂.productPosition h₂).slot.val) :
    b₁ = b₂ := by
  have hm := Nat.succ.inj (h₁.1.trans h₂.1.symm)
  have he₁ := h₁.2
  have he₂ := h₂.2
  rcases a with ⟨m, l, j, _, _, _, a, _, _, _, p, _, _, _⟩
  rcases b₁ with ⟨m₁, l₁, j₁, _, _, _, a₁, _, _, _, p₁, _, _, _⟩
  rcases b₂ with ⟨m₂, l₂, j₂, _, _, _, a₂, _, _, _, p₂, _, _, _⟩
  change m₁ = m₂ at hm
  change l₁ = l at he₁
  change l₂ = l at he₂
  subst m₂ l₁ l₂
  -- Both embeddings skip precisely the index following the common slot.
  have ea : c₁.ιa = c₂.ιa := by
    funext i
    apply Fin.ext
    rw [(c₁.productPosition h₁).skip i, (c₂.productPosition h₂).skip i, same]
  -- A product preserves the length of the strictly ordered vertex chain.
  have e₁ : c₁.ιj = id := le_antisymm c₁.ιj_mono.le_id c₁.ιj_mono.id_le
  have e₂ : c₂.ιj = id := le_antisymm c₂.ιj_mono.le_id c₂.ιj_mono.id_le
  have hj : j₁ = j₂ := by
    funext k
    have h := (c₁.j_comp k).trans (c₂.j_comp k).symm
    rw [e₁, e₂] at h
    exact h
  subst j₂
  have ha : a₁ = a₂ := by
    funext i
    have h := c₁.a_comp i
    rw [ea, e₁] at h
    have g := c₂.a_comp i
    rw [e₂] at g
    exact h.trans g.symm
  subst a₂
  -- The label fibers now coincide, so equality in the total space suffices.
  have hp : p₁ = p₂ := by
    funext i
    have h := c₁.label_comp i
    rw [ea] at h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (h.trans (c₂.label_comp i).symm)).2
  subst p₂
  rfl

end ImplicitAtlas.Full.FA.FlowFactors.Coarsens
