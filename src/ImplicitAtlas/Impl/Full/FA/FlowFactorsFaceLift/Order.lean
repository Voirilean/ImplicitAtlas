import ImplicitAtlas.Specs.Full.FA.FlowFactorsFaceLift

/-! The interior face inclusion on the indexing posets of Pardon, Definition 7.1.7. -/
noncomputable section
namespace ImplicitAtlas.Full.FA.FlowFactors
variable {Z : SemiBase} {P : Generators Z}
variable (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)

theorem insertVertex_le_iff (a b : FlowFactors (t.omit k h0 hn)) :
    insertVertex t k h0 hn a ≤ insertVertex t k h0 hn b ↔ a ≤ b := by
  rw [le_def, le_def]
  constructor
  · rintro ⟨c⟩
    exact ⟨{
      ιa := c.ιa
      ιa_mono := c.ιa_mono
      ιa_first := c.ιa_first
      ιa_last := c.ιa_last
      ιj := c.ιj
      ιj_mono := c.ιj_mono
      j_comp := fun x => (omitPos k h0 hn).strict.injective (c.j_comp x)
      a_comp := c.a_comp
      label_comp := fun x => (insertVertex_label t k h0 hn b x).symm.trans
        ((c.label_comp x).trans (insertVertex_label t k h0 hn a (c.ιa x)))
    }⟩
  · rintro ⟨c⟩
    exact ⟨{
      ιa := c.ιa
      ιa_mono := c.ιa_mono
      ιa_first := c.ιa_first
      ιa_last := c.ιa_last
      ιj := c.ιj
      ιj_mono := c.ιj_mono
      j_comp := fun x => congrArg (omitPos k h0 hn).emb (c.j_comp x)
      a_comp := c.a_comp
      label_comp := fun x => (insertVertex_label t k h0 hn b x).trans
        ((c.label_comp x).trans (insertVertex_label t k h0 hn a (c.ιa x)).symm)
    }⟩

theorem insertVertex_codim (a : FlowFactors (t.omit k h0 hn)) :
    (insertVertex t k h0 hn a).codim = a.codim + 1 := by
  have h := Fintype.card_le_of_injective a.j a.j_mono.injective
  simp only [Fintype.card_fin, FlowTriple.omit_n] at h
  change (a.m - 1) + (t.n - a.ell) = (a.m - 1) + (t.n - 1 - a.ell) + 1
  omega

end ImplicitAtlas.Full.FA.FlowFactors
end
