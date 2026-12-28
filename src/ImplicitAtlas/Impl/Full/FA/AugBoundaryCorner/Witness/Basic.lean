import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs

/-!
Sign check of `cornerSign` in codimensions `1` and `2`.
-/

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Witness

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue

theorem proved :
    ∀ (c : GeomContext) (t : FlowTriple c.P),
      cornerSign c t 1 = -((t.vdim.negOnePow : ℤˣ) : ℤ) ∧
        cornerSign c t 2 = ((t.vdim.negOnePow : ℤˣ) : ℤ) := by
  intro c t
  have h1 : (1 * (1 - 1) / 2 : ℕ) = 0 := by norm_num
  have h2 : (2 * (2 - 1) / 2 : ℕ) = 1 := by norm_num
  refine ⟨?_, ?_⟩
  · unfold cornerSign
    rw [h1, pow_zero, neg_one_mul]
  · unfold cornerSign
    rw [h2, pow_one, neg_neg, one_mul]

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Witness
