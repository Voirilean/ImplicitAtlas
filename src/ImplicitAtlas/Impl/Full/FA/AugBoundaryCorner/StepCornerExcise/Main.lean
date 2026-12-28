import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerExcise.Cross
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerExcise.Uniqueness

/-!
# Entry point for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER_EXCISE`

Assembles the two conjuncts of `StepCornerExciseStatement`:
1. `baseCornerRel_pointCross`: cross-product compatibility of `BaseCornerRel` with `HA.pointCross`.
2. `prodCornerRel_unique`: excision uniqueness of `ProdCornerRel` across a codimension-one face.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerExcise

open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts

theorem proved : StepCornerExciseStatement := by
  intro X S ι _ _ _ _ _ _ _ d SA hv R _ t s hts hdim I y0
  exact ⟨fun u1 u0 c1 c0 v hrel =>
      baseCornerRel_pointCross SA hv R t s hts I y0 u1 u0 c1 c0 v hrel,
    fun α1 α0 α0' h1 h2 =>
      prodCornerRel_unique SA hv R t s hts hdim I y0 α1 α0 α0' h1 h2⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerExcise

end
