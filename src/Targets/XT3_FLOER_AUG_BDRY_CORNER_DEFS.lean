import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Witness.Basic

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue

theorem verify_XT3_FLOER_AUG_BDRY_CORNER_DEFS :
  ∀ (c : GeomContext) (t : FlowTriple c.P),
    cornerSign c t 1 = -((t.vdim.negOnePow : ℤˣ) : ℤ) ∧
      cornerSign c t 2 = ((t.vdim.negOnePow : ℤˣ) : ℤ) :=
  ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Witness.proved
