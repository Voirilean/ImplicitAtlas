import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Corner.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Reduction.Main

/-! Pardon (7.2.5): the face stratum residue.  The local comparison is proved in
`AugBoundaryFace.Reduction.Main` (`from_corner`); the corner value input is supplied by the
child `XT3_FLOER_AUG_BDRY_FACE_CORNER` (which depends on `XT3_FLOER_AUG_BDRY_CORNER_VALUE`). -/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryFace

open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

theorem proved : FaceResidueStatement :=
  from_corner (ImplicitAtlas.Full.FA.AugBoundaryFace.Corner.proved)

end ImplicitAtlas.Full.FA.AugBoundaryFace

end
