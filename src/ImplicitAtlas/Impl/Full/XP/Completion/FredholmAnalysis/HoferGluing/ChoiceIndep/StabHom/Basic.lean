import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Assemble
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContractMain

/-!
# Orientation Independence under Affine Stabilization Homotopy (`StabHom.Basic`)

Establishes `FloerGluingStabHomIndep` (Hofer gluing orientation independence along the
affine stabilization homotopy `(C₁ ⊕ τ C₁', C₂ ⊕ τ C₂')`) by combining
`Assemble.proved_of_scaledRightInv` with the uniform scaled right inverse
`RightInvContract.scaledRightInv`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom

open ImplicitAtlas.Full.EL

/-- Main deliverable for `XT3_FA2_HOFER_GLUE_INDEP_STAB_HOM`. -/
def proved : FloerGluingStabHomIndep :=
  Assemble.proved_of_scaledRightInv RightInvContract.scaledRightInv

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom

end
