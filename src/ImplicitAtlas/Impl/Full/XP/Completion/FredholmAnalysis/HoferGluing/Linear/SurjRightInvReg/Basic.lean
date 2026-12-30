import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.MixedFredholm
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.NeckCut
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.GluingApprox

/-!
# Surjectivity and uniform neck `W^{k,2}` right-inverse estimate for glued stabilized Floer operators
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open ImplicitAtlas.Full.EL

/-- Main theorem for `XT3_FA2_HOFER_GLUE_LINEAR_SURJ_RINV_REG`: surjectivity and `L`-uniform
neck `W^{k,2}` right-inverse `L²` estimate for glued stabilized Floer operators. -/
theorem proved : FloerGluingRightInvReg :=
  floerGluingRightInvReg_of_pieces exists_mixedWeightPiece neck_cut_bound exists_gluingApproxRightInv

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
