import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.Main
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_LIN_CONT_NORMS_SRC (hl : FloerLocalMultiplierContinuity) (ht : FloerTailMultiplierContinuity) :
    FloerGeometricSrcNormsContinuous :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Src.proved hl ht
