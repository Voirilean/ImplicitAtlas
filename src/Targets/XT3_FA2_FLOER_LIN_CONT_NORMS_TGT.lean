import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Tgt.Main
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_LIN_CONT_NORMS_TGT (hl : FloerLocalMultiplierContinuity) (ht : FloerTailMultiplierContinuity)
    (hc : FloerUniformCompositionBound) :
    FloerGeometricTgtNormsContinuous :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Tgt.proved hl ht hc
