import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_FLOER_DERIV_FRED :
    ∀ (x : FloerOperatorDatum) (W Y : Type)
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y) (A : W →L[ℝ] Y),
      RealizesFloerDerivativeOn ms mt A → fredholmCondition A :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.proved
