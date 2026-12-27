import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Assembly.Basic

noncomputable section
open ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

theorem verify_XT3_FA2_FLOER_DERIV_FRED_ASM :
    ∀ (x : FloerOperatorDatum) (ι : Type) [Fintype ι] [DecidableEq ι]
      (D : CylindricalEllipticData ι) (d : FloerEL04Dictionary x.raw D) (δb : ℝ),
      D.Admissible x.raw.k δb x.raw.δ →
      ∀ (C : FloerConnectionData x.raw), d.MatchesDerivative C →
      ∀ (W Y : Type)
        [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y) (A : W →L[ℝ] Y),
        RealizesFloerDerivativeOn ms mt A → fredholmCondition A :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Assembly.proved
