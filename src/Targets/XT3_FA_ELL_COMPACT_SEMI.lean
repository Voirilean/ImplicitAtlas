import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA_ELL_COMPACT_SEMI :
    ∀ (Surf A ι : Type) [Fintype A] [Fintype ι] [DecidableEq ι]
      (B : CompactNormalizedBundle Surf A ι) (k : ℕ), IsStandingOrder k →
      ∀ (W Y : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (RW : SobolevRealization B.S B.T k 2 W) (RY : SobolevRealization B.S B.F (k - 1) 2 Y)
      (D : W →L[ℝ] Y), ActsAsOperator B k RW RY D →
      IsClosed (Set.range D) ∧ FiniteDimensional ℝ ↥(LinearMap.ker D.toLinearMap) :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.proved
