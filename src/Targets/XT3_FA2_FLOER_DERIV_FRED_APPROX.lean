import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Basic

noncomputable section
open ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

theorem verify_XT3_FA2_FLOER_DERIV_FRED_APPROX :
    ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
      (∀ (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q)
          (hU : U.weighted x.raw.k x.raw.δ),
          ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true) →
          (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
            U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
              else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) →
          ∀ (W Y : Type)
            [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
            [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
            (ms : FloerSourceModel ⟨{ x.raw with map := U }, hU⟩ W)
            (mt : FloerTargetModel ⟨{ x.raw with map := U }, hU⟩ Y) (A : W →L[ℝ] Y),
            RealizesFloerDerivativeOn ms mt A → fredholmCondition A) →
      ∀ (W Y : Type)
        [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        (ms : FloerSourceModel x W) (mt : FloerTargetModel x Y) (A : W →L[ℝ] Y),
        RealizesFloerDerivativeOn ms mt A → fredholmCondition A :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.proved
