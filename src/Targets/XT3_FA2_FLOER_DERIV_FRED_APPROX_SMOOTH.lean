import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.SmoothMap.Basic

noncomputable section
open ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

theorem verify_XT3_FA2_FLOER_DERIV_FRED_APPROX_SMOOTH :
    ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
      ∀ (O : Set (x.raw.target.M × x.raw.target.M)),
        IsOpen O → (∀ m : x.raw.target.M, (m, m) ∈ O) →
        ∃ (U : FloerCylinderMap x.raw.target x.raw.p x.raw.q),
          U.weighted x.raw.k x.raw.δ ∧
          ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ (U.outward true) ∧
          (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
            U.outward true y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
              else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) ∧
          (∀ y : PlaneCoord, (x.raw.liftMap y, U.outward true y) ∈ O) :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.SmoothMap.proved
