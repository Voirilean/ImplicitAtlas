import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Basic

noncomputable section
open ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

theorem verify_XT3_FA2_FLOER_DERIV_FRED_PRES :
    ∀ (x : FloerOperatorDatum), Nontrivial x.raw.target.E →
      ContMDiff 𝓘(ℝ, PlaneCoord) x.raw.target.I ∞ x.raw.liftMap →
      (∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| →
        x.raw.liftMap y = if 0 ≤ y 1 then x.raw.p.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)
          else x.raw.q.loop (y 0 : ImplicitAtlas.Full.AN.FloerTime)) →
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (D : CylindricalEllipticData ι)
        (d : FloerEL04Dictionary x.raw D) (δb : ℝ),
        D.Admissible x.raw.k δb x.raw.δ ∧
          ∃ C : FloerConnectionData x.raw, d.MatchesDerivative C :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.proved
