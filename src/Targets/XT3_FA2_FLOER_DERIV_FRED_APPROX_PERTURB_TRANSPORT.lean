import ImplicitAtlas.Specs.Full.XP.ProjectStatementConvention
import ImplicitAtlas.Specs.Full.EL.FloerDerivativeTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Transport.Basic

noncomputable section
open ImplicitAtlas.Full.EL
open scoped Manifold ContDiff

theorem verify_XT3_FA2_FLOER_DERIV_FRED_APPROX_PERTURB_TRANSPORT :
    ∀ (F : FloerCylinderInput), Nonempty (FloerPullbackTransport F) :=
  @ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Transport.proved
