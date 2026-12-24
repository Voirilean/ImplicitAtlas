import ImplicitAtlas.Specs.Full.DM.MittagLefflerData
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Solve

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
theorem verify_PRC02A1_RR_ML_SOLVE (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (D E : M → ℤ) (p : M) (hD : (Function.support D).Finite)
    (hp : E p = D p + 1) (hne : ∀ x, x ≠ p → E x = D x) (A : PoleChart D p)
    (horth : ∀ g ∈ diffSpace M 1 (fun x => -D x), A.pairing D E p g = 0) :
    ∃ u : M → ℂ, Correction D E p A u :=
  solve_correction M D E p hD hp hne A horth
