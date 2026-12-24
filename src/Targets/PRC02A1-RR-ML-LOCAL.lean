import ImplicitAtlas.Specs.Full.DM.MittagLefflerData
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Local

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
theorem verify_PRC02A1_RR_ML_LOCAL (M : Type) [TopologicalSpace M] [T1Space M] [ChartedSpace ℂ M]
    (D E : M → ℤ) (p : M) (hp : E p = D p + 1)
    (hne : ∀ x, x ≠ p → E x = D x)
    (A : PoleChart D p) (u : M → ℂ) (hu : Correction D E p A u) :
    FirstJump D E p :=
  correction_gives_jump D E p hp hne A u hu
