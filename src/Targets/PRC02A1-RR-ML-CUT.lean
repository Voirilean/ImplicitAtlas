import ImplicitAtlas.Specs.Full.DM.MittagLefflerData
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Cutoff

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
theorem verify_PRC02A1_RR_ML_CUT (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M]
    (D E : M → ℤ) (p : M) (hD : (Function.support D).Finite)
    (hne : ∀ x, x ≠ p → E x = D x) :
    Nonempty (PoleChart D p) ∧
      (∀ A : PoleChart D p, ∀ x, ∃ H, SmoothCoeff E (A.raw D E p) x H) ∧
      (∀ A : PoleChart D p, SmoothCoeff E (A.raw D E p) p (A.radial D p) ∧
         A.radial D p (chartAt ℂ p p) = 1) :=
  ⟨exists_poleChart D hD p, fun A x => raw_smooth D E p hne A x,
    fun A => raw_center D E p A⟩
