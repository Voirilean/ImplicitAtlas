import ImplicitAtlas.Specs.Full.EL.CylindricalRealization
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_CYL_KERRANGE :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm →
        ∀ X : CylindricalBoundedRealization D k δb δm,
          IsClosed (Set.range X.op) ∧ FiniteDimensional ℝ ↥(LinearMap.ker X.op.toLinearMap) :=
  ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.isClosed_range_and_finiteDimensional_ker
