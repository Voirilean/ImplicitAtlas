import ImplicitAtlas.Specs.Full.EL.CylindricalRealization
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_CYL_COKER :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm →
        ∀ X : CylindricalBoundedRealization D k δb δm,
          FiniteDimensional ℝ (X.Xt ⧸ LinearMap.range X.op.toLinearMap) :=
  ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.finiteDimensional_coker
