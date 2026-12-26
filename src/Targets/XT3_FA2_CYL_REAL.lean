import ImplicitAtlas.Specs.Full.EL.CylindricalRealization
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_CYL_REAL :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm →
        Nonempty (CylindricalBoundedRealization D k δb δm) :=
  ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.boundedRealization
