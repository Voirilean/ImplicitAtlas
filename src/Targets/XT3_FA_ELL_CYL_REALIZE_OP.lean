import ImplicitAtlas.Specs.Full.EL.CylindricalRealization
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Basic
noncomputable section
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
theorem verify_XT3_FA_ELL_CYL_REALIZE_OP :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ),
      D.Admissible k δb δm →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ srcSections D k δb δm, ∃ η ∈ tgtSections D k δb δm,
          IsWeakImage D δb δm s η ∧ tgtNorm D k δb δm η ≤ C * srcNorm D k s :=
  weakImageBound
end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
