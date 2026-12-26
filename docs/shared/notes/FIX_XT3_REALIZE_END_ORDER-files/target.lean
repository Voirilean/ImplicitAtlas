import ImplicitAtlas.Specs.Full.EL.CylindricalRealization
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.End.Basic
noncomputable section
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
theorem verify_XT3_FA_ELL_CYL_REALIZE_END :
    ∀ (ι : Type) [Fintype ι] (r : CylinderRegion) (k : ℕ) (hk : 1 ≤ k),
      ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
        (rel : X → (PlaneCoord → ι → ℝ) → Prop),
        IsClassRealization X rel {f | IsEndSobolevVec r k f} (endSobolevNormVec r k) :=
  endRealization
end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
