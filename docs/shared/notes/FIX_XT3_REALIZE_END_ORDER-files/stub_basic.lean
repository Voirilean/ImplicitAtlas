import ImplicitAtlas.Specs.Full.EL.CylindricalRealization
noncomputable section
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
theorem endRealization (ι : Type) [Fintype ι] (r : CylinderRegion) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (rel : X → (PlaneCoord → ι → ℝ) → Prop),
      IsClassRealization X rel {f | IsEndSobolevVec r k f} (endSobolevNormVec r k) := by
  sorry
end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
