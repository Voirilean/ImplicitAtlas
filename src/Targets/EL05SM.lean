import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection

noncomputable section
namespace ImplicitAtlas.Full.EL
open MeasureTheory
open scoped ENNReal
example : Prop := SectionMovingAnalysis
variable {ι W : Type} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
example (h : SectionMovingAnalysis) : ∀ (l : ℕ) (u : W → PlaneCoord → ι → ℝ) (D : Set (ι → ℝ))
    (w : W) (z : PlaneCoord) (V : Set PlaneCoord),
    IsOpen V → z ∈ V → ContDiffAt ℝ (max 1 l : ℕ)
      (fun t : W × PlaneCoord => u t.1 t.2) (w, z) →
    TransverseInterior (u w) D z (max 1 l) → MovingIntersectionGerm u D w z V l :=
  sectionMovingAnalysis_spec h

end ImplicitAtlas.Full.EL
end
