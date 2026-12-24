import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.Neighborhoods
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberCover

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

theorem verify_finiteFiber_partition_refinement : ∀ [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1))
    (hfin : ∀ y : Y, (f ⁻¹' {y}).Finite) (V₀ : OpenCechCover Y) (U : OpenCechCover X),
    ∃ (V : OpenCechCover Y) (_ : CoverRefinement V₀ V) (W : OpenCechCover X)
      (r : CoverRefinement (V.comap f) W), IsFiniteCechPartition r ∧ Nonempty (CoverRefinement U W) := by
  exact finiteFiber_partition_refinement
end ImplicitAtlas.Full.XP.SheafImages
