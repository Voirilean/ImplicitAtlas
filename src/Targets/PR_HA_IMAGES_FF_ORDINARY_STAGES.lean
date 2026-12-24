import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.HA.OpenCechSupports.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberOrdinaryStages

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

theorem verify_finiteFiber_open_stage_rep : ∀ (F : OpenModule R X) (p : ℕ) (a : CechAmbient F p),
    a ∈ cechZ Set.univ F p →
    ∃ (V : OpenCechCover X) (z : CechCochains F V p), z ∈ cechCocycles F V p ∧
      a - finiteFiberStageLof F p V z ∈ cechRel Set.univ F p := by
  exact finiteFiber_open_stage_rep

theorem verify_finiteFiber_open_stage_zero : ∀ (F : OpenModule R X) (p : ℕ) (V : OpenCechCover X)
    (z : CechCochains F V p), z ∈ cechCocycles F V p →
    (finiteFiberStageLof F p V z ∈ cechRel Set.univ F p ↔
      ∃ (W : OpenCechCover X) (r : CoverRefinement V W),
        cechMap (𝟙 F.diagram) r p z ∈ cechCoboundaries F W p) := by
  exact finiteFiber_open_stage_zero
end ImplicitAtlas.Full.XP.SheafImages
