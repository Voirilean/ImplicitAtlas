import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section

namespace ImplicitAtlas.Full.XP.SheafImages
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

theorem verify_finiteFiber_cechMap : ∀ {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X}
    (r : CoverRefinement V W) (p : ℕ), CechMapStatement u r p := by
  exact finiteFiber_cechMap

theorem verify_finiteFiber_refinement_independence : ∀ (F : OpenModule R X), RefinementIndependenceStatement F := by
  exact finiteFiber_refinement_independence
end ImplicitAtlas.Full.XP.SheafImages
