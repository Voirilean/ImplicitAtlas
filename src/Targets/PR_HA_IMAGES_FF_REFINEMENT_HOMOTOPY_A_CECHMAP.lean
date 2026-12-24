import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiberRefinement.CechMapNaturality

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology DirectSum
open Classical
noncomputable section
namespace ImplicitAtlas.Full.HA.FiniteFiberRefinement
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

theorem verify_pr_ffrh_A_cechMap_naturality : ∀ {F G : OpenModule R X} (u : F.Hom G) {V W : OpenCechCover X}
    (r : CoverRefinement V W) (p : ℕ), CechMapStatement u r p :=
  ImplicitAtlas.Full.HA.FiniteFiberRefinement.CechMapNaturality.cechMap_naturality
