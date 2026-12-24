import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FilteredIntersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages

theorem verify_filtered_sections :
  ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
  FilteredIntersectionStatement R X :=
  @filtered_sections

end ImplicitAtlas.Full.XP.SheafImages
