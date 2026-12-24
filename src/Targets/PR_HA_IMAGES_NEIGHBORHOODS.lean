import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.Neighborhoods

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages

theorem verify_intersection_neighborhoods :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X], IntersectionNeighborhoodStatement X :=
  @intersection_neighborhoods

theorem verify_proper_neighborhoods :
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y],
  ∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)), ProperNeighborhoodStatement (f := f) (hf := hf) :=
  @proper_neighborhoods

end ImplicitAtlas.Full.XP.SheafImages
