import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.DirectOpen

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages

theorem verify_direct_open_sections :
  ∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y],
  ∀ (f : C(X, Y)) (F : OpenModule R X), DirectOpenStatement (f := f) (F := F) :=
  @direct_open_sections

theorem verify_direct_hom_open :
  ∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y],
  ∀ (f : C(X, Y)) (F : OpenComplex R X), DirectHomOpenStatement f F :=
  @direct_hom_open

end ImplicitAtlas.Full.XP.SheafImages
