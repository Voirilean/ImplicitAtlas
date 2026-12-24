import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.FiniteFiber

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages

theorem verify_cech_finite_fiber :
  ∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y],
  ∀ (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : OpenModule R X), FiniteFiberStatement (f := f) (hf := hf) (F := F) :=
  @cech_finite_fiber

end ImplicitAtlas.Full.XP.SheafImages
