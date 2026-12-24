import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.InverseK

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

namespace ImplicitAtlas.Full.XP.SheafImages

theorem verify_inverse_hom_compact :
  ∀ {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y],
  ∀ (f : C(X, Y)) (hi : Function.Injective f) (G : KComplex R Y), InverseKStatement (f := f) (hi := hi) (G := G) :=
  @inverse_hom_compact

end ImplicitAtlas.Full.XP.SheafImages
