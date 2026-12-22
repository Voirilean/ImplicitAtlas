import Mathlib
import ImplicitAtlas.Specs.Full.HA.SheafInverseImage
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves
import ImplicitAtlas.Impl.Full.HA.OpenEmbeddingSections.Main

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

example {j : C(Y, X)} (hj : Topology.IsOpenEmbedding j)
    {F : OpenModule R X} (hF : OpenSheafCondition F) (W : Opens Y) :
    Function.Bijective
      ⇑(inverseOpenSection j F W ⟨j '' W.1, hj.isOpenMap W.1 W.2⟩ subset_rfl) :=
  ImplicitAtlas.Full.HA.Impl.OpenEmbeddingSections.inverseOpenSection_bijective hj hF W

end
