import Mathlib
import ImplicitAtlas.Specs.Full.HA.Sheafification
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves
import ImplicitAtlas.Impl.Full.HA.GermFamily.Main

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

example {F : OpenModule R X} (hF : OpenSheafCondition F)
    (U : Opens X) : Function.Bijective (germFamilyMap F U) :=
  ImplicitAtlas.Full.HA.Impl.GermFamily.germFamilyMap_bijective hF U

end
