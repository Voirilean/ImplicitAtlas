import Mathlib
import ImplicitAtlas.Specs.Full.HA.OpenExtensionByZero
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations
import ImplicitAtlas.Specs.Full.HA.SheafInverseImage
import ImplicitAtlas.Specs.Full.HA.NeighborhoodRestriction
import ImplicitAtlas.Impl.Full.HA.ExtensionStalk.Main

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

example {j : C(Y, X)} (hj : Topology.IsOpenEmbedding j) {F : OpenModule R X}
    (hF : OpenSheafCondition F)
    (φ : (extensionByZero j hj (inverseOpen j F)).Hom F)
    (hφ : ∀ (U : Opens X) (a : (extensionByZero j hj (inverseOpen j F)).obj U) (t : F.obj U),
        φ.app (op U) a = t ↔
          (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t = a.val ∧
            ∀ y ∈ U, y ∉ Set.range j →
              ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t = 0))
    {x : X} (hx : x ∈ Set.range j) :
    Function.Bijective ⇑(aroundStalkMap φ {x}) :=
  ImplicitAtlas.Full.HA.Impl.ExtensionStalk.stalk_bijective hj hF φ hφ hx

end
