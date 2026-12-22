import Mathlib
import ImplicitAtlas.Specs.Full.HA.OpenExtensionByZero
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations
import ImplicitAtlas.Specs.Full.HA.SheafInverseImage
import ImplicitAtlas.Impl.Full.HA.ExtensionCounit.Main

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

example {j : C(Y, X)} (hj : Topology.IsOpenEmbedding j) {F : OpenModule R X}
    (hF : OpenSheafCondition F) :
    ∃ φ : (extensionByZero j hj (inverseOpen j F)).Hom F,
      ∀ (U : Opens X) (a : (extensionByZero j hj (inverseOpen j F)).obj U) (t : F.obj U),
        φ.app (op U) a = t ↔
          (inverseOpenSection j F (Opens.comap j U) U (Set.image_preimage_subset j U.1) t = a.val ∧
            ∀ y ∈ U, y ∉ Set.range j →
              ∃ (V : Opens X) (_ : y ∈ V) (h : V ≤ U), F.res U V h t = 0) :=
  ImplicitAtlas.Full.HA.Impl.ExtensionCounit.exists_counit hj hF

end
