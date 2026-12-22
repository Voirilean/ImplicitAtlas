import Mathlib
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves
import ImplicitAtlas.Specs.Full.HA.Sheafification
import ImplicitAtlas.Impl.Full.HA.StalkKernel

open CategoryTheory CategoryTheory.Limits TopologicalSpace

open ImplicitAtlas.Full.HA in
example {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] (F : OpenModule R X)
    (V : Opens X) (y : X) (hy : y ∈ V) (a : F.obj V) :
    openGerm F V y hy a = 0 ↔ ∃ (W : Opens X) (hyW : y ∈ W) (hW : W ≤ V), F.res V W hW a = 0 :=
  ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff F V y hy a
