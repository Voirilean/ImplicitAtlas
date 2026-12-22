import Mathlib
import ImplicitAtlas.Specs.Full.HA.ModulePresheaves
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

example (F : OpenModule R X) (S : Set X) (a : aroundSections F S) :
    ∃ (V : Opens X) (h : S ⊆ V.1) (b : F.obj V),
      colimit.ι (openAroundDiagram F S) (op ⟨V, h⟩) b = a :=
  ImplicitAtlas.Full.HA.Impl.AroundKernel.exists_rep F S a

example (F : OpenModule R X) (S : Set X) (V : Opens X) (h : S ⊆ V.1)
    (b : F.obj V) :
    colimit.ι (openAroundDiagram F S) (op ⟨V, h⟩) b = 0 ↔
      ∃ (W : Opens X) (_ : S ⊆ W.1) (hW : W ≤ V), F.res V W hW b = 0 :=
  ImplicitAtlas.Full.HA.Impl.AroundKernel.around_eq_zero_iff F S V h b

end
