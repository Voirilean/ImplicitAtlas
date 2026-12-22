import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.RigidCover
import ImplicitAtlas.Specs.Full.SA.FaceCech
import ImplicitAtlas.Specs.Full.SA.SupportedSections

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]


variable [T2Space X]
example (K : KSet X) : (openCompl K : Set X) = (K.1)ᶜ := rfl
example (F : OpenPresheaf R X) : KSet X ⥤ OpenPresheaf R X := supportedSections F
example (F : OpenPresheaf R X) (K : KSet X) (U : Opens X) :
    ((supportedSections F).obj K).obj (op U) =
      kernel (F.map (homOfLE (inf_le_left : U ⊓ openCompl K ≤ U)).op) := rfl
example (F : OpenPresheaf R X) (K : KSet X) (U : Opens X) :
    (supportedInclusion F K).app (op U) =
      kernel.ι (F.map (homOfLE (inf_le_left : U ⊓ openCompl K ≤ U)).op) := rfl
example (F : OpenPresheaf R X) {K L : KSet X} (h : K ≤ L) :
    (supportedSections F).map (homOfLE h) ≫ supportedInclusion F L = supportedInclusion F K :=
  supportedInclusion_mono F h

end ImplicitAtlas.Full.SA
end
