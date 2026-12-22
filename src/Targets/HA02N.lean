import ImplicitAtlas.Specs.Full.HA.NeighborhoodRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
example (F : OpenModule R X) (K : KSet X) :
    (alphaToCompact F).obj K = aroundSections F K.1 := rfl
example (F : OpenModule R X) (K L : KSet X) (h : L ≤ K) :
    (alphaToCompact F).res K L h = aroundRes F (show L.1 ⊆ K.1 from h) := rfl
example {F G : OpenModule R X} (u : F.Hom G) :
    (alphaToCompact F).Hom (alphaToCompact G) := alphaToCompactMap u

end ImplicitAtlas.Full.HA
end
