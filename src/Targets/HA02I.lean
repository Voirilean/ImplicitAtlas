import ImplicitAtlas.Specs.Full.HA.CompactLimitRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
example (G : CompactModule R X) (U : Opens X) :
    (alphaToOpen G).obj U = insideSections G U := rfl
example (G : CompactModule R X) (U V : Opens X) (h : V ≤ U) :
    (alphaToOpen G).res U V h = insideRes G h := rfl
example {F G : CompactModule R X} (u : F.Hom G) :
    (alphaToOpen F).Hom (alphaToOpen G) := alphaToOpenMap u

end ImplicitAtlas.Full.HA
end
