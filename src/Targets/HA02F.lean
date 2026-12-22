import ImplicitAtlas.Specs.Full.HA.FilteredCompactIntersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
example [T2Space X] (G : CompactModule R X) (A : FilteredCompacts X) :
    filteredSections G A ⟶ G.obj (meetCompact A) := filteredComparison G A

end ImplicitAtlas.Full.HA
end
