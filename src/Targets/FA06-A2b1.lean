import ImplicitAtlas.Specs.Full.FA.ResolutionChainData

open ImplicitAtlas.Full.FA

example {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (n : ℕ) (ρ : ResolutionChainData E A ω n) :
    ρ.toSemiMap = ρ.toResolutionAtlasData.toSemiMap := rfl
