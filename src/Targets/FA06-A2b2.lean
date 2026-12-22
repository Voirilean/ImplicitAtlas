import ImplicitAtlas.Specs.Full.FA.ResolutionFundamentalData

open ImplicitAtlas.Full.FA

example {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]
    (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (n : ℕ) (ρ : ResolutionFundamentalData E A ω n) :
    resolutionBoundaryLifting ρ ↔ boundaryLifting ρ.toResolutionChainData.toResolutionAtlasData.toSemiMap := Iff.rfl
