import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Main

open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_RESOLUTION_PULLBACK :
    ∀ {Z : SemiBase.{0}} {P : Generators Z} {H : Type} [Group H]
      (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
      (ω : CornerAtlas.EquivariantCoherentOrientation E A),
      (∀ {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z),
        (ResolutionPullback.diagram E f).toFlowCategoryDiagram.X =
          E.toFlowCategoryDiagram.X.pullback f ∧
        Nonempty (PullbackIdentification A ω f (ResolutionPullback.atlas A f)
          (ResolutionPullback.orientation ω f))) ∧
      (∀ {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z)
        (g : Fin (k + 1) → Fin (m + 1)) (hg : StrictMono g),
        let δ : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) :=
          ⟨fun τ => ⟨g ∘ τ.1, hg.comp τ.2⟩, fun _ _ _ => rfl⟩
        ResolutionPullback.diagram (ResolutionPullback.diagram E f) δ =
            ResolutionPullback.diagram E (SemiBase.Hom.comp f δ) ∧
          HEq (ResolutionPullback.atlas (ResolutionPullback.atlas A f) δ)
            (ResolutionPullback.atlas A (SemiBase.Hom.comp f δ)) ∧
          HEq (ResolutionPullback.orientation (ResolutionPullback.orientation ω f) δ)
            (ResolutionPullback.orientation ω (SemiBase.Hom.comp f δ))) :=
  @ResolutionPullback.main
