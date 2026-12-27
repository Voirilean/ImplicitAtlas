import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Main

open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_RESOLUTION_PULLBACK_ORIENT :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
      (ω : CornerAtlas.EquivariantCoherentOrientation E A),
      (∀ {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z),
        (ResolutionPullback.orientation ω f).toCoherentOrientationCore =
          ResolutionPullback.orientationCore ω.toCoherentOrientationCore f ∧
        Nonempty (PullbackIdentification A ω f (ResolutionPullback.atlas A f)
          (ResolutionPullback.orientation ω f))) ∧
      (∀ {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z) (g : Fin (k + 1) → Fin (m + 1))
          (hg : StrictMono g),
        let δ : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) :=
          ⟨fun τ => ⟨g ∘ τ.1, hg.comp τ.2⟩, fun _ _ _ => rfl⟩
        HEq (ResolutionPullback.orientation (ResolutionPullback.orientation ω f) δ)
          (ResolutionPullback.orientation ω (SemiBase.Hom.comp f δ))) :=
  @ResolutionPullback.orientation_proved
