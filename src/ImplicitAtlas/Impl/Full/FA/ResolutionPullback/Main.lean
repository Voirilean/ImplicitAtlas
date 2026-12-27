import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Main
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Main
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Main

/-!
The canonical pullback of flow category diagrams, corner atlases and coherent orientations
(Pardon, arXiv:1309.2370v6, Remark 7.5.4), with the face composition laws.  Assembly of the
diagram, atlas and orientation parts.
-/

open ImplicitAtlas.Full.FA

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback

theorem main :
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
            (ResolutionPullback.orientation ω (SemiBase.Hom.comp f δ))) := by
  intro Z P H _ E A ω
  refine ⟨fun {Y} f => ⟨((diagram_proved E).1 f).1, ((orientation_proved E A ω).1 f).2⟩,
    fun {m k} f g hg => ⟨(diagram_proved E).2 f g hg, (atlas_proved E A).2 f g hg,
      (orientation_proved E A ω).2 f g hg⟩⟩

end ImplicitAtlas.Full.FA.ResolutionPullback

end
