import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Orientation.Composition

/-!
The pullback of coherent orientations along maps of semisimplicial bases (Pardon,
arXiv:1309.2370v6, Definition 7.2.6 (pullback), Remark 7.5.4).
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas

/-- The pulled back orientations have the pulled back core, are identified with the pullback of
`(X, A, ω)`, and are compatible with composition along faces of simplices. -/
theorem orientation_proved :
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
          (ResolutionPullback.orientation ω (SemiBase.Hom.comp f δ))) := by
  intro Z P H _ E A ω
  refine ⟨fun {Y} f => ⟨rfl, ⟨pullbackIdentificationData ω f⟩⟩, fun {m k} f g hg => ?_⟩
  exact Orient.orientation_comp ω f g hg

end ImplicitAtlas.Full.FA.ResolutionPullback
end
