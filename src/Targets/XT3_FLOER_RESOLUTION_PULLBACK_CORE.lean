import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.CoreData.Main

open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_RESOLUTION_PULLBACK_CORE :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E)
      (c : CornerAtlas.CoherentOrientationCore A.toCornerAtlas),
      (∀ {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z) (t : FlowTriple (Generators.pullback f P))
          (h : (ResolutionPullback.diagram E f).X.Supp t),
        ∃ (h' : E.X.Supp (t.along f))
          (e : CornerSpace (ResolutionPullback.diagram E f).toFlowCategoryDiagram t
              (FModule.Strata.top (ResolutionPullback.diagram E f).X t h) ≃ₜ
            CornerSpace E.toFlowCategoryDiagram (t.along f)
              (FModule.Strata.top E.X (t.along f) h'))
          (θ : ∀ x, ↥(((ResolutionPullback.orientationCore c f).O t
                (FModule.Strata.top (ResolutionPullback.diagram E f).X t h)).fiber x) ≃ₗ[ℤ]
              ↥((c.O (t.along f) (FModule.Strata.top E.X (t.along f) h')).fiber (e x))),
          (∀ x, HEq x.val (e x).val) ∧
          ∀ x, θ x ((ResolutionPullback.orientationCore c f).ω t h x) =
            c.ω (t.along f) h' (e x)) ∧
      (∀ {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z) (g : Fin (k + 1) → Fin (m + 1))
          (hg : StrictMono g),
        let δ : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) :=
          ⟨fun τ => ⟨g ∘ τ.1, hg.comp τ.2⟩, fun _ _ _ => rfl⟩
        HEq (ResolutionPullback.orientationCore (ResolutionPullback.orientationCore c f) δ)
          (ResolutionPullback.orientationCore c (SemiBase.Hom.comp f δ))) :=
  @ResolutionPullback.core_proved
