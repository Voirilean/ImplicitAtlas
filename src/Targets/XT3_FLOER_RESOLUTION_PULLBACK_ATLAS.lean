import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Main

open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_RESOLUTION_PULLBACK_ATLAS :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (E : EquivariantFlowCategoryDiagram Z P H) (A : EquivariantCornerAtlas E),
      (∀ {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z),
        (∀ t : FlowTriple (Generators.pullback f P),
          (ResolutionPullback.atlas A f).index t = A.index (t.along f)) ∧
        ∀ κ : (∀ t : FlowTriple (Generators.pullback f P),
            (ResolutionPullback.diagram E f).X.Strata t ≃o E.X.Strata (t.along f)),
          (∀ t (s : (ResolutionPullback.diagram E f).X.Strata t),
            IsPullbackStratum f s.1 (κ t s).1) →
          (∀ t (x : (ResolutionPullback.diagram E f).X.obj t) (x' : E.X.obj (t.along f)),
            HEq x x' → (E.stratification (t.along f)).level x' =
              κ t (((ResolutionPullback.diagram E f).stratification t).level x)) →
          ∃ e : (∀ (t : FlowTriple (Generators.pullback f P))
              (s : (ResolutionPullback.diagram E f).X.Strata t),
              CornerSpace (ResolutionPullback.diagram E f).toFlowCategoryDiagram t s ≃ₜ
                CornerSpace E.toFlowCategoryDiagram (t.along f) (κ t s)),
            (∀ t s x, HEq x.val (e t s x).val) ∧
          ∃ r : (∀ (t : FlowTriple (Generators.pullback f P))
              (s : (ResolutionPullback.diagram E f).X.Strata t),
              cornerIndex (ResolutionPullback.diagram E f).toFlowCategoryDiagram
                  (ResolutionPullback.atlas A f).index t s →
                cornerIndex E.toFlowCategoryDiagram A.index (t.along f) (κ t s)),
            (∀ t s, Function.Bijective (r t s)) ∧
            (∀ t s a, IsPullbackSlot f a.1.1 (r t s a).1.1 ∧ HEq (r t s a).2 a.2) ∧
          ∃ h : (∀ (t : FlowTriple (Generators.pullback f P))
              (s : (ResolutionPullback.diagram E f).X.Strata t)
              (I : Finset (cornerIndex (ResolutionPullback.diagram E f).toFlowCategoryDiagram
                (ResolutionPullback.atlas A f).index t s)),
              ((ResolutionPullback.atlas A f).atlas t s).atlas.charts.space I ≃ₜ
                (A.atlas (t.along f) (κ t s)).atlas.charts.space (I.image (r t s))),
            (∀ t s, IsRestriction ((ResolutionPullback.atlas A f).atlas t s).atlas.toPre
              (A.atlas (t.along f) (κ t s)).atlas.toPre (r t s) (fun x y => HEq x.1 y.1) (h t s)) ∧
            (∀ t s I y, ((A.atlas (t.along f) (κ t s)).chartLevel _ (h t s I y)).1 =
              κ t (((ResolutionPullback.atlas A f).atlas t s).chartLevel I y).1) ∧
            (∀ (g : H) t (a : (ResolutionPullback.atlas A f).index t) (a' : A.index (t.along f)),
              HEq a a' → HEq ((ResolutionPullback.atlas A f).barAct g t a)
                (A.barAct g (t.along f) a')) ∧
            (∀ (g : H) t s I y,
              HEq (h _ ((ResolutionPullback.diagram E f).strataAct g s) _
                  ((ResolutionPullback.atlas A f).chartAct g t s I y))
                (A.chartAct g (t.along f) (κ t s) (I.image (r t s)) (h t s I y)))) ∧
      (∀ {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z) (g : Fin (k + 1) → Fin (m + 1))
          (hg : StrictMono g),
        let δ : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) :=
          ⟨fun τ => ⟨g ∘ τ.1, hg.comp τ.2⟩, fun _ _ _ => rfl⟩
        HEq (ResolutionPullback.atlas (ResolutionPullback.atlas A f) δ)
          (ResolutionPullback.atlas A (SemiBase.Hom.comp f δ))) :=
  @ResolutionPullback.atlas_proved
