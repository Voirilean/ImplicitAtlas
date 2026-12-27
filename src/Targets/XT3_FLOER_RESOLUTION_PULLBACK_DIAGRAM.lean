import Mathlib
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Diagram.Main

open ImplicitAtlas.Full.FA

theorem verify_XT3_FLOER_RESOLUTION_PULLBACK_DIAGRAM :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (E : EquivariantFlowCategoryDiagram Z P H),
      (∀ {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z),
        (ResolutionPullback.diagram E f).toFlowCategoryDiagram.X =
          E.toFlowCategoryDiagram.X.pullback f ∧
        (∀ (z : Y.cell 0) (g : H) (p : (Generators.pullback f P).gen z),
          (ResolutionPullback.diagram E f).gen.act z g p = E.gen.act (f.app z) g p) ∧
        (ResolutionPullback.diagram E f).gen.gr = E.gen.gr ∧
        (ResolutionPullback.diagram E f).gen.a = E.gen.a ∧
        ∃ κ : ∀ t : FlowTriple (Generators.pullback f P),
            (ResolutionPullback.diagram E f).X.Strata t ≃o E.X.Strata (t.along f),
          (∀ t (s : (ResolutionPullback.diagram E f).X.Strata t),
            IsPullbackStratum f s.1 (κ t s).1) ∧
          (∀ t (x : (ResolutionPullback.diagram E f).X.obj t) (x' : E.X.obj (t.along f)),
            HEq x x' → (E.stratification (t.along f)).level x' =
              κ t (((ResolutionPullback.diagram E f).stratification t).level x)) ∧
          (∀ (g : H) t (x : (ResolutionPullback.diagram E f).X.obj t) (x' : E.X.obj (t.along f)),
            HEq x x' → HEq ((ResolutionPullback.diagram E f).act g t x) (E.act g (t.along f) x')) ∧
          (∀ (g : H) t (s : (ResolutionPullback.diagram E f).X.Strata t),
            HEq (κ _ ((ResolutionPullback.diagram E f).strataAct g s)) (E.strataAct g (κ t s)))) ∧
      (∀ {m k : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex m) Z) (g : Fin (k + 1) → Fin (m + 1))
          (hg : StrictMono g),
        let δ : SemiBase.Hom (SemiBase.stdSimplex k) (SemiBase.stdSimplex m) :=
          ⟨fun τ => ⟨g ∘ τ.1, hg.comp τ.2⟩, fun _ _ _ => rfl⟩
        ResolutionPullback.diagram (ResolutionPullback.diagram E f) δ =
          ResolutionPullback.diagram E (SemiBase.Hom.comp f δ)) :=
  @ResolutionPullback.diagram_proved
