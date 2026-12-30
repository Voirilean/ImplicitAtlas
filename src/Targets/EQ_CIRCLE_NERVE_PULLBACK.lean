import ImplicitAtlas.Specs.Full.EQ.MixedComplex
import ImplicitAtlas.Impl.Full.EQ.CircleNervePullback.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

universe uT

theorem verify_EQ_CIRCLE_NERVE_PULLBACK :
  ∀ (T : FA.SemiBase.{uT}) (U : FA.SemiBase.{0}) (S : Type) [Ring S] (G : FA.GradedRingStr S)
    (j : FA.SemiMap U T) (Ht : FA.DgNerveDiagram.{0, uT, 0} T S G),
    ∃ D : FA.DgNerveDiagram.{0, 0, 0} U S G,
      Nonempty (FA.DescentComparison j D Ht.toH0Diagram) ∧
      (∀ v : U.cell 0, D.obj v = Ht.obj (j.app 0 v)) ∧
      (∀ {n : ℕ} (σ : U.cell n) (x : (D.obj (U.vertex σ)).carrier)
          (y : (Ht.obj (T.vertex (j.app n σ))).carrier),
          HEq x y → HEq ((D.map σ).toLinearMap x) ((Ht.map (j.app n σ)).toLinearMap y)) ∧
      (∀ (Z : FA.SimpBase.{0}) (π : FA.SemiMap T Z.toSemiBase),
        (∀ (e : T.cell 1) (h : T.vertex e = T.lastVertex e),
          FA.IsDegenerate Z (π.app 1 e) →
          FA.DgModule.ChainHomotopic
            ((FA.DgModule.ChainMap.cast (congrArg Ht.vertexDg h.symm)).comp (Ht.edgeChainMap e))
            (FA.DgModule.ChainMap.id (Ht.vertexDg (T.vertex e)))) →
        DegenerateEdgeIdentity (π.comp j) D) :=
  @ImplicitAtlas.Full.EQ.CircleNervePullback.proved
