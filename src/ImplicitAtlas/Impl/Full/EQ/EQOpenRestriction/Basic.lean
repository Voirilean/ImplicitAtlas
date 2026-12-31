import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Basic

/-! Pardon, arXiv:1309.2370v6, Definition 7.2.4 (equivariant case),
Theorem 8.7.13, Part I. Lift the H-action to a given open restriction. -/

noncomputable section
namespace ImplicitAtlas.Full.EQ

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}

/-- V9. Translation identifies the given open domains in both directions. -/
def ChartActInvariant (V : CornerDomains A) : Prop :=
  ∀ (g : H) t s I y, A.chartAct g t s I y ∈
    V (E.gen.triple g t) (E.strataAct g s) (I.image (A.lift g t s)) ↔ y ∈ V t s I

/-- Output data for the lift. The underlying diagram, inclusion, atlas,
identifications and comparison maps are pinned in the statement below. -/
structure EquivariantCornerRestriction (B : ClosedFlowPartition C) (V : CornerDomains A) where
  diagram : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H
  inclusion : ClosedFlowInclusion B diagram
  atlas : FA.EquivariantCornerAtlas diagram
  cmp : ClosedCornerRestriction inclusion V atlas.toCornerAtlas atlas.identification

/-- Lift the action on the very charts and identifications supplied by the
ordinary restriction. The action on strata may have to be replaced. -/
def EquivariantCornerAtlasOpenRestrictStatement : Prop :=
  ∀ {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    (i : ClosedFlowInclusion B E0) (V : CornerDomains A)
    (A0 : FA.CornerAtlas E0.toFlowCategoryDiagram) (idn0 : FA.CornerIdentification A0)
    (R : ClosedCornerRestriction i V A0 idn0), ChartActInvariant V →
    ∃ L : EquivariantCornerRestriction B V,
      L.diagram.toFlowCategoryDiagram = E0.toFlowCategoryDiagram ∧
      L.diagram.gen = E0.gen ∧ HEq L.diagram.act E0.act ∧
      HEq L.inclusion.incl i.incl ∧ HEq L.inclusion.stratum i.stratum ∧
      HEq L.atlas.toCornerAtlas A0 ∧ HEq L.atlas.identification idn0 ∧
      HEq L.cmp.r R.r ∧ HEq L.cmp.geo R.geo ∧
      HEq L.atlas.barAct A.barAct ∧
      (∀ (g : H) t s,
        HEq (L.inclusion.stratum (L.diagram.gen.triple g t) (L.diagram.strataAct g s))
          (E.strataAct g (L.inclusion.stratum t s))) ∧
      (∀ (g : H) t s a,
        HEq (L.cmp.r (L.diagram.gen.triple g t) (L.diagram.strataAct g s)
          (L.atlas.lift g t s a))
          (A.lift g t (L.inclusion.stratum t s) (L.cmp.r t s a))) ∧
      (∀ (g : H) t s I y,
        HEq ((L.cmp.geo (L.diagram.gen.triple g t) (L.diagram.strataAct g s)).e _
          (L.atlas.chartAct g t s I y))
          (A.chartAct g t (L.inclusion.stratum t s) _ ((L.cmp.geo t s).e I y)))

end ImplicitAtlas.Full.EQ
end
