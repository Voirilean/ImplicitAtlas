import ImplicitAtlas.Specs.Full.EQ.FlowLocalization
import ImplicitAtlas.Impl.Full.EQ.CircleClosedInclusion.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

theorem verify_EQ_CIRCLE_CLOSED_INCLUSION :
  ∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0, 0} Z.toSemiBase) (H : Type) [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) (A : FA.EquivariantCornerAtlas E)
    (C : CircleFlowStructure E A) (B : ClosedFlowPartition C),
    ∃ E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H,
      Nonempty (ClosedFlowInclusion B E0) :=
  @ImplicitAtlas.Full.EQ.CircleClosedInclusion.proved
