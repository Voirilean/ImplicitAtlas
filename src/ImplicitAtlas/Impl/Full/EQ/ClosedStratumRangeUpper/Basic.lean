import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

/-! Pardon, arXiv:1309.2370v6, Definitions 7.1.6–7 and Theorem 8.7.13.
The image consists of decompositions supported factorwise by the smaller diagram. -/

namespace ImplicitAtlas.Full.EQ

/-- An inclusion preserving the factor data has upper image on strata. -/
def ClosedStratumRangeUpperStatement : Prop :=
  ∀ {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    (i : ClosedFlowInclusion B E0) (t : FA.FlowTriple P),
    IsUpperSet (Set.range (i.stratum t))

end ImplicitAtlas.Full.EQ
