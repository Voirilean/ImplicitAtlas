import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.ClosedStratumRangeUpper.Proof

noncomputable section
namespace ImplicitAtlas.Full.EQ

theorem verify_CLOSED_STRATUM_RANGE_UPPER
    {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    (i : ClosedFlowInclusion B E0) (t : FA.FlowTriple P) :
    IsUpperSet (Set.range (i.stratum t)) :=
  closed_stratum_range_upper i t

end ImplicitAtlas.Full.EQ
end
