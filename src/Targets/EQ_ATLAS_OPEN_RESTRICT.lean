import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Basic
import ImplicitAtlas.Impl.Full.EQ.EQOpenRestriction.Proof

noncomputable section
namespace ImplicitAtlas.Full.EQ

theorem verify_EQ_ATLAS_OPEN_RESTRICT
    {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    (i : ClosedFlowInclusion B E0) (V : CornerDomains A)
    (A0 : FA.CornerAtlas E0.toFlowCategoryDiagram) (idn0 : FA.CornerIdentification A0)
    (R : ClosedCornerRestriction i V A0 idn0)
    (hV : ∀ (g : H) t s I y, A.chartAct g t s I y ∈
      V (E.gen.triple g t) (E.strataAct g s) (I.image (A.lift g t s)) ↔ y ∈ V t s I) :
    ∃ (E0' : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
      (i' : ClosedFlowInclusion B E0') (A' : FA.EquivariantCornerAtlas E0')
      (R' : ClosedCornerRestriction i' V A'.toCornerAtlas A'.identification),
      E0'.toFlowCategoryDiagram = E0.toFlowCategoryDiagram ∧
      E0'.gen = E0.gen ∧ HEq E0'.act E0.act ∧
      HEq i'.incl i.incl ∧ HEq i'.stratum i.stratum ∧
      HEq A'.toCornerAtlas A0 ∧ HEq A'.identification idn0 ∧
      HEq R'.r R.r ∧ HEq R'.geo R.geo ∧
      HEq A'.barAct A.barAct ∧
      (∀ (g : H) t s,
        HEq (i'.stratum (E0'.gen.triple g t) (E0'.strataAct g s))
          (E.strataAct g (i'.stratum t s))) ∧
      (∀ (g : H) t s a,
        HEq (R'.r (E0'.gen.triple g t) (E0'.strataAct g s)
          (A'.lift g t s a))
          (A.lift g t (i'.stratum t s) (R'.r t s a))) ∧
      (∀ (g : H) t s I y,
        HEq ((R'.geo (E0'.gen.triple g t) (E0'.strataAct g s)).e _
          (A'.chartAct g t s I y))
          (A.chartAct g t (i'.stratum t s) _ ((R'.geo t s).e I y))) := by
  obtain ⟨L, h⟩ := equivariant_corner_atlas_open_restrict i V A0 idn0 R hV
  exact ⟨L.diagram, L.inclusion, L.atlas, L.cmp, h⟩

end ImplicitAtlas.Full.EQ
end
