import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Basic
import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Basic
import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Proof

noncomputable section
namespace ImplicitAtlas.Full.EQ

theorem verify_FA_ATLAS_OPEN_RESTRICT
    {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    (i : ClosedFlowInclusion B E0) (V : CornerDomains A)
    (ho : ∀ t s I, IsOpen (V t s I))
    (ha : ∀ t s I (g : GA.Gamma (A.atlas t s).atlas.lab I) y,
      y ∈ V t s I → (A.atlas t s).atlas.charts.act I g y ∈ V t s I)
    (hs : ∀ t s I J y x, GA.Foot (A.atlas t s).atlas.transitions I J y x →
      (y ∈ V t s J ↔ x ∈ V t s I))
    (hb : ∀ t s, V t s ∅ = (A.atlas t s).atlas.base ''
      {x : FA.CornerSpace E.toFlowCategoryDiagram t s | (B.pieces t).side x.1 = false})
    (hl : ∀ t s I y, y ∈ V t s I → ((A.atlas t s).chartLevel I y).1 ∈ Set.range (i.stratum t))
    (hr : ∀ t (s u : E.X.Strata t) (h : s ≤ u) I y,
      A.identification.restr t s u h I y ∈ V t s (I.image (FA.restrIdx A.index h)) ↔
        y.1 ∈ V t u I)
    (hf : ∀ {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) s I y,
      A.identification.face d s I y ∈
        V T (FA.faceStratum E.X d s) (I.image (FA.faceIdx A.index d s)) ↔ y ∈ V X s I)
    (hp : ∀ {T X Y : FA.FlowTriple P} (d : FA.ProdDatum T X Y) s u I J x y,
      A.identification.prod d s u I J (x,y) ∈
        V T (FA.prodStratum E.X d s u) ((I.disjSum J).image (FA.prodIdx A.index d s u)) ↔
          x ∈ V X s I ∧ y ∈ V Y u J) :
    ∃ (A0 : FA.CornerAtlas E0.toFlowCategoryDiagram) (idn0 : FA.CornerIdentification A0)
      (R : ClosedCornerRestriction i V A0 idn0),
      (A0.index = A.index) ∧
      (∀ t s a, (R.r t s a).1.1 = a.1.1 ∧ HEq (R.r t s a).2 a.2) ∧
      (∀ t s,
          ∃ hd : FA.cornerDim E0.toFlowCategoryDiagram t s =
              FA.cornerDim E.toFlowCategoryDiagram t (i.stratum t s),
          ∃ hp : (A0.atlas t s).atlas.toPre.Valid (FA.cornerDim E.toFlowCategoryDiagram t (i.stratum t s)),
            VA.StratifiedRestriction (A.atlas t (i.stratum t s)) (R.r t s)
              (A0.atlas t s).atlas.toPre hp (i.cornerJ t s) (V t (i.stratum t s))
              (R.geo t s) (i.cornerPhi t s)
              (cast (congrArg (fun n : ℤ => VA.StratifiedAtlas
                (FA.CornerSpace E0.toFlowCategoryDiagram t s) (FA.CornerStrata E0.toFlowCategoryDiagram t s)
                (FA.cornerIndex E0.toFlowCategoryDiagram A0.index t s) n) hd) (A0.atlas t s))) ∧
      (∀ t (s u : E0.X.Strata t) (h : s ≤ u) I y
            (hy : (A0.atlas t u).chartLevel I y ≤ ⟨s,h⟩),
          ∃ hz : (A.atlas t (i.stratum t u)).chartLevel _ ((R.geo t u).e I y) ≤
              ⟨i.stratum t s, (i.stratum t).monotone h⟩,
            HEq ((R.geo t s).e _ (idn0.restr t s u h I ⟨y,hy⟩))
              (A.identification.restr t _ _ ((i.stratum t).monotone h) _ ⟨(R.geo t u).e I y,hz⟩)) ∧
      (∀ {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) s I y,
          HEq ((R.geo T _).e _ (idn0.face d s I y))
            (A.identification.face d (i.stratum X s) _ ((R.geo X s).e I y))) ∧
      (∀ {T X Y : FA.FlowTriple P} (d : FA.ProdDatum T X Y) s u I J x y,
          HEq ((R.geo T _).e _ (idn0.prod d s u I J (x,y)))
            (A.identification.prod d (i.stratum X s) (i.stratum Y u) _ _
              ((R.geo X s).e I x, (R.geo Y u).e J y))) := by
  obtain ⟨A0, idn0, ⟨R⟩⟩ := corner_atlas_open_restrict i V ⟨ho, ha, hs, hb, hl, hr, hf, hp⟩
  exact ⟨A0, idn0, R, R.index_eq, R.slot, R.strat, R.restr, R.face, R.prod⟩

end ImplicitAtlas.Full.EQ
end
