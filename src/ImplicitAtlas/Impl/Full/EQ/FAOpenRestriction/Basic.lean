import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement
import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Basic
import ImplicitAtlas.Impl.Full.VA.OpenRestriction.Basic

/-! Pardon, arXiv:1309.2370v6, (7.2.1), Definition 7.2.4 (i)–(iii),
Theorem 8.7.13, Part I. The open domains are supplied, not constructed. -/

noncomputable section
namespace ImplicitAtlas.Full.EQ

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}

/-- The order embedding on lower intervals. -/
def ClosedFlowInclusion.cornerPhi (i : ClosedFlowInclusion B E0)
    (t : FA.FlowTriple P) (s : E0.X.Strata t) :
    FA.CornerStrata E0.toFlowCategoryDiagram t s ↪o
      FA.CornerStrata E.toFlowCategoryDiagram t (i.stratum t s) where
  toFun u := ⟨i.stratum t u.1, (i.stratum t).monotone u.2⟩
  inj' := fun _ _ h => Subtype.ext ((i.stratum t).injective (congrArg Subtype.val h))
  map_rel_iff' := (i.stratum t).le_iff_le

/-- The inclusion on closed strata over the first piece. -/
def ClosedFlowInclusion.cornerJ (i : ClosedFlowInclusion B E0)
    (t : FA.FlowTriple P) (s : E0.X.Strata t) :
    FA.CornerSpace E0.toFlowCategoryDiagram t s →
      FA.CornerSpace E.toFlowCategoryDiagram t (i.stratum t s) :=
  fun x => ⟨(i.incl t x.1).1, by
    change (E.stratification t).level (i.incl t x.1).1 ≤ i.stratum t s
    rw [← i.stratum_level]
    exact (i.stratum t).monotone x.2⟩

/-- Domains on the original charts, including the empty index. -/
abbrev CornerDomains (A : FA.EquivariantCornerAtlas E) :=
  ∀ t (s : E.X.Strata t) (I : Finset (FA.cornerIndex E.toFlowCategoryDiagram A.index t s)),
    Set ((A.atlas t s).atlas.charts.space I)

/-- The eight domain conditions, before imposing equivariance on the corners. -/
def CompatibleOpens (i : ClosedFlowInclusion B E0) (V : CornerDomains A) : Prop :=
  (∀ t s I, IsOpen (V t s I)) ∧
  (∀ t s I (g : GA.Gamma (A.atlas t s).atlas.lab I) y,
    y ∈ V t s I → (A.atlas t s).atlas.charts.act I g y ∈ V t s I) ∧
  (∀ t s I J y x, GA.Foot (A.atlas t s).atlas.transitions I J y x →
    (y ∈ V t s J ↔ x ∈ V t s I)) ∧
  (∀ t s, V t s ∅ = (A.atlas t s).atlas.base ''
    {x : FA.CornerSpace E.toFlowCategoryDiagram t s | (B.pieces t).side x.1 = false}) ∧
  (∀ t s I y, y ∈ V t s I → ((A.atlas t s).chartLevel I y).1 ∈ Set.range (i.stratum t)) ∧
  (∀ t (s u : E.X.Strata t) (h : s ≤ u) I y,
    A.identification.restr t s u h I y ∈ V t s (I.image (FA.restrIdx A.index h)) ↔
      y.1 ∈ V t u I) ∧
  (∀ {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) s I y,
    A.identification.face d s I y ∈
      V T (FA.faceStratum E.X d s) (I.image (FA.faceIdx A.index d s)) ↔ y ∈ V X s I) ∧
  (∀ {T X Y : FA.FlowTriple P} (d : FA.ProdDatum T X Y) s u I J x y,
    A.identification.prod d s u I J (x,y) ∈
      V T (FA.prodStratum E.X d s u) ((I.disjSum J).image (FA.prodIdx A.index d s u)) ↔
        x ∈ V X s I ∧ y ∈ V Y u J)

/-- Reuse the geometric and stratified comparisons on the actual new charts.
Only the virtual dimension parameter of the stratified atlas needs transport. -/
structure ClosedCornerRestriction (i : ClosedFlowInclusion B E0) (V : CornerDomains A)
    (A0 : FA.CornerAtlas E0.toFlowCategoryDiagram) (idn0 : FA.CornerIdentification A0) where
  index_eq : A0.index = A.index
  r : ∀ t (s : E0.X.Strata t), FA.cornerIndex E0.toFlowCategoryDiagram A0.index t s ≃
    FA.cornerIndex E.toFlowCategoryDiagram A.index t (i.stratum t s)
  slot : ∀ t s a, (r t s a).1.1 = a.1.1 ∧ HEq (r t s a).2 a.2
  geo : ∀ t s, GA.OpenRestriction (A.atlas t (i.stratum t s)).atlas (r t s)
    (A0.atlas t s).atlas.toPre (i.cornerJ t s) (V t (i.stratum t s))
  strat : ∀ t s,
    ∃ hd : FA.cornerDim E0.toFlowCategoryDiagram t s =
        FA.cornerDim E.toFlowCategoryDiagram t (i.stratum t s),
    ∃ hp : (A0.atlas t s).atlas.toPre.Valid (FA.cornerDim E.toFlowCategoryDiagram t (i.stratum t s)),
      VA.StratifiedRestriction (A.atlas t (i.stratum t s)) (r t s)
        (A0.atlas t s).atlas.toPre hp (i.cornerJ t s) (V t (i.stratum t s))
        (geo t s) (i.cornerPhi t s)
        (cast (congrArg (fun n : ℤ => VA.StratifiedAtlas
          (FA.CornerSpace E0.toFlowCategoryDiagram t s) (FA.CornerStrata E0.toFlowCategoryDiagram t s)
          (FA.cornerIndex E0.toFlowCategoryDiagram A0.index t s) n) hd) (A0.atlas t s))
  restr : ∀ t (s u : E0.X.Strata t) (h : s ≤ u) I y
      (hy : (A0.atlas t u).chartLevel I y ≤ ⟨s,h⟩),
    ∃ hz : (A.atlas t (i.stratum t u)).chartLevel _ ((geo t u).e I y) ≤
        ⟨i.stratum t s, (i.stratum t).monotone h⟩,
      HEq ((geo t s).e _ (idn0.restr t s u h I ⟨y,hy⟩))
        (A.identification.restr t _ _ ((i.stratum t).monotone h) _ ⟨(geo t u).e I y,hz⟩)
  face : ∀ {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) s I y,
    HEq ((geo T _).e _ (idn0.face d s I y))
      (A.identification.face d (i.stratum X s) _ ((geo X s).e I y))
  prod : ∀ {T X Y : FA.FlowTriple P} (d : FA.ProdDatum T X Y) s u I J x y,
    HEq ((geo T _).e _ (idn0.prod d s u I J (x,y)))
      (A.identification.prod d (i.stratum X s) (i.stratum Y u) _ _
        ((geo X s).e I x, (geo Y u).e J y))

/-- Construct all three compatible corner identifications over the supplied open domains. -/
def CornerAtlasOpenRestrictStatement : Prop :=
  ∀ {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    (i : ClosedFlowInclusion B E0) (V : CornerDomains A), CompatibleOpens i V →
    ∃ (A0 : FA.CornerAtlas E0.toFlowCategoryDiagram) (idn0 : FA.CornerIdentification A0),
      Nonempty (ClosedCornerRestriction i V A0 idn0)

end ImplicitAtlas.Full.EQ
end
