import ImplicitAtlas.Impl.Full.EQ.EQOpenRestriction.Basic
import ImplicitAtlas.Impl.Full.EQ.OrientationOpenRestriction.Proof

/-! Pardon, Definitions 4.1.3, 7.2.4, 7.2.6 and Theorem 8.7.13, Part I.
The given H-equivariant open restriction is fixed throughout. -/

noncomputable section
namespace ImplicitAtlas.Full.EQ.OrientationRestrictionAudit

open scoped TensorProduct
open FA.CornerAtlas
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Match the actual local homology values, also at a boundary zero.
The maps here are outputs and are fixed by the given embeddings and labels. -/
def ChartValues {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
    {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
    {M : GA.Atlas X ι d} {N : GA.Atlas X₀ ι₀ d₀}
    {r : ι₀ ≃ ι} {j : X₀ → X} {V : ∀ I, Set (M.charts.space I)}
    (R : GA.OpenRestriction M r N.toPre j V)
    {O : GA.OrientationSystem X ℤ} {O₀ : GA.OrientationSystem X₀ ℤ}
    (a : GA.OrientationIdentification M ℤ O) (a₀ : GA.OrientationIdentification N ℤ O₀)
    (β : ∀ x : X₀, ↥(O₀.fiber x) ≃ₗ[ℤ] ↥(O.fiber (j x))) : Prop :=
  ∀ I : Finset ι₀,
    ∃ (e : C(N.Regular I, M.Regular (I.image r)))
      (b : C(GA.BoundaryRegular N I, GA.BoundaryRegular M (I.image r)))
      (φ : C(GA.E N.lab I, GA.E M.lab (I.image r)))
      (ψ : ↥(GA.ObsLine N.lab I ℤ) ≃ₗ[ℤ] ↥(GA.ObsLine M.lab (I.image r) ℤ)),
      (∀ y, (e y).val = R.e I y.val) ∧ (∀ z, (b z).val = e z.val) ∧
      Topology.IsOpenEmbedding e ∧ Topology.IsOpenEmbedding b ∧
      FA.ObsMatches N.lab M.lab r I φ ∧
      (∀ w, FA.PushesTo φ 0 0 (n := GA.dimE N.lab I)
        (m := GA.dimE M.lab (I.image r)) w (ψ w)) ∧
      ∀ (x : X₀) (y : N.Regular I) (p : GA.Foot N.transitions ∅ I y.val (N.base x)),
        ∃ q : GA.Foot M.transitions ∅ (I.image r) (e y).val (M.base (j x)),
        ∀ (v : O₀.fiber x) (w : GA.ObsLine N.lab I ℤ),
          let u := a₀ I x y p v w
          let U := a (I.image r) (j x) (e y) q (β x v) (ψ w)
          (∀ h : y.val ∉ N.charts.bd I, ∃ h' : (e y).val ∉ M.charts.bd (I.image r),
            FA.PushesTo e y (e y) (FA.intPart y h u) (FA.intPart (e y) h' U)) ∧
          (∀ h : y.val ∈ N.charts.bd I, ∃ h' : (e y).val ∈ M.charts.bd (I.image r),
            FA.PushesTo b ⟨y,h⟩ ⟨e y,h'⟩ (FA.bdPart y h u) (FA.bdPart (e y) h' U))

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
  {B : ClosedFlowPartition C} {V : CornerDomains A}
  (L : EquivariantCornerRestriction B V)

/-- Exactly the last four conjuncts of the equivariant lift in layer 2d. -/
def ActionSquares : Prop :=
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

variable (ω : EquivariantCoherentOrientation E A)
  (ω₀ : EquivariantCoherentOrientation L.diagram L.atlas)

/-- Compare stalks over the actual closed-stratum inclusions. -/
abbrev Fibres :=
  ∀ t s (x : FA.CornerSpace L.diagram.toFlowCategoryDiagram t s),
    ↥((ω₀.O t s).fiber x) ≃ₗ[ℤ]
      ↥((ω.O t (L.inclusion.stratum t s)).fiber (L.inclusion.cornerJ t s x))

variable (β : Fibres L ω ω₀)

/-- The fibre maps and their inverses preserve sections on arbitrary subsets. -/
def Sections : Prop :=
  ∀ t s (K : Set (FA.CornerSpace L.diagram.toFlowCategoryDiagram t s))
      (ν : ∀ x : ↥K, (ω₀.O t s).fiber x.val),
    GA.IsSection (ω₀.O t s) K ν ↔
      ∃ μ : ∀ z : ↥(L.inclusion.cornerJ t s '' K),
          (ω.O t (L.inclusion.stratum t s)).fiber z.val,
        GA.IsSection (ω.O t (L.inclusion.stratum t s)) (L.inclusion.cornerJ t s '' K) μ ∧
        ∀ x : ↥K, μ ⟨L.inclusion.cornerJ t s x.val, Set.mem_image_of_mem _ x.property⟩ =
          β t s x.val (ν x)

/-- Identify the global sections and their H-translates on every supported triple. -/
def TopValues : Prop :=
  ∀ t (h : L.diagram.X.Supp t), ∃ h' : E.X.Supp t,
    ∀ x : FA.CornerSpace L.diagram.toFlowCategoryDiagram t (FA.FModule.Strata.top L.diagram.X t h),
      ∃ x' : FA.CornerSpace E.toFlowCategoryDiagram t (FA.FModule.Strata.top E.X t h'),
        x'.val = (L.inclusion.incl t x.val).val ∧
        HEq (β t _ x (ω₀.ω t h x)) (ω.ω t h' x') ∧
        ∀ (g : H) (v : (ω₀.O t (FA.FModule.Strata.top L.diagram.X t h)).fiber x),
          ∃ v' : (ω.O t (FA.FModule.Strata.top E.X t h')).fiber x',
            HEq (β t _ x v) v' ∧
            HEq (β (L.diagram.gen.triple g t)
              (FA.FModule.Strata.top L.diagram.X _ (L.diagram.suppAct g t h))
              ⟨L.diagram.act g t x.val, FA.FModule.Strata.le_top L.diagram.X _ (L.diagram.suppAct g t h) _⟩
              (ω₀.θ g t h x v)) (ω.θ g t h' x' v')

/-- Only elementary incidences have a specified boundary readout. -/
def BoundaryValues : Prop :=
  ∀ t s u (h : FaceIncidence (D := L.diagram.toFlowCategoryDiagram) t u s),
    ∃ h' : FaceIncidence (D := E.toFlowCategoryDiagram) t
        (L.inclusion.stratum t u) (L.inclusion.stratum t s),
    ∀ x (hx : (L.diagram.stratification t).level x ≤ u)
      (v : (ω₀.O t s).fiber ⟨x,hx.trans h.1⟩),
      β t u ⟨x,hx⟩ (ω₀.boundaryIso t s u h x hx v) =
        ω.boundaryIso t _ _ h' (L.inclusion.incl t x).val (L.inclusion.cornerJ t u ⟨x,hx⟩).property
          (β t s ⟨x,hx.trans h.1⟩ v)

/-- The restrictions of (7.2.3) and (7.2.2), on all fibres. -/
def FaceValues : Prop :=
  ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (h : L.diagram.X.Supp (t.omit k h0 hn)),
    let X := t.omit k h0 hn
    ∃ h' : E.X.Supp X,
      ∀ (x : FA.CornerSpace L.diagram.toFlowCategoryDiagram X (FA.FModule.Strata.top L.diagram.X X h))
        (v : (ω₀.O X (FA.FModule.Strata.top L.diagram.X X h)).fiber x),
      ∃ (x' : FA.CornerSpace E.toFlowCategoryDiagram X (FA.FModule.Strata.top E.X X h'))
        (v' : (ω.O X (FA.FModule.Strata.top E.X X h')).fiber x'),
        x'.val = (L.inclusion.incl X x.val).val ∧ HEq (β X _ x v) v' ∧
        HEq (β t (omittedFace (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h)
          ⟨facePoint (D := L.diagram.toFlowCategoryDiagram) t k h0 hn x.val,
            omittedFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k h0 hn h x⟩
          (ω₀.faceIso t k h0 hn h x v)) (ω.faceIso t k h0 hn h' x' v')

def ProdValues : Prop :=
  ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (h : L.diagram.X.Supp (t.left k q hl)) (u : L.diagram.X.Supp (t.right k q hr)),
    let X := t.left k q hl
    let Y := t.right k q hr
    ∃ (h' : E.X.Supp X) (u' : E.X.Supp Y),
      ∀ (x : FA.CornerSpace L.diagram.toFlowCategoryDiagram X (FA.FModule.Strata.top L.diagram.X X h))
        (y : FA.CornerSpace L.diagram.toFlowCategoryDiagram Y (FA.FModule.Strata.top L.diagram.X Y u))
        (v : (ω₀.O X (FA.FModule.Strata.top L.diagram.X X h)).fiber x)
        (w : (ω₀.O Y (FA.FModule.Strata.top L.diagram.X Y u)).fiber y),
      ∃ (x' : FA.CornerSpace E.toFlowCategoryDiagram X (FA.FModule.Strata.top E.X X h'))
        (y' : FA.CornerSpace E.toFlowCategoryDiagram Y (FA.FModule.Strata.top E.X Y u'))
        (v' : (ω.O X (FA.FModule.Strata.top E.X X h')).fiber x')
        (w' : (ω.O Y (FA.FModule.Strata.top E.X Y u')).fiber y'),
        x'.val = (L.inclusion.incl X x.val).val ∧ y'.val = (L.inclusion.incl Y y.val).val ∧
        HEq (β X _ x v) v' ∧ HEq (β Y _ y w) w' ∧
        HEq (β t (productFace (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h u)
          ⟨prodPoint (D := L.diagram.toFlowCategoryDiagram) t k q hl hr x.val y.val,
            productFace_point_le (D := L.diagram.toFlowCategoryDiagram) t k q hl hr h u x y⟩
          (ω₀.prodIso t k q hl hr h u x y (v ⊗ₜ[ℤ] w)))
          (ω.prodIso t k q hl hr h' u' x' y' (v' ⊗ₜ[ℤ] w'))

/-- No freedom to change the atlas, its identifications or the given section. -/
def Restricts : Prop :=
  ∃ β : Fibres L ω ω₀,
    Sections L ω ω₀ β ∧
    (∀ t s, ChartValues (M := (A.atlas t (L.inclusion.stratum t s)).atlas)
      (N := (L.atlas.atlas t s).atlas) (r := L.cmp.r t s)
      (j := L.inclusion.cornerJ t s) (V := V t (L.inclusion.stratum t s))
      (L.cmp.geo t s) (ω.isOrientation t (L.inclusion.stratum t s))
      (ω₀.isOrientation t s) (β t s)) ∧
    TopValues L ω ω₀ β ∧ BoundaryValues L ω ω₀ β ∧
    FaceValues L ω ω₀ β ∧ ProdValues L ω ω₀ β

end ImplicitAtlas.Full.EQ.OrientationRestrictionAudit

namespace ImplicitAtlas.Full.EQ
open OrientationRestrictionAudit

/-- Restrict the given coherent orientation to the actual lift of layer 2d. -/
def EquivariantOrientationOpenRestrictAuditStatement : Prop :=
  ∀ {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    {B : ClosedFlowPartition C} {V : CornerDomains A}
    (L : EquivariantCornerRestriction B V), ActionSquares L →
    ∀ ω : FA.CornerAtlas.EquivariantCoherentOrientation E A,
      ∃ ω₀ : FA.CornerAtlas.EquivariantCoherentOrientation L.diagram L.atlas,
        Restricts L ω ω₀

end ImplicitAtlas.Full.EQ
end

namespace ImplicitAtlas.Full.EQ
set_option maxHeartbeats 4000000 in
theorem verify_EQ_ORIENTATION_OPEN_RESTRICT : EquivariantOrientationOpenRestrictAuditStatement :=
  equivariant_orientation_open_restrict
end ImplicitAtlas.Full.EQ
