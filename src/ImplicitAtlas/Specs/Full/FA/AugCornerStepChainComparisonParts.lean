import ImplicitAtlas.Specs.Full.FA.AugCornerStepChainParts

open CategoryTheory
open scoped DirectSum Classical TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 800000

/-- Independence of the evaluated local class from a slice representative (Pardon, Lemma 4.3.2). -/
def EvaluatedBoundaryIndependence : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (u : GA.NormalProductLaws A R)
    (x : X) (W : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0)
    (I : Finset ι) (y : GA.BoundaryRegular A I)
    (p : GA.Foot A.transitions ∅ I y.val.val (A.base x))
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R)
    (z z' : (boundarySlicePair A R I y).cycles
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))),
    EvaluatedBoundaryRepresentative A R h u x W I y p w v z →
    EvaluatedBoundaryRepresentative A R h u x W I y p w v z' →
    ((boundarySlicePair A R I y).homologyπ
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom z = ((boundarySlicePair A R I y).homologyπ
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom z'

/-- Construct a compatible representative by separating the distinguished face
from the other faces in the chain-level sum (Pardon, §§4.3 and 7.3). -/
def DistinguishedFaceRepresentativeStatement : Prop :=
  ∀ (c : GeomContext) (t : FlowTriple c.P) (s0 s1 u : c.F.X.Strata t)
    (hlt : s0 < s1) (hcodim : s0.codim = s1.codim + 1) (hs1 : s1 ≤ u) (hs0 : s0 ≤ u)
    (p : c.F.X.obj t)
    (hx_lt : (c.F.toFlowCategoryDiagram.stratification t).level p < s0)
    (u1 : GA.NormalProductLaws (closedA c.data t hs1) c.R)
    (u0 : GA.NormalProductLaws (closedA c.data t hs0) c.R)
    (σ : c.R) (hσ : σ * σ = 1)
    (W1 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs1) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))).cycles 0)
    (W0 : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
      (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).cycles 0),
    HasCornerBdDecomp c t hlt hcodim hs1 hs0 p hx_lt.le σ W1 W0 →
      ∀ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u))
        (y0 : GA.BoundaryRegular (closedA c.data t hs0) I)
        (p0 : GA.Foot (closedA c.data t hs0).transitions ∅ I y0.val.val
          ((closedA c.data t hs0).base (closedPt c t hs0 p hx_lt.le)))
        (p1 : GA.Foot (closedA c.data t hs1).transitions ∅ I
          (inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0).val.val
          ((closedA c.data t hs1).base (closedPt c t hs1 p (hx_lt.le.trans hlt.le))))
        (hM0 : (chainIndex (chainShift (closedA c.data t hs0))).f
          (GA.regDim (closedA c.data t hs0) I - 1 +
            GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)) = 1)
        (a0 : (boundarySliceChains (closedA c.data t hs0) c.R I
          (pointK (closedPt c t hs0 p hx_lt.le))).X
          (GA.regDim (closedA c.data t hs0) I - 1 +
            GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I)))
        (W0' : (HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
          (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).cycles 0),
        (((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
            (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).iCycles 0).hom
            W0').1 =
          ((HA.vertexIncl (bdDiagram (closedA c.data t hs0) c.R (c.data.units t u)
              (pointK (closedPt c t hs0 p hx_lt.le))) I).f (0 + 1)).hom
            (((boundaryChains (closedA c.data t hs0) c.R I I
                (pointK (closedPt c t hs0 p hx_lt.le))).extendXIso
                (chainIndex (chainShift (closedA c.data t hs0))) hM0).inv.hom
              (((boundarySliceChainMap (closedA c.data t hs0) c.R I
                (pointK (closedPt c t hs0 p hx_lt.le))).f _).hom a0)) →
        ((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
            (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).homologyπ 0).hom W0 =
          ((HA.cone ((virtualBoundaryArrow (closedA c.data t hs0) c.R
            (c.data.units t u)).app (pointK (closedPt c t hs0 p hx_lt.le)))).homologyπ 0).hom
            W0' →
        ∀ (w : GA.ObsLine (closedA c.data t hs0).lab I c.R)
          (v : GA.ObsLine (closedA c.data t hs0).lab (Finset.univ \ I) c.R)
            (ζ0 : (boundarySlicePair (closedA c.data t hs0) c.R I y0).cycles
              (GA.regDim (closedA c.data t hs0) I - 1 +
                GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))),
            ((boundarySlicePair (closedA c.data t hs0) c.R I y0).iCycles
                (GA.regDim (closedA c.data t hs0) I - 1 +
                  GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom ζ0 =
              ((evalChains (closedA c.data t hs0).lab Finset.univ _
                  (boundarySliceChainAct (closedA c.data t hs0) c.R I
                    (pointK (closedPt c t hs0 p hx_lt.le)))
                  (obsCross (closedA c.data t hs0) c.R u0 I w v) ≫
                toPoint (boundarySliceSupport (closedA c.data t hs0) I
                    (pointK (closedPt c t hs0 p hx_lt.le))) (y0, 0)
                  (boundarySlice_point_mem (closedA c.data t hs0) I
                    (pointK (closedPt c t hs0 p hx_lt.le))
                    (closedPt c t hs0 p hx_lt.le) (Set.mem_singleton _) y0 p0)).f
                  (GA.regDim (closedA c.data t hs0) I - 1 +
                    GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom a0 →
            (∃ ζ1 : (boundarySlicePair (closedA c.data t hs1) c.R I ((inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0))).cycles (GA.regDim (closedA c.data t hs1) I - 1 + GA.dimE (closedA c.data t hs1).lab (Finset.univ \ I)), EvaluatedBoundaryRepresentative (closedA c.data t hs1) c.R (c.data.units t u) u1
              (closedPt c t hs1 p (hx_lt.le.trans hlt.le)) W1 I ((inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0)) p1 w v ζ1) →
            ∃ ζ1 : (boundarySlicePair (closedA c.data t hs1) c.R I ((inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0))).cycles (GA.regDim (closedA c.data t hs1) I - 1 + GA.dimE (closedA c.data t hs1).lab (Finset.univ \ I)), EvaluatedBoundaryRepresentative (closedA c.data t hs1) c.R (c.data.units t u) u1
              (closedPt c t hs1 p (hx_lt.le.trans hlt.le)) W1 I ((inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0)) p1 w v ζ1 ∧
            ProdCornerRel (c.subB.atlas t u) (c.data.valid t u) c.R
              ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0
              (σ • ((boundarySlicePair (closedA c.data t hs1) c.R I ((inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0))).homologyπ (GA.regDim (closedA c.data t hs1) I - 1 + GA.dimE (closedA c.data t hs1).lab (Finset.univ \ I))).hom ζ1)
              (((boundarySlicePair (closedA c.data t hs0) c.R I y0).homologyπ
                (GA.regDim (closedA c.data t hs0) I - 1 +
                  GA.dimE (closedA c.data t hs0).lab (Finset.univ \ I))).hom ζ0)

end ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
