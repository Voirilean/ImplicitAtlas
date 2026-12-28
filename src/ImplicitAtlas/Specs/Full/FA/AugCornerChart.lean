/-
Chart independence of the germ product relation `IsProdValue` of
XT3_FLOER_AUG_BDRY_CORNER_COHERENCE: it suffices to check it on one pair of charts at
the two points.  Statements only.
-/
import ImplicitAtlas.Specs.Full.FA.AugCornerCoherence

open CategoryTheory
open scoped DirectSum Classical TensorProduct

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

/-- The relation of `IsProdValue` on one pair of charts `(I, J)` at the chart points `y`, `y'`,
with the product chart map `f` and the coordinate map `φ`. -/
def IsProdValueAt (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
    (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (x : CornerSpace c.F.toFlowCategoryDiagram A sA)
    (x' : CornerSpace c.F.toFlowCategoryDiagram B sB)
    (z : CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB))
    (v : ↥((c.ω.O A sA).fiber x)) (v' : ↥((c.ω.O B sB).fiber x'))
    (V : ↥((c.ω.O T (prodStratum c.F.X d sA sB)).fiber z))
    (l : HA.RelativeShuffleLeibniz ℤ)
    (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index A sA))
    (J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index B sB))
    (y : (c.Atl.atlas A sA).atlas.Regular I) (y' : (c.Atl.atlas B sB).atlas.Regular J)
    (foot : GA.Foot (c.Atl.atlas A sA).atlas.transitions ∅ I y.val
      ((c.Atl.atlas A sA).atlas.base x))
    (foot' : GA.Foot (c.Atl.atlas B sB).atlas.transitions ∅ J y'.val
      ((c.Atl.atlas B sB).atlas.base x'))
    (f : C((c.Atl.atlas A sA).atlas.Regular I × (c.Atl.atlas B sB).atlas.Regular J,
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.Regular
        ((I.disjSum J).image (prodIdx c.Atl.index d sA sB))))
    (foot₃ : GA.Foot (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.transitions ∅
      ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)) (f (y, y')).val
      ((c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.base z))
    (φ : C(GA.E (c.Atl.atlas A sA).atlas.lab I × GA.E (c.Atl.atlas B sB).atlas.lab J,
      GA.E (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab
        ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)))) : Prop :=
  ∀ (w : ↥(GA.ObsLine (c.Atl.atlas A sA).atlas.lab I ℤ))
    (w' : ↥(GA.ObsLine (c.Atl.atlas B sB).atlas.lab J ℤ))
    (W : ↥(GA.ObsLine (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab
      ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)) ℤ)),
    PushesTo φ (0, 0) 0
        (HA.pointCrossBilinear ℤ l (0 : GA.E (c.Atl.atlas A sA).atlas.lab I)
          (0 : GA.E (c.Atl.atlas B sB).atlas.lab J)
          (GA.dimE _ I) (GA.dimE _ J) w w')
        (m := GA.dimE (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab
          ((I.disjSum J).image (prodIdx c.Atl.index d sA sB))) W →
    GermProd l f y y'
      (paritySign ((GA.dimE (c.Atl.atlas A sA).atlas.lab I : ℤ) *
        cornerDim c.F.toFlowCategoryDiagram B sB))
      (c.ω.isOrientation A sA I x y foot v w)
      (c.ω.isOrientation B sB J x' y' foot' v' w')
      (c.ω.isOrientation T (prodStratum c.F.X d sA sB) _ z (f (y, y')) foot₃ V W)

/-- **Chart independence.**  If the product relation holds on some pair of charts at the two
points, then it holds on all pairs (`IsProdValue`). -/
def ProdChartIndependenceStatement : Prop :=
  ∀ (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B)
    (sA : c.F.X.Strata A) (sB : c.F.X.Strata B)
    (x : CornerSpace c.F.toFlowCategoryDiagram A sA)
    (x' : CornerSpace c.F.toFlowCategoryDiagram B sB)
    (z : CornerSpace c.F.toFlowCategoryDiagram T (prodStratum c.F.X d sA sB))
    (v : ↥((c.ω.O A sA).fiber x)) (v' : ↥((c.ω.O B sB).fiber x'))
    (V : ↥((c.ω.O T (prodStratum c.F.X d sA sB)).fiber z)),
    (∀ l : HA.RelativeShuffleLeibniz ℤ,
      ∃ (I : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index A sA))
        (J : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index B sB))
        (y : (c.Atl.atlas A sA).atlas.Regular I) (y' : (c.Atl.atlas B sB).atlas.Regular J)
        (foot : GA.Foot (c.Atl.atlas A sA).atlas.transitions ∅ I y.val
          ((c.Atl.atlas A sA).atlas.base x))
        (foot' : GA.Foot (c.Atl.atlas B sB).atlas.transitions ∅ J y'.val
          ((c.Atl.atlas B sB).atlas.base x'))
        (f : C((c.Atl.atlas A sA).atlas.Regular I × (c.Atl.atlas B sB).atlas.Regular J,
          (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.Regular
            ((I.disjSum J).image (prodIdx c.Atl.index d sA sB))))
        (_ : Function.Injective f)
        (_ : ∀ p, (f p).val = c.Atl.identification.prod d sA sB I J (p.1.val, p.2.val))
        (foot₃ : GA.Foot (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.transitions ∅
          ((I.disjSum J).image (prodIdx c.Atl.index d sA sB)) (f (y, y')).val
          ((c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.base z))
        (φ : C(GA.E (c.Atl.atlas A sA).atlas.lab I × GA.E (c.Atl.atlas B sB).atlas.lab J,
          GA.E (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab
            ((I.disjSum J).image (prodIdx c.Atl.index d sA sB))))
        (_ : ObsMatchesProd (c.Atl.atlas A sA).atlas.lab (c.Atl.atlas B sB).atlas.lab
          (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas.lab (prodIdx c.Atl.index d sA sB)
          I J φ),
        IsProdValueAt c d sA sB x x' z v v' V l I J y y' foot foot' f foot₃ φ) →
    IsProdValue c d sA sB x x' z v v' V

end ImplicitAtlas.Full.FA.AugBoundaryCornerCoherence
end
