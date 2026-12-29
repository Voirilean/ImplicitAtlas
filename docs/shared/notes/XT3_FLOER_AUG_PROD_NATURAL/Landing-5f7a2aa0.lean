import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.GrowPlace
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]

variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
variable (pin : ProductInput data d) {a b : D.X.Strata X} {a' b' : D.X.Strata Y}
    (h : a ≤ b) (h' : a' ≤ b')
    {p q : ℕ} (σ : HA.BarFlag (Finset (cornerIndex D A.index X b)) p)
    (τ : HA.BarFlag (Finset (cornerIndex D A.index Y b')) q)

abbrev routeT (π : HA.LatticePath p q) := enlFlag (pin.ident h h') (route σ τ π)

theorem routeT_lo (π : HA.LatticePath p q) :
    routeT data d pin h h' σ τ π 0 = joint data d pin h h' (σ 0) (τ 0) :=
  congrArg (enlI (pin.ident h h')) (route_lo σ τ π)

theorem routeT_hi (π : HA.LatticePath p q) :
    routeT data d pin h h' σ τ π (Fin.last (p+q)) =
      joint data d pin h h' (σ (Fin.last p)) (τ (Fin.last q)) :=
  congrArg (enlI (pin.ident h h')) (route_hi σ τ π)

abbrev landing (π : HA.LatticePath p q) (n : ℤ) :=
  place (closedA data T (prodStratum_mono D.X d h h'))
    (data.units T (prodStratum D.X d b b')) (routeT data d pin h h' σ τ π)
    (routeT_lo data d pin h h' σ τ π) (routeT_hi data d pin h h' σ τ π) n

abbrev enlargement :=
  faceComponent (pin.atlas h h') (closedA data T (prodStratum_mono D.X d h h'))
    (pin.units h h') (data.units T (prodStratum D.X d b b'))
    (Set.range (prodIdx A.index d b b')) (pin.valid h h')
    (fun a => data.units T (prodStratum D.X d b b') a.val) (pin.ident h h')
    (pin.cycle b b').val (pin.cycle b b').closed

abbrev exterior := fullArrow (pin.exterior h h')


end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
