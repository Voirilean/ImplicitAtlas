import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Landing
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


theorem grow_route (π : HA.LatticePath p q) (n : ℤ)
    (w : (partialCx R (pin.atlas h h') (productIndex (σ 0) (τ 0))
      (productIndex (σ (Fin.last p)) (τ (Fin.last q)))).X (n+(p+q:ℕ))) :
    ((enlargement data d pin h h').f n).hom (place (pin.atlas h h') (pin.units h h') (route σ τ π)
      (route_lo σ τ π) (route_hi σ τ π) n w) =
    landing data d pin h h' σ τ π n (enlMap R (pin.ident h h') (pin.cycle b b').val _ _
      (productIndex_mono (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _))) (n+(p+q:ℕ)) w) :=
  grow_place R (P := pin.atlas h h') (Q := closedA data T (prodStratum_mono D.X d h h'))
    (S := Set.range (prodIdx A.index d b b')) (g := pin.valid h h') (pin.ident h h') (pin.units h h') (data.units T (prodStratum D.X d b b'))
    (pin.cycle b b').val (pin.cycle b b').closed (route σ τ π) (route_lo σ τ π)
    (route_hi σ τ π) (productIndex_mono (σ.monotone (Fin.zero_le _))
      (τ.monotone (Fin.zero_le _))) n w
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
