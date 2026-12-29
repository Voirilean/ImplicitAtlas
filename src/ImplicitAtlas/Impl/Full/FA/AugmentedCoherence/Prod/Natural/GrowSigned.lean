import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Grow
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
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {r : ι → κ}
  {g : GA.RestrictionValid Q (Set.range r)} (φ : AtlasMap P (Q.restrict (Set.range r) g))

theorem grow_signed (s : Seeds R Q.lab) (I J : Finset ι) (ee : I ⊆ J)
    (m : ℤ) (p p' : ℕ) (h : d+(rank P.lab : ℤ)-p=m) (h' : e+(rank Q.lab : ℤ)-p'=m)
    (hp : p+added Q.lab r=p') (y : (partialCx R P I J).X m)
    (a : R) (x : Chains R (based P.lab (baseOf P I J)) p)
    (hv : pcv R P I J m p h y = a • x) :
    pcv R Q (enlI φ I) (enlI φ J) m p' h'
      (enlMap R φ (cycleProd R Q.lab s (extra r)) I J ee m y) =
      a • (grow φ I J ee).mul R hp x (seedTop R Q.lab s (extra r)) :=
  by
    rw [grow_pcv R φ s I J ee m p p' h h' hp y,hv,map_smul,LinearMap.smul_apply]
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
