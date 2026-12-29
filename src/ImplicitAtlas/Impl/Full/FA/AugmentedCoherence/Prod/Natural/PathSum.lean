import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Component
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Scaled
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 1600000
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

def pathSum (i j k : ℤ) (he : i-a.codim+p+(j-a'.codim+q)=k+(p+q:ℕ))
    (x : (partialCx R (closedA data X h) (σ 0) (σ (Fin.last p))).X (i-a.codim+p))
    (y : (partialCx R (closedA data Y h') (τ 0) (τ (Fin.last q))).X (j-a'.codim+q)) :
    (relV data T (prodStratum_mono D.X d h h')).X k :=
    ∑ π : HA.LatticePath p q,
      (-1:R)^π.invCount • landing data d pin h h' σ τ π k
        (coeff R X.vdim a.codim a'.codim i j q •
          vertex data d pin h h' (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _))
            (i-a.codim+p) (j-a'.codim+q) (k+(p+q:ℕ)) he x y)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
