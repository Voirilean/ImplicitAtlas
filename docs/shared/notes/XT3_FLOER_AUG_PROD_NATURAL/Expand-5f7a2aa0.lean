import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Placed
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

theorem expand_ext (i j n : ℤ) (hij : i+j=n)
    (x : (partialCx R (closedA data X h) (σ 0) (σ (Fin.last p))).X (i+p))
    (y : (partialCx R (closedA data Y h') (τ 0) (τ (Fin.last q))).X (j+q)) :
    ((exterior data d pin h h').f n).hom
      (HA.tensorIn (relV data X h) (relV data Y h') n i j hij (insertFlag data X h σ i x ⊗ₜ[R] insertFlag data Y h' τ j y)) =
    ∑ π : HA.LatticePath p q,
      (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount) •
      place (pin.atlas h h') (pin.units h h') (route σ τ π) (route_lo σ τ π) (route_hi σ τ π) n
        (pp R (pin.exterior h h') (σ 0) (σ (Fin.last p)) (τ 0) (τ (Fin.last q))
          (i+p) (j+q) (n+(p+q:ℕ)) (pairedDegree hij p q) x y) := by
  unfold exterior relV insertFlag diagram
  exact eval_placed σ τ (A := closedA data X h) (B := closedA data Y h') (P := pin.atlas h h')
    (hA := data.units X b) (hB := data.units Y b') (hP := pin.units h h')
    (fullArrow (pin.exterior h h')) (pp R (pin.exterior h h'))
    (ext_flags σ τ (A := closedA data X h) (B := closedA data Y h') (P := pin.atlas h h')
      (hA := data.units X b) (hB := data.units Y b') (hP := pin.units h h')
      (pin.exterior h h')) i j n hij x y
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
