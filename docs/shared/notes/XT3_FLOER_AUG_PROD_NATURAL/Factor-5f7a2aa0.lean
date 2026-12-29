import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Landing
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.ShiftEval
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


theorem virtual_factor :
    prodVirtual pin h h' =
      (pin.sign h h' : ℤ) • (exterior data d pin h h' ≫ enlargement data d pin h h') := by
  unfold prodVirtual prodComponent
  refine congrArg (fun f : HA.tensorCx (relV data X h) (relV data Y h') ⟶
      relV data T (prodStratum_mono D.X d h h') => (pin.sign h h' : ℤ) • f) ?_
  exact (Category.assoc ((pin.exterior h h').rel (fullSupport _) (fullSupport _))
    (eqToHom (congrArg (virtualRel (pin.atlas h h') R (pin.units h h')).obj productSupport_fullSupport))
    (enlargement data d pin h h')).symm
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
