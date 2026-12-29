import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.FlagEval
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 70000
variable (R : Type) [CommRing R]
variable {R}

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
  {p q : ℕ} (σ : HA.BarFlag (Finset ι) p) (τ : HA.BarFlag (Finset κ) q)
  (π : HA.LatticePath p q)

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {d e : ℤ}
  {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e}
  {P : GA.Atlas (X × Y) (ι ⊕ κ) (d+e)}
  {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}
  (ext : RelativeExteriorProduct A B P hA hB hP)


def fullArrow :
    HA.tensorCx ((virtualRel A R hA).obj (fullSupport X)) ((virtualRel B R hB).obj (fullSupport Y)) ⟶
        (virtualRel P R hP).obj (fullSupport (X × Y)) :=
  by
    let ej : productSupport (fullSupport X) (fullSupport Y) = fullSupport (X × Y) :=
      productSupport_fullSupport (Y₁ := X) (Y₂ := Y)
    let a : HA.tensorCx ((virtualRel A R hA).obj (fullSupport X))
        ((virtualRel B R hB).obj (fullSupport Y)) ⟶
        (virtualRel P R hP).obj (productSupport (fullSupport X) (fullSupport Y)) :=
      ext.rel (fullSupport X) (fullSupport Y)
    exact a ≫ eqToHom (congrArg (virtualRel P R hP).obj ej)

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
