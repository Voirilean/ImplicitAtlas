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


def partialArrow (I J : Finset ι) (K L : Finset κ) :
    HA.tensorCx (partialCx R A I J) (partialCx R B K L) ⟶
        partialCx R P (productIndex I K) (productIndex J L) :=
  ext.partialProduct I J K L (fullSupport X) (fullSupport Y) ≫
    eqToHom (congrArg (partialRel P R (productIndex I K) (productIndex J L)).obj
      (productSupport_fullSupport (Y₁ := X) (Y₂ := Y)))

theorem partialArrow_in (I J : Finset ι) (K L : Finset κ) (i j n : ℤ) (h : i+j=n)
    (x : (partialCx R A I J).X i) (y : (partialCx R B K L).X j) :
    ((partialArrow ext I J K L).f n).hom (HA.tensorIn (partialCx R A I J) (partialCx R B K L) n i j h
        (x ⊗ₜ[R] y)) = pp R ext I J K L i j n h x y := by
  unfold partialArrow pp
  rfl
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
