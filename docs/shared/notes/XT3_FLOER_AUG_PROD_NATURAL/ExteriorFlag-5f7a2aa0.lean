import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.RelEval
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


theorem ext_flags (i j n : ℤ) (h : i+j=n)
    (x : (partialCx R A (σ 0) (σ (Fin.last p))).X (i+p))
    (y : (partialCx R B (τ 0) (τ (Fin.last q))).X (j+q)) :
    ((ext.rel (fullSupport X) (fullSupport Y) ≫
      eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport)).f n).hom
      (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X))
        ((virtualRel B R hB).obj (fullSupport Y)) n i j h (place A hA σ rfl rfl i x ⊗ₜ[R] place B hB τ rfl rfl j y)) =
    ∑ π : HA.LatticePath p q,
      (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount) •
      place P hP (route σ τ π) (route_lo σ τ π) (route_hi σ τ π) n
        (pp R ext (σ 0) (σ (Fin.last p)) (τ 0) (τ (Fin.last q)) (i+p) (j+q) (n+(p+q:ℕ)) (by omega) x y) := by
  exact rel_eval σ τ (A := A) (B := B) (P := P) (hA := hA) (hB := hB) (hP := hP)
    (ext.rel (fullSupport X) (fullSupport Y) ≫
      eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport))
    (fun I J K L => ext.partialProduct I J K L (fullSupport X) (fullSupport Y) ≫
      eqToHom (congrArg (partialRel P R (productIndex I K) (productIndex J L)).obj
        productSupport_fullSupport))
    (ActProd.rel_full R ext) (pp R ext) (fun _ _ _ _ _ _ _ _ _ _ => rfl) i j n h x y
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
