import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Place
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Route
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


theorem slot_place {U : Type} [TopologicalSpace U] [CompactSpace U] [T2Space U]
    {α : Type} [DecidableEq α] [Fintype α] {k : ℤ}
    (B : GA.Atlas U α k) (hb : GA.UnitsAt B.lab R)
    {p : ℕ} (σ : HA.BarFlag (Finset α) p) {I J : Finset α}
    (hi : σ 0 = I) (hj : σ (Fin.last p) = J) (h : I ≤ J) (n : ℤ)
    (x : (partialCx R B I J).X (n+p)) :
    slot (relDiagram B R hb (fullSupport U)) σ hi hj h n x = place B hb σ hi hj n x := by
  subst I J
  rfl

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
  obtain ⟨z,u,hu,heq⟩ := ActProd.rel_full R ext
  rw [heq]
  refine (route_diagram σ τ (relDiagram A R hA (fullSupport X)) (relDiagram B R hB (fullSupport Y))
    (relDiagram P R hP (fullSupport (X × Y))) u z i j n h x y).trans ?_
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [hu, slot_place]
  rfl
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
