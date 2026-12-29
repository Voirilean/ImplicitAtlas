import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.GrowRoute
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
theorem pairedDegree {i j n : ℤ} (h : i+j=n) (p q : ℕ) :
    i+(p:ℤ)+(j+(q:ℤ))=n+(p+q:ℕ) := by omega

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


theorem eval_placed
    (f : HA.tensorCx ((virtualRel A R hA).obj (fullSupport X)) ((virtualRel B R hB).obj (fullSupport Y)) ⟶
        (virtualRel P R hP).obj (fullSupport (X × Y)))
    (E : ∀ (I J : Finset ι) (K L : Finset κ) (i j n : ℤ), i+j=n →
      (partialCx R A I J).X i → (partialCx R B K L).X j →
      (partialCx R P (productIndex I K) (productIndex J L)).X n)
    (H : FlagEval σ τ (A := A) (B := B) (P := P) (hA := hA) (hB := hB) (hP := hP) f E)
    (i j n : ℤ) (h : i+j=n)
    (x : (partialCx R A (σ 0) (σ (Fin.last p))).X (i+p))
    (y : (partialCx R B (τ 0) (τ (Fin.last q))).X (j+q)) :
    (f.f n).hom
      (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X))
        ((virtualRel B R hB).obj (fullSupport Y)) n i j h (HA.flagSumIn (relDiagram A R hA (fullSupport X)) p i
          (HA.flagIn (relDiagram A R hA (fullSupport X)) p (i+p) σ x) ⊗ₜ[R] HA.flagSumIn (relDiagram B R hB (fullSupport Y)) q j
          (HA.flagIn (relDiagram B R hB (fullSupport Y)) q (j+q) τ y))) =
    ∑ π : HA.LatticePath p q,
      (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount) •
      place P hP (route σ τ π) (route_lo σ τ π) (route_hi σ τ π) n
        (E (σ 0) (σ (Fin.last p)) (τ 0) (τ (Fin.last q)) (i+p) (j+q) (n+(p+q:ℕ))
          (pairedDegree h p q) x y) := H i j n h x y
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
