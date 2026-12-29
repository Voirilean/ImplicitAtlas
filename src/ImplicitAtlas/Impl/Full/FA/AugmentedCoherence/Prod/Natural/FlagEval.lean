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


def FlagEval
    (f : HA.tensorCx ((virtualRel A R hA).obj (fullSupport X)) ((virtualRel B R hB).obj (fullSupport Y)) ⟶
        (virtualRel P R hP).obj (fullSupport (X × Y)))
    (E : ∀ (I J : Finset ι) (K L : Finset κ) (i j n : ℤ), i+j=n →
      (partialCx R A I J).X i → (partialCx R B K L).X j →
      (partialCx R P (productIndex I K) (productIndex J L)).X n) : Prop :=
  ∀ (i j n : ℤ) (h : i+j=n)
    (x : (partialCx R A (σ 0) (σ (Fin.last p))).X (i+p))
    (y : (partialCx R B (τ 0) (τ (Fin.last q))).X (j+q)),
    (f.f n).hom
      (HA.tensorIn ((virtualRel A R hA).obj (fullSupport X))
        ((virtualRel B R hB).obj (fullSupport Y)) n i j h (place A hA σ rfl rfl i x ⊗ₜ[R] place B hB τ rfl rfl j y)) =
    ∑ π : HA.LatticePath p q,
      (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount) •
      place P hP (route σ τ π) (route_lo σ τ π) (route_hi σ τ π) n
        (E (σ 0) (σ (Fin.last p)) (τ 0) (τ (Fin.last q)) (i+p) (j+q) (n+(p+q:ℕ))
          (by omega) x y)

theorem flagEval_of_components
    (f : HA.tensorCx ((virtualRel A R hA).obj (fullSupport X)) ((virtualRel B R hB).obj (fullSupport Y)) ⟶
        (virtualRel P R hP).obj (fullSupport (X × Y)))
    (μ : ∀ (I J : Finset ι) (K L : Finset κ), HA.tensorCx (partialCx R A I J) (partialCx R B K L) ⟶
        partialCx R P (productIndex I K) (productIndex J L))
    (hyp : ∃ (z : HA.EZCommutes (relDiagram A R hA (fullSupport X)) (relDiagram B R hB (fullSupport Y)))
      (u : HA.DiagramHom
        ((relDiagram A R hA (fullSupport X)).tensor (relDiagram B R hB (fullSupport Y)))
        (comapDiagram (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
          (relDiagram P R hP (fullSupport (X × Y))))),
      (∀ (a b : Finset ι × Finset κ) (hab : a ≤ b), u.app a b hab = μ a.1 b.1 a.2 b.2) ∧
      f = HA.ezArrow z ≫ HA.totalMap u ≫
          reindexTotal (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono
            (relDiagram P R hP (fullSupport (X × Y))))
    (E : ∀ (I J : Finset ι) (K L : Finset κ) (i j n : ℤ), i+j=n →
      (partialCx R A I J).X i → (partialCx R B K L).X j →
      (partialCx R P (productIndex I K) (productIndex J L)).X n)
    (he : ∀ (I J : Finset ι) (K L : Finset κ) (i j n : ℤ) (h : i+j=n)
      (x : (partialCx R A I J).X i) (y : (partialCx R B K L).X j),
      ((μ I J K L).f n).hom (HA.tensorIn (partialCx R A I J) (partialCx R B K L) n i j h
        (x ⊗ₜ[R] y)) = E I J K L i j n h x y) :
    FlagEval σ τ (A := A) (B := B) (P := P) (hA := hA) (hB := hB) (hP := hP) f E :=
  rel_eval σ τ (A := A) (B := B) (P := P) (hA := hA) (hB := hB) (hP := hP) f μ hyp E he
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
