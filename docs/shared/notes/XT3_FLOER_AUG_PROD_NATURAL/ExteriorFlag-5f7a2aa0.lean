import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Place
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.ProdComp
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
open ProdSStar (ezMap_in latticePath_embed_eq)

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
  {p q : ℕ} (σ : HA.BarFlag (Finset ι) p) (τ : HA.BarFlag (Finset κ) q)
  (π : HA.LatticePath p q)

abbrev route :=
  pushFlag (fun s : Finset ι × Finset κ => productIndex s.1 s.2)
    productIndex_strictMono (π.flag σ τ)

theorem route_lo : route σ τ π 0 = productIndex (σ 0) (τ 0) := by
  change productIndex (σ (π.pos 0).1) (τ (π.pos 0).2) = _
  rw [π.start]

theorem route_hi : route σ τ π (Fin.last (p+q)) = productIndex (σ (Fin.last p)) (τ (Fin.last q)) := by
  change productIndex (σ (π.pos (Fin.last (p+q))).1) (τ (π.pos (Fin.last (p+q))).2) = _
  rw [π.stop]

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {d e : ℤ}
  {A : GA.Atlas X ι d} {B : GA.Atlas Y κ e}
  {P : GA.Atlas (X × Y) (ι ⊕ κ) (d+e)}
  {hA : GA.UnitsAt A.lab R} {hB : GA.UnitsAt B.lab R} {hP : GA.UnitsAt P.lab R}
  (ext : RelativeExteriorProduct A B P hA hB hP)

theorem route_value {a b : Finset ι × Finset κ}
    (ha : a = (σ 0,τ 0)) (hb : b = (σ (Fin.last p),τ (Fin.last q)))
    (he : HA.tensorCx (partialCx R A (σ 0) (σ (Fin.last p))) (partialCx R B (τ 0) (τ (Fin.last q))) =
      HA.tensorCx (partialCx R A a.1 b.1) (partialCx R B a.2 b.2))
    (i j n : ℤ) (h : i+j=n)
    (x : (partialCx R A (σ 0) (σ (Fin.last p))).X i)
    (y : (partialCx R B (τ 0) (τ (Fin.last q))).X j) :
    HEq (((ext.partialProduct a.1 b.1 a.2 b.2 (fullSupport X) (fullSupport Y) ≫
      eqToHom (congrArg (partialRel P R (productIndex a.1 a.2) (productIndex b.1 b.2)).obj
        productSupport_fullSupport)).f n).hom
      (((eqToHom he).f n).hom (HA.tensorIn _ _ n i j h (x ⊗ₜ[R] y))))
      (pp R ext (σ 0) (σ (Fin.last p)) (τ 0) (τ (Fin.last q)) i j n h x y) := by
  subst a b
  rfl

theorem ext_flags (i j n : ℤ) (h : i+j=n)
    (x : (partialCx R A (σ 0) (σ (Fin.last p))).X (i+p))
    (y : (partialCx R B (τ 0) (τ (Fin.last q))).X (j+q)) :
    ((ext.rel (fullSupport X) (fullSupport Y) ≫
      eqToHom (congrArg (virtualRel P R hP).obj productSupport_fullSupport)).f n).hom
      (HA.tensorIn _ _ n i j h (place A hA σ rfl rfl i x ⊗ₜ[R] place B hB τ rfl rfl j y)) =
    ∑ π : HA.LatticePath p q,
      (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) * (-1:R)^π.invCount) •
      place P hP (route σ τ π) (route_lo σ τ π) (route_hi σ τ π) n
        (pp R ext _ _ _ _ (i+p) (j+q) (n+(p+q:ℕ)) (by omega) x y) := by
  obtain ⟨z,u,hu,heq⟩ := ActProd.rel_full R ext
  let F := relDiagram A R hA (fullSupport X)
  let G := relDiagram B R hB (fullSupport Y)
  let T := relDiagram P R hP (fullSupport (X × Y))
  rw [heq]
  change reindexSum (fun s : Finset ι × Finset κ => productIndex s.1 s.2) productIndex_strictMono T n
    (HA.flagSumMap u n (HA.ezMap F G n
      (HA.tensorIn (HA.totalDiagram F) (HA.totalDiagram G) n i j h
        (HA.flagSumIn F p i (HA.flagIn F p (i+p) σ x) ⊗ₜ[R]
          HA.flagSumIn G q j (HA.flagIn G q (j+q) τ y))))) = _
  rw [ezMap_in]
  simp only [map_sum,map_smul,HA.flagSumMap_in,HA.flagColumnMap_in,reindexSum_in,reindexColumn_in]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [latticePath_embed_eq,hu]
  apply congrArg (fun w => (HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ)) *
    (-1:R)^π.invCount) • w)
  refine place_congr P hP (route σ τ π) rfl rfl n (route σ τ π) (route_lo σ τ π)
    (route_hi σ τ π) rfl _ _ ?_
  have lo : (π.flag σ τ) 0 = (σ 0,τ 0) := by
    change (σ (π.pos 0).1,τ (π.pos 0).2) = _
    rw [π.start]
  have hi : (π.flag σ τ) (Fin.last (p+q)) = (σ (Fin.last p),τ (Fin.last q)) := by
    change (σ (π.pos (Fin.last (p+q))).1,τ (π.pos (Fin.last (p+q))).2) = _
    rw [π.stop]
  exact route_value σ τ ext lo hi (by rw [lo,hi]) (i+p) (j+q) (n+(p+q:ℕ)) (by omega) x y
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
