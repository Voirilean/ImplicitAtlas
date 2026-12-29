import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.TotalExt
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 2400000
variable (R : Type) [CommRing R]
variable {R}

theorem apply_square {B C B' C' U U' : HA.ComplexOf R}
    (r : B ⟶ B') (s : C ⟶ C') (k : U ⟶ U')
    (f : HA.tensorCx B' C' ⟶ shiftCx (-1) U') (g : HA.tensorCx B C ⟶ shiftCx (-1) U)
    (n m j : ℤ) (h : m+j=n) (x : B.X m) (y : C.X j)
    (H : (f.f n).hom (HA.tensorIn B' C' n m j h
      (((r.f m).hom x) ⊗ₜ[R] ((s.f j).hom y))) =
        (k.f (n-(-1))).hom ((g.f n).hom (HA.tensorIn B C n m j h (x ⊗ₜ[R] y)))) :
    ((HA.tensorMap r s ≫ f).f n).hom (HA.tensorIn B C n m j h (x ⊗ₜ[R] y)) =
      ((g ≫ shiftMap k (-1)).f n).hom (HA.tensorIn B C n m j h (x ⊗ₜ[R] y)) := by
  change (f.f n).hom (HA.tensorMapAux r s n (HA.tensorIn B C n m j h (x ⊗ₜ[R] y))) =
    (k.f (n-(-1))).hom ((g.f n).hom (HA.tensorIn B C n m j h (x ⊗ₜ[R] y)))
  rw [HA.tensorMapAux_in]
  exact H

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)


theorem rel_hom_ext (X Y : FlowTriple P)
    {a b : D.X.Strata X} {a' b' : D.X.Strata Y} (h : a ≤ b) (h' : a' ≤ b')
    {U : HA.ComplexOf R}
    (u v : HA.tensorCx (relTerm data X h) (relTerm data Y h') ⟶ U)
    (H : ∀ (n m k : ℤ) (hmk : m+k=n) (p q : ℕ)
      (σ : HA.BarFlag (Finset (cornerIndex D A.index X b)) p)
      (τ : HA.BarFlag (Finset (cornerIndex D A.index Y b')) q)
      (x : (partialCx R (closedA data X h) (σ 0) (σ (Fin.last p))).X (m-a.codim+p))
      (y : (partialCx R (closedA data Y h') (τ 0) (τ (Fin.last q))).X (k-a'.codim+q)),
      (u.f n).hom (HA.tensorIn (relTerm data X h) (relTerm data Y h') n m k hmk
        (insertFlag data X h σ (m-a.codim) x ⊗ₜ[R] insertFlag data Y h' τ (k-a'.codim) y)) =
      (v.f n).hom (HA.tensorIn (relTerm data X h) (relTerm data Y h') n m k hmk
        (insertFlag data X h σ (m-a.codim) x ⊗ₜ[R] insertFlag data Y h' τ (k-a'.codim) y))) :
      u = v := by
  exact total_hom_ext (diagram data X h) (diagram data Y h') a.codim a'.codim u v H
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
