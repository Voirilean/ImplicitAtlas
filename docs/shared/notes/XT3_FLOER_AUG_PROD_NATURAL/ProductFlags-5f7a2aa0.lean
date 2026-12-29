import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Unshifted
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 2400000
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

theorem product_flags (i j n : ℤ) (hij : i+j=n)
    (x : (partialCx R (closedA data X h) (σ 0) (σ (Fin.last p))).X (i-a.codim+p))
    (y : (partialCx R (closedA data Y h') (τ 0) (τ (Fin.last q))).X (j-a'.codim+q)) :
    ((prodComp pin h h').f n).hom (HA.tensorIn (relTerm data X h) (relTerm data Y h') n i j hij
      (insertFlag data X h σ (i-a.codim) x ⊗ₜ[R] insertFlag data Y h' τ (j-a'.codim) y)) =
    ∑ π : HA.LatticePath p q,
      (-1:R)^π.invCount • landing data d pin h h' σ τ π (n-(-1)-(prodStratum D.X d a a').codim)
        (coeff R X.vdim a.codim a'.codim i j q •
          vertex data d pin h h' (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _))
            (i-a.codim+p) (j-a'.codim+q) (n-(-1)-(prodStratum D.X d a a').codim+(p+q:ℕ))
            (by rw [codim_prodStratum]; omega) x y) := by
  have hc : (a.codim:ℤ)+a'.codim = -1+((prodStratum D.X d a a').codim:ℤ) := by
    rw [codim_prodStratum]; omega
  unfold prodComp relTerm
  rw [shifted_apply (B := relV data X h) (C := relV data Y h')
    (U := relV data T (prodStratum_mono D.X d h h')) a.codim a'.codim
    (prodStratum D.X d a a').codim hc (prodVirtual pin h h') i j n hij
    (insertFlag data X h σ (i-a.codim) x) (insertFlag data Y h' τ (j-a'.codim) y)]
  exact unshifted_flags data d pin h h' σ τ i j n
    (n-(-1)-(prodStratum D.X d a a').codim) hij (by omega) x y
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
