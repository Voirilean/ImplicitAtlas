import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Component
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Scale
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 2600000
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


theorem scaled_component (s : R) (i j n : ℤ) (hij : i+j=n)
    (x : (partialCx R (closedA data X h) (σ 0) (σ (Fin.last p))).X (i+p))
    (y : (partialCx R (closedA data Y h') (τ 0) (τ (Fin.last q))).X (j+q)) :
    s • ((relV data T (prodStratum_mono D.X d h h')).XIsoOfEq (rfl : n=n)).hom.hom
      (((prodVirtual pin h h').f n).hom (HA.tensorIn (relV data X h) (relV data Y h') n i j hij
        (insertFlag data X h σ i x ⊗ₜ[R] insertFlag data Y h' τ j y))) =
    ∑ π : HA.LatticePath p q,
      (-1:R)^π.invCount • landing data d pin h h' σ τ π n
        ((s * ((pin.sign h h' : ℤ):R) * HA.exchangeSign R (HA.parityOf i) (HA.parityOf (q:ℤ))) •
          vertex data d pin h h' (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _))
            (i+p) (j+q) (n+(p+q:ℕ)) (pairedDegree hij p q) x y) := by
  rw [factor_at _ _ _ _ (virtual_factor data d pin h h')]
  have hc := component_flags data d pin h h' σ τ i j n hij x y
  dsimp only [relV] at hc ⊢
  rw [hc]
  rw [Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold landing
  rw [← place_smul]
  simp only [smul_smul]
  rw [sign_shuffle]
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
