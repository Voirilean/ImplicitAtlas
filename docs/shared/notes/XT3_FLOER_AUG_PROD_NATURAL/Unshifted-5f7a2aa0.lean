import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Component
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Factor
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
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

theorem unshifted_flags (i j n k : ℤ) (hij : i+j=n) (hk : n-((a.codim:ℤ)+a'.codim)=k)
    (x : (partialCx R (closedA data X h) (σ 0) (σ (Fin.last p))).X (i-a.codim+p))
    (y : (partialCx R (closedA data Y h') (τ 0) (τ (Fin.last q))).X (j-a'.codim+q)) :
    HA.shiftSign R ((a.codim:ℤ)*(j-a'.codim)) •
      ((relV data T (prodStratum_mono D.X d h h')).XIsoOfEq hk).hom.hom
        (((prodVirtual pin h h').f (n-((a.codim:ℤ)+a'.codim))).hom
          (HA.tensorIn (relV data X h) (relV data Y h') (n-((a.codim:ℤ)+a'.codim)) (i-a.codim) (j-a'.codim) (by omega)
            (insertFlag data X h σ (i-a.codim) x ⊗ₜ[R] insertFlag data Y h' τ (j-a'.codim) y))) =
    ∑ π : HA.LatticePath p q,
      (-1:R)^π.invCount • landing data d pin h h' σ τ π k
        (coeff R X.vdim a.codim a'.codim i j q •
          vertex data d pin h h' (σ.monotone (Fin.zero_le _)) (τ.monotone (Fin.zero_le _))
            (i-a.codim+p) (j-a'.codim+q) (k+(p+q:ℕ)) (by omega) x y) := by
  subst k
  rw [virtual_factor data d pin h h',zsmul_hom_apply,← Int.cast_smul_eq_zsmul R]
  change HA.shiftSign R ((a.codim:ℤ)*(j-a'.codim)) • ((prodSignValue X.vdim a'.codim:ℤ):R) •
    ((enlargement data d pin h h').f _).hom (((exterior data d pin h h').f _).hom _) = _
  rw [component_flags data d pin h h' σ τ (i-a.codim) (j-a'.codim) (n-((a.codim:ℤ)+a'.codim))
    (by omega) x y,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold landing coeff
  rw [← place_smul]
  simp only [smul_smul]
  rw [sign_shuffle]

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
