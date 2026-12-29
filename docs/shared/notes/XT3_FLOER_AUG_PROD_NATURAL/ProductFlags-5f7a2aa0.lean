import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Component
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
/- Evaluation under the integral sign, as in Prod.SStar.Main. -/
private theorem zsmul_hom_apply
    {C D : HA.ComplexOf R} (z : ℤ) (f : C ⟶ D) (n : ℤ) (x : C.X n) :
    (((z • f).f n).hom x) = z • ((f.f n).hom x) := by
  have h1 : (z • f).f n = z • f.f n :=
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n).map_zsmul
  rw [h1]; clear h1
  induction z using Int.induction_on with
  | hz => simp
  | hp k hk =>
    rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, ModuleCat.hom_add, LinearMap.add_apply, hk]
  | hn k hk =>
    rw [sub_zsmul, one_zsmul, sub_zsmul, one_zsmul,
      ModuleCat.hom_add, ModuleCat.hom_neg, LinearMap.add_apply, LinearMap.neg_apply, hk]

theorem shifted_apply {B C U : HA.ComplexOf R} (a b c : ℤ) (hc : a+b = -1+c)
    (f : HA.tensorCx B C ⟶ U) (i j n : ℤ) (h : i+j=n)
    (x : B.X (i-a)) (y : C.X (j-b)) :
    ((shiftTensor a b B C ≫ shiftMap f (a+b) ≫ shiftCast (-1) c (a+b) hc U).f n).hom
        (HA.tensorIn (shiftCx a B) (shiftCx b C) n i j h (x ⊗ₜ[R] y)) =
      HA.shiftSign R (a * (j-b)) •
        (U.XIsoOfEq (show n-(a+b)=n-(-1)-c by omega)).hom.hom
        ((f.f (n-(a+b))).hom
          (HA.tensorIn B C (n-(a+b)) (i-a) (j-b) (by omega) (x ⊗ₜ[R] y))) := by
  change (U.XIsoOfEq (show n-(a+b)=n-(-1)-c by omega)).hom.hom
    ((f.f (n-(a+b))).hom (shiftTensorAux a b B C n
      (HA.tensorIn (shiftCx a B) (shiftCx b C) n i j h (x ⊗ₜ[R] y)))) = _
  rw [shiftTensorAux_in,map_smul,map_smul]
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
  have heq : prodVirtual pin h h' =
      (pin.sign h h' : ℤ) • (exterior data d pin h h' ≫ enlargement data d pin h h') := by
    unfold prodVirtual prodComponent exterior fullArrow
    rw [Category.assoc]
    rfl
  rw [heq,zsmul_hom_apply,← Int.cast_smul_eq_zsmul R]
  change HA.shiftSign R ((a.codim:ℤ)*(j-a'.codim)) • ((prodSignValue X.vdim a'.codim:ℤ):R) •
    ((enlargement data d pin h h').f _).hom (((exterior data d pin h h').f _).hom _) = _
  rw [component_flags data d pin h h' σ τ (i-a.codim) (j-a'.codim) (n-((a.codim:ℤ)+a'.codim))
    (by omega) x y,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold landing coeff
  rw [← place_smul]
  simp only [smul_smul]
  congr 1
  ring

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
  exact (shifted_apply (B := relV data X h) (C := relV data Y h')
    (U := relV data T (prodStratum_mono D.X d h h')) _ _ _ hc (prodVirtual pin h h') i j n hij
    (insertFlag data X h σ (i-a.codim) x) (insertFlag data Y h' τ (j-a'.codim) y)).trans
    (unshifted_flags data d pin h h' σ τ i j n _ hij (by omega) x y)
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
