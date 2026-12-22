import Mathlib
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.VA.WeightedIntervals

/-! Actual change of coefficients on relative singular chains and on group-order
weights (Pardon v6, end of Definition 4.2.7). -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA

variable (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]

section Chains

/-- Singular `n`-simplices of `Y`: the basis of the absolute chains. -/
abbrev SingularIndex (Y : Type) [TopologicalSpace Y] (n : ℕ) : Type :=
  (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op (SimplexCategory.mk n))

variable {Y : Type} [TopologicalSpace Y] (B : Set Y)

/-- The simplices of the subspace, viewed as simplices of the space. -/
def subIndexMap (n : ℕ) : SingularIndex ↥B n → SingularIndex Y n :=
  (TopCat.toSSet.map (X := TopCat.of ↥B) (Y := TopCat.of Y)
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, Y))).app (Opposite.op (SimplexCategory.mk n))

theorem subspaceChain_apply (n : ℕ) (x : SingularIndex ↥B n →₀ R) :
    ((HA.subspaceChain R B).f n).hom x =
      (Finsupp.mapDomain (subIndexMap B n) x : SingularIndex Y n →₀ R) := rfl

theorem pairProj_surjective (n : ℕ) :
    Function.Surjective ((HA.singularPairProj R B).f n).hom := by
  have : Epi ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n).map
      (HA.singularPairProj R B)) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).mp this

theorem ker_pairProj (n : ℕ) :
    LinearMap.ker ((HA.singularPairProj R B).f n).hom =
      LinearMap.range ((HA.subspaceChain R B).f n).hom := by
  let G := HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n
  have w : G.map (HA.subspaceChain R B) ≫ G.map (cokernel.π (HA.subspaceChain R B)) = 0 := by
    rw [← G.map_comp, cokernel.condition, Functor.map_zero]
  have ex : (ShortComplex.mk _ _ w).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      (isColimitOfHasCokernelOfPreservesColimit G (HA.subspaceChain R B))
  exact ex.moduleCat_range_eq_ker.symm

/-- Apply the coefficient homomorphism to every coefficient of a finite chain. -/
def finsuppCoeff (I : Type) : (I →₀ R) →+ (I →₀ T) :=
  Finsupp.mapRange.addMonoidHom (algebraMap R T).toAddMonoidHom

theorem finsuppCoeff_single (I : Type) (i : I) (r : R) :
    finsuppCoeff R T I (Finsupp.single i r) = Finsupp.single i (algebraMap R T r) :=
  Finsupp.mapRange_single (hf := map_zero (algebraMap R T))

theorem finsuppCoeff_smul (I : Type) (r : R) (x : I →₀ R) :
    finsuppCoeff R T I (r • x) = algebraMap R T r • finsuppCoeff R T I x := by
  ext i
  change algebraMap R T (r * x i) = algebraMap R T r * algebraMap R T (x i)
  exact map_mul _ _ _

theorem finsuppCoeff_mapDomain {I J : Type} (f : I → J) (x : I →₀ R) :
    Finsupp.mapDomain f (finsuppCoeff R T I x) = finsuppCoeff R T J (Finsupp.mapDomain f x) :=
  Finsupp.mapDomain_mapRange f x (algebraMap R T) (map_zero _) (map_add _)

/-- Coefficient change on absolute singular chains. -/
def absCoeff (n : ℕ) : ((HA.singularFunctor R).obj (TopCat.of Y)).X n →+
    ((HA.singularFunctor T).obj (TopCat.of Y)).X n :=
  finsuppCoeff R T (SingularIndex Y n)

theorem absCoeff_mem_range (n : ℕ) (x : ((HA.singularFunctor R).obj (TopCat.of Y)).X n)
    (hx : x ∈ LinearMap.range ((HA.subspaceChain R B).f n).hom) :
    absCoeff R T n x ∈ LinearMap.range ((HA.subspaceChain T B).f n).hom := by
  obtain ⟨y, hy⟩ := hx
  subst hy
  exact ⟨finsuppCoeff R T (SingularIndex ↥B n) y,
    finsuppCoeff_mapDomain R T (subIndexMap B n) y⟩

/-- Coefficient change on relative chains through an arbitrary lift. -/
def relCoeffFun (n : ℕ) (c : (HA.singularPair R B).X n) : (HA.singularPair T B).X n :=
  ((HA.singularPairProj T B).f n).hom
    (absCoeff R T n (Function.surjInv (pairProj_surjective R B n) c))

theorem relCoeffFun_proj (n : ℕ) (x : ((HA.singularFunctor R).obj (TopCat.of Y)).X n) :
    relCoeffFun R T B n (((HA.singularPairProj R B).f n).hom x) =
      ((HA.singularPairProj T B).f n).hom (absCoeff R T n x) := by
  unfold relCoeffFun
  have hy := Function.surjInv_eq (pairProj_surjective R B n)
    (((HA.singularPairProj R B).f n).hom x)
  generalize Function.surjInv (pairProj_surjective R B n)
    (((HA.singularPairProj R B).f n).hom x) = y at hy ⊢
  have hk : y - x ∈ LinearMap.ker ((HA.singularPairProj R B).f n).hom := by
    rw [LinearMap.mem_ker, map_sub, hy, sub_self]
  rw [ker_pairProj] at hk
  have h2 := absCoeff_mem_range R T B n _ hk
  rw [← ker_pairProj, LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at h2
  exact h2

/-- The actual coefficient change on relative singular chains: on representatives it
applies `R → T` to every coefficient. -/
def relCoeff (n : ℕ) : (HA.singularPair R B).X n →+ (HA.singularPair T B).X n where
  toFun := relCoeffFun R T B n
  map_zero' := by
    have h := relCoeffFun_proj R T B n 0
    rwa [map_zero, map_zero, map_zero] at h
  map_add' c c' := by
    obtain ⟨x, rfl⟩ := pairProj_surjective R B n c
    obtain ⟨x', rfl⟩ := pairProj_surjective R B n c'
    have key : ∀ y : ((HA.singularFunctor R).obj (TopCat.of Y)).X n,
        relCoeffFun R T B n (((HA.singularPairProj R B).f n).hom y) =
          ((HA.singularPairProj T B).f n).hom (absCoeff R T n y) := relCoeffFun_proj R T B n
    have hsum : relCoeffFun R T B n
          (((HA.singularPairProj R B).f n).hom x + ((HA.singularPairProj R B).f n).hom x') =
        relCoeffFun R T B n (((HA.singularPairProj R B).f n).hom x) +
          relCoeffFun R T B n (((HA.singularPairProj R B).f n).hom x') := by
      refine (congrArg (relCoeffFun R T B n)
        (map_add ((HA.singularPairProj R B).f n).hom x x').symm).trans ?_
      refine (key (x + x')).trans ?_
      rw [key x, key x', map_add, map_add]
    exact hsum

theorem relCoeff_proj (n : ℕ) (x : ((HA.singularFunctor R).obj (TopCat.of Y)).X n) :
    relCoeff R T B n (((HA.singularPairProj R B).f n).hom x) =
      ((HA.singularPairProj T B).f n).hom (absCoeff R T n x) :=
  relCoeffFun_proj R T B n x

theorem relCoeff_smul (n : ℕ) (r : R) (c : (HA.singularPair R B).X n) :
    relCoeff R T B n (r • c) = algebraMap R T r • relCoeff R T B n c := by
  obtain ⟨x, rfl⟩ := pairProj_surjective R B n c
  have h : absCoeff R T n (r • x) = algebraMap R T r • absCoeff R T n x :=
    finsuppCoeff_smul R T (SingularIndex Y n) r x
  rw [← map_smul, relCoeff_proj, relCoeff_proj, h, map_smul]

/-- The relative chain represented by one singular simplex. -/
def relGen (n : ℕ) (σ : SingularIndex Y n) (r : R) : (HA.singularPair R B).X n :=
  ((HA.singularPairProj R B).f n).hom (Finsupp.single σ r : SingularIndex Y n →₀ R)

theorem relCoeff_gen (n : ℕ) (σ : SingularIndex Y n) (r : R) :
    relCoeff R T B n (relGen R B n σ r) = relGen T B n σ (algebraMap R T r) := by
  refine (relCoeff_proj R T B n _).trans ?_
  exact congrArg (((HA.singularPairProj T B).f n).hom)
    (finsuppCoeff_single R T (SingularIndex Y n) σ r)

end Chains

section Tensor

variable {M : Type} [AddCommGroup M] [Module R M] {N : Type} [AddCommGroup N] [Module T N]
  {L : Type} [AddCommGroup L] [Module R L] {L' : Type} [AddCommGroup L'] [Module T L']

/-- Tensor product of two coefficient changes: `m ⊗ φ ↦ a m ⊗ b φ`. -/
def tensorCoeff (a : M →+ N) (ha : ∀ (r : R) m, a (r • m) = algebraMap R T r • a m)
    (b : L →+ L') (hb : ∀ (r : R) φ, b (r • φ) = algebraMap R T r • b φ) :
    M ⊗[R] L →+ N ⊗[T] L' :=
  TensorProduct.liftAddHom
    { toFun := fun m =>
        { toFun := fun φ => a m ⊗ₜ[T] b φ
          map_zero' := by
            show a m ⊗ₜ[T] b 0 = 0
            rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun x y => by
            show a m ⊗ₜ[T] b (x + y) = a m ⊗ₜ[T] b x + a m ⊗ₜ[T] b y
            rw [map_add, TensorProduct.tmul_add] }
      map_zero' := by
        ext φ
        change a 0 ⊗ₜ[T] b φ = 0
        rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun x y => by
        ext φ
        change a (x + y) ⊗ₜ[T] b φ = a x ⊗ₜ[T] b φ + a y ⊗ₜ[T] b φ
        rw [map_add, TensorProduct.add_tmul] }
    (fun r m φ => by
      change a (r • m) ⊗ₜ[T] b φ = a m ⊗ₜ[T] b (r • φ)
      rw [ha, hb, TensorProduct.smul_tmul])

theorem tensorCoeff_tmul (a : M →+ N) (ha : ∀ (r : R) m, a (r • m) = algebraMap R T r • a m)
    (b : L →+ L') (hb : ∀ (r : R) φ, b (r • φ) = algebraMap R T r • b φ) (m : M) (φ : L) :
    tensorCoeff R T a ha b hb (m ⊗ₜ[R] φ) = a m ⊗ₜ[T] b φ := rfl

end Tensor

section Weights

variable {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι) (h : GA.UnitsAt L R)

include h in
omit [DecidableEq ι] in
/-- The group orders stay invertible after any coefficient homomorphism. -/
theorem unitsAt_map : GA.UnitsAt L T := fun a => by
  have k := (h a).map (algebraMap R T)
  rwa [map_natCast] at k

/-- Naturality of the normalization of (4.2.9) and (4.2.10). -/
theorem transitionWeight_map (J J' : Finset ι) :
    algebraMap R T (transitionWeight L R h J J') =
      transitionWeight L T (unitsAt_map R T L h) J J' := by
  have h1 := congrArg (algebraMap R T) (transitionWeight_spec L R h J J')
  rw [map_mul, map_natCast, map_one] at h1
  have h2 := transitionWeight_spec L T (unitsAt_map R T L h) J J'
  exact (gamma_card_unit L T (unitsAt_map R T L h) (J \ J')).mul_right_cancel (h1.trans h2.symm)

end Weights

end ImplicitAtlas.Full.VA
end
