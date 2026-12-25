import ImplicitAtlas.Impl.Full.MC.MorseSingularComparison.Model
import Mathlib.RingTheory.Localization.BaseChange

/-! Pardon (10.7.5): rationalising integral singular homology is a localisation. -/

open CategoryTheory AlgebraicTopology Opposite
open scoped TensorProduct Simplicial
noncomputable section
namespace ImplicitAtlas.Impl.Full.MC.RationalCoefficients
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

variable (Y : Type) [TopologicalSpace Y]

abbrev CZ : ChainComplex (ModuleCat.{0} ℤ) ℕ := (HA.singularFunctor ℤ).obj (TopCat.of Y)
abbrev CQ : ChainComplex (ModuleCat.{0} ℚ) ℕ := (HA.singularFunctor ℚ).obj (TopCat.of Y)

abbrev Sx (n : ℕ) : Type := (TopCat.toSSet.obj (TopCat.of Y)).obj (op (SimplexCategory.mk n))

def iota0 (A : Type) : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℚ) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℤ ℚ)

def iota (n : ℕ) : (CZ Y).X n →+ (CQ Y).X n := (iota0 (Sx Y n)).toAddMonoidHom

theorem iota_injective (n : ℕ) : Function.Injective (iota Y n) := by
  change Function.Injective (Finsupp.mapRange (algebraMap ℤ ℚ) (map_zero _) :
    (Sx Y n →₀ ℤ) → (Sx Y n →₀ ℚ))
  exact Finsupp.mapRange_injective _ _ Int.cast_injective

theorem iota0_mapDomain {A B : Type} (g : A → B) (x : A →₀ ℤ) :
    iota0 B (Finsupp.mapDomain g x) = Finsupp.mapDomain g (iota0 A x) :=
  (Finsupp.mapDomain_mapRange g x (algebraMap ℤ ℚ) (map_zero _) (map_add _)).symm

theorem iota_d_succ (n : ℕ) (x : (CZ Y).X (n+1)) :
    iota Y n ((CZ Y).d (n+1) n x) = (CQ Y).d (n+1) n (iota Y (n+1) x) := by
  have hZ : (CZ Y).d (n+1) n = ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
      (((SimplicialObject.whiskering _ _).obj (ModuleCat.free ℤ)).obj
        (TopCat.toSSet.obj (TopCat.of Y))).δ i :=
    AlternatingFaceMapComplex.obj_d_eq _ n
  have hQ : (CQ Y).d (n+1) n = ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
      (((SimplicialObject.whiskering _ _).obj (ModuleCat.free ℚ)).obj
        (TopCat.toSSet.obj (TopCat.of Y))).δ i :=
    AlternatingFaceMapComplex.obj_d_eq _ n
  rw [hZ, hQ]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> rw [h]
  · simp only [one_smul]
    exact iota0_mapDomain _ x
  · simp only [neg_smul, one_smul, ModuleCat.hom_neg, LinearMap.neg_apply, map_neg]
    exact congrArg _ (iota0_mapDomain _ x)

theorem iota_d (i j : ℕ) (x : (CZ Y).X i) :
    iota Y j ((CZ Y).d i j x) = (CQ Y).d i j (iota Y i x) := by
  by_cases h : j + 1 = i
  · subst h
    exact iota_d_succ Y j x
  · rw [(CZ Y).shape i j h, (CQ Y).shape i j h]
    exact map_zero (iota Y j)

theorem exists_int0 {A : Type} (x : A →₀ ℚ) :
    ∃ (m : ℤ) (c : A →₀ ℤ), m ≠ 0 ∧ iota0 A c = m • x := by
  induction x using Finsupp.induction_linear with
  | h0 => exact ⟨1, 0, one_ne_zero, by rw [map_zero, smul_zero]⟩
  | hadd f g hf hg =>
    obtain ⟨m, c, hm, hc⟩ := hf
    obtain ⟨m', c', hm', hc'⟩ := hg
    refine ⟨m * m', m' • c + m • c', mul_ne_zero hm hm', ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hc, hc', smul_add, smul_smul, smul_smul, mul_comm m' m]
  | hsingle a q =>
    refine ⟨q.den, Finsupp.single a q.num, Int.natCast_ne_zero.mpr q.den_nz, ?_⟩
    change Finsupp.mapRange (algebraMap ℤ ℚ) (map_zero _) (Finsupp.single a q.num) = _
    rw [Finsupp.mapRange_single, Finsupp.smul_single]
    congr 1
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]
    rfl

theorem exists_int (n : ℕ) (x : (CQ Y).X n) :
    ∃ (m : ℤ) (c : (CZ Y).X n), m ≠ 0 ∧ iota Y n c = m • x :=
  exists_int0 (A := Sx Y n) x

/-! ### Elementwise description of homology of module complexes -/

section Homology

variable {R : Type} [CommRing R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ)

theorem pi_surjective : Function.Surjective (K.homologyπ k) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

theorem iC_injective : Function.Injective (K.iCycles k) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

theorem exists_cycle (x : K.X k) (hx : K.d k ((ComplexShape.down ℕ).next k) x = 0) :
    ∃ z : K.cycles k, K.iCycles k z = x := by
  have h := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (K.iCycles k) (K.d k ((ComplexShape.down ℕ).next k)) (K.iCycles_d _ _))
    (K.cyclesIsKernel k _ rfl)
  exact (ShortComplex.moduleCat_exact_iff _).mp h x hx

theorem d_iC (z : K.cycles k) : K.d k ((ComplexShape.down ℕ).next k) (K.iCycles k z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d k ((ComplexShape.down ℕ).next k)) z

theorem pi_eq_zero_iff (z : K.cycles k) :
    K.homologyπ k z = 0 ↔ ∃ b : K.X (k+1), K.toCycles (k+1) k b = z := by
  constructor
  · intro hz
    have h := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (K.toCycles (k+1) k) (K.homologyπ k) (K.toCycles_comp_homologyπ _ _))
      (K.homologyIsCokernel (k+1) k (by simp))
    exact (ShortComplex.moduleCat_exact_iff _).mp h z hz
  · rintro ⟨b, rfl⟩
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (k+1) k) b

theorem iC_toCycles (b : K.X (k+1)) :
    K.iCycles k (K.toCycles (k+1) k b) = K.d (k+1) k b :=
  ConcreteCategory.congr_hom (K.toCycles_i (k+1) k) b

end Homology

/-! ### The comparison map -/

variable (k : ℕ)

theorem zc_exists (z : (CZ Y).cycles k) :
    ∃ w : (CQ Y).cycles k, (CQ Y).iCycles k w = iota Y k ((CZ Y).iCycles k z) := by
  apply exists_cycle
  rw [← iota_d, d_iC, map_zero]

def zc (z : (CZ Y).cycles k) : (CQ Y).cycles k := (zc_exists Y k z).choose

theorem iC_zc (z : (CZ Y).cycles k) :
    (CQ Y).iCycles k (zc Y k z) = iota Y k ((CZ Y).iCycles k z) :=
  (zc_exists Y k z).choose_spec

def piA : (CZ Y).cycles k →+ (CZ Y).homology k :=
  AddMonoidHom.mk' (fun z => (CZ Y).homologyπ k z) (fun a b => map_add _ a b)

def gAdd : (CZ Y).cycles k →+ (CQ Y).homology k :=
  AddMonoidHom.mk' (fun z => (CQ Y).homologyπ k (zc Y k z)) (fun a b => by
    have e : zc Y k (a + b) = zc Y k a + zc Y k b := by
      apply iC_injective
      rw [map_add, iC_zc, iC_zc, iC_zc, map_add, map_add]
    change (CQ Y).homologyπ k (zc Y k (a + b)) =
      (CQ Y).homologyπ k (zc Y k a) + (CQ Y).homologyπ k (zc Y k b)
    rw [e, map_add])

theorem gAdd_ker : (piA Y k).ker ≤ (gAdd Y k).ker := by
  intro z hz
  obtain ⟨b, rfl⟩ := (pi_eq_zero_iff (CZ Y) k z).mp hz
  change (CQ Y).homologyπ k (zc Y k _) = 0
  refine (pi_eq_zero_iff (CQ Y) k _).mpr ⟨iota Y (k+1) b, ?_⟩
  apply iC_injective
  rw [iC_toCycles, iC_zc, iC_toCycles, iota_d]

def fAdd : (CZ Y).homology k →+ (CQ Y).homology k :=
  (piA Y k).liftOfSurjective (pi_surjective (CZ Y) k)
    ⟨gAdd Y k, gAdd_ker Y k⟩

theorem fAdd_pi (z : (CZ Y).cycles k) :
    fAdd Y k ((CZ Y).homologyπ k z) = (CQ Y).homologyπ k (zc Y k z) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨gAdd Y k, gAdd_ker Y k⟩ z

def fLin : ↥((integralSingularH k).obj (TopCat.of Y)) →ₗ[ℤ] ↥(VFC.HQ k Y) where
  toFun x := fAdd Y k x
  map_add' x y := map_add (fAdd Y k) x y
  map_smul' n x := by
    exact (congrArg (fAdd Y k) (int_smul_eq_zsmul _ n x)).trans
      ((map_zsmul (fAdd Y k) n x).trans (int_smul_eq_zsmul _ n _).symm)

theorem isLocalized : IsLocalizedModule (nonZeroDivisors ℤ) (fLin Y k) := by
  constructor
  · rintro ⟨m, hm⟩
    have hm0 : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hm)
    rw [Module.End_isUnit_iff]
    have e : ∀ y : ↥(VFC.HQ k Y),
        (algebraMap ℤ (Module.End ℤ ↥(VFC.HQ k Y)) m) y = (m : ℚ) • y := by
      intro y
      rw [Module.algebraMap_end_apply, Int.cast_smul_eq_zsmul]
    refine ⟨fun a b h => ?_, fun y => ⟨(m : ℚ)⁻¹ • y, ?_⟩⟩
    · rw [e, e] at h
      exact smul_right_injective _ hm0 h
    · rw [e, smul_smul, mul_inv_cancel₀ hm0, one_smul]
  · intro y
    obtain ⟨w, rfl⟩ := pi_surjective (CQ Y) k y
    obtain ⟨m, c, hm, hc⟩ := exists_int Y k ((CQ Y).iCycles k w)
    have hdc : (CZ Y).d k ((ComplexShape.down ℕ).next k) c = 0 := by
      apply iota_injective Y
      rw [iota_d, hc, map_zsmul, d_iC, smul_zero, map_zero]
    obtain ⟨z, hz⟩ := exists_cycle (CZ Y) k c hdc
    have ez : zc Y k z = m • w := by
      apply iC_injective
      rw [iC_zc, hz, hc, map_zsmul]
    refine ⟨((CZ Y).homologyπ k z, ⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩), ?_⟩
    change m • (CQ Y).homologyπ k w = fAdd Y k ((CZ Y).homologyπ k z)
    rw [fAdd_pi, ez, map_zsmul]
  · intro x₁ x₂ h
    have h0 : fAdd Y k (x₁ - x₂) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    obtain ⟨z, hz⟩ := pi_surjective (CZ Y) k (x₁ - x₂)
    rw [← hz, fAdd_pi] at h0
    obtain ⟨b, hb⟩ := (pi_eq_zero_iff (CQ Y) k _).mp h0
    obtain ⟨m, b', hm, hb'⟩ := exists_int Y (k+1) b
    have e1 : (CZ Y).d (k+1) k b' = m • (CZ Y).iCycles k z := by
      apply iota_injective Y
      rw [iota_d, hb', map_zsmul, map_zsmul, ← iC_toCycles, hb, iC_zc]
    have e2 : (CZ Y).toCycles (k+1) k b' = m • z := by
      apply iC_injective
      rw [iC_toCycles, e1, map_zsmul]
    have e3 : piA Y k (m • z) = 0 := (pi_eq_zero_iff (CZ Y) k _).mpr ⟨b', e2⟩
    have hz' : piA Y k z = x₁ - x₂ := hz
    rw [map_zsmul, hz', zsmul_sub, sub_eq_zero] at e3
    refine ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩, ?_⟩
    exact (int_smul_eq_zsmul _ m x₁).trans (e3.trans (int_smul_eq_zsmul _ m x₂).symm)

def eY : (ℚ ⊗[ℤ] ↥((integralSingularH k).obj (TopCat.of Y))) ≃ₗ[ℚ] ↥(VFC.HQ k Y) :=
  letI := isLocalized Y k
  (IsLocalizedModule.isBaseChange (nonZeroDivisors ℤ) ℚ (fLin Y k)).equiv

theorem eY_one (z : ↥((integralSingularH k).obj (TopCat.of Y))) :
    eY Y k ((1 : ℚ) ⊗ₜ[ℤ] z) = fAdd Y k z := by
  letI := isLocalized Y k
  refine (IsBaseChange.equiv_tmul
    (IsLocalizedModule.isBaseChange (nonZeroDivisors ℤ) ℚ (fLin Y k)) 1 z).trans ?_
  rw [one_smul]
  rfl

theorem fAdd_natural {Z : Type} [TopologicalSpace Z] (f : C(Y, Z))
    (x : (CZ Y).homology k) :
    fAdd Z k (HomologicalComplex.homologyMap
        ((HA.singularFunctor ℤ).map (X := TopCat.of Y) (Y := TopCat.of Z) f) k x) =
      HomologicalComplex.homologyMap
        ((HA.singularFunctor ℚ).map (X := TopCat.of Y) (Y := TopCat.of Z) f) k (fAdd Y k x) := by
  obtain ⟨z, rfl⟩ := pi_surjective (CZ Y) k x
  let φ : CZ Y ⟶ CZ Z := (HA.singularFunctor ℤ).map (X := TopCat.of Y) (Y := TopCat.of Z) f
  let ψ : CQ Y ⟶ CQ Z := (HA.singularFunctor ℚ).map (X := TopCat.of Y) (Y := TopCat.of Z) f
  have n1 : HomologicalComplex.homologyMap φ k ((CZ Y).homologyπ k z) =
      (CZ Z).homologyπ k (HomologicalComplex.cyclesMap φ k z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ k) z
  have n2 : HomologicalComplex.homologyMap ψ k ((CQ Y).homologyπ k (zc Y k z)) =
      (CQ Z).homologyπ k (HomologicalComplex.cyclesMap ψ k (zc Y k z)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ k) (zc Y k z)
  have n3 : zc Z k (HomologicalComplex.cyclesMap φ k z) =
      HomologicalComplex.cyclesMap ψ k (zc Y k z) := by
    apply iC_injective
    have c1 : (CZ Z).iCycles k (HomologicalComplex.cyclesMap φ k z) =
        φ.f k ((CZ Y).iCycles k z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ k) z
    have c2 : (CQ Z).iCycles k (HomologicalComplex.cyclesMap ψ k (zc Y k z)) =
        ψ.f k ((CQ Y).iCycles k (zc Y k z)) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ψ k) (zc Y k z)
    rw [iC_zc, c1, c2, iC_zc]
    exact iota0_mapDomain _ ((CZ Y).iCycles k z)
  change fAdd Z k (HomologicalComplex.homologyMap φ k ((CZ Y).homologyπ k z)) =
    HomologicalComplex.homologyMap ψ k (fAdd Y k ((CZ Y).homologyπ k z))
  rw [n1, fAdd_pi, fAdd_pi, n2, n3]

theorem proved : Comparison.Rationalization := by
  intro k
  refine ⟨fun Y => eY Y k, ?_⟩
  intro Y Z _ _ f z
  rw [eY_one, eY_one]
  exact fAdd_natural Y k f z

end ImplicitAtlas.Impl.Full.MC.RationalCoefficients
end
