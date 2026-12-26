import ImplicitAtlas.Specs.Full.VA.VirtualBaseChangeParts

/-! Algebra for the base change of Definition 4.2.7: relative singular chains and
invariants of finite groups of invertible order commute with `T ⊗[R] -`. -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]

/-! ## Extending a semilinear map -/

section SemiLift
variable {M : Type} [AddCommGroup M] [Module R M] {N : Type} [AddCommGroup N] [Module T N]

/-- The `T`-linear map `t ⊗ m ↦ t • a m` attached to an `algebraMap`-semilinear `a`. -/
def semiLift (a : M →+ N) (ha : ∀ (r : R) m, a (r • m) = algebraMap R T r • a m) :
    T ⊗[R] M →ₗ[T] N where
  toFun := TensorProduct.liftAddHom
    { toFun := fun t =>
        { toFun := fun m => t • a m
          map_zero' := by
            show t • a 0 = 0
            rw [map_zero, smul_zero]
          map_add' := fun x y => by
            show t • a (x + y) = t • a x + t • a y
            rw [map_add, smul_add] }
      map_zero' := by
        ext m
        exact zero_smul T (a m)
      map_add' := fun x y => by
        ext m
        exact add_smul x y (a m) }
    (fun r t m => by
      show (r • t) • a m = t • a (r • m)
      rw [ha, Algebra.smul_def, mul_comm, mul_smul])
  map_add' := fun x y => map_add _ x y
  map_smul' := fun s z => by
    simp only [RingHom.id_apply]
    induction z using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul t m =>
      show (s * t) • a m = s • (t • a m)
      exact mul_smul _ _ _
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, smul_add, hx, hy]

theorem semiLift_tmul (a : M →+ N) (ha : ∀ (r : R) m, a (r • m) = algebraMap R T r • a m)
    (t : T) (m : M) : semiLift R T a ha (t ⊗ₜ[R] m) = t • a m := rfl

end SemiLift

/-! ## Relative singular chains -/

section Relative
variable {Y : Type} [TopologicalSpace Y] (B : Set Y) (n : ℕ)

theorem relGen_sub (τ : SingularIndex ↥B n) :
    relGen R B n (subIndexMap B n τ) 1 = 0 := by
  have h : (Finsupp.single (subIndexMap B n τ) (1 : R) : SingularIndex Y n →₀ R) ∈
      LinearMap.range ((HA.subspaceChain R B).f n).hom := by
    refine ⟨(Finsupp.single τ (1 : R) : SingularIndex ↥B n →₀ R), ?_⟩
    exact (subspaceChain_apply R B n _).trans Finsupp.mapDomain_single
  rw [← ker_pairProj] at h
  exact h

theorem smul_relGen (σ : SingularIndex Y n) (r : R) :
    r • relGen R B n σ 1 = relGen R B n σ r := by
  unfold relGen
  rw [← map_smul]
  exact congrArg _ (Finsupp.smul_single_one σ r)

/-- The inverse on absolute chains. -/
def absBack : ((HA.singularFunctor T).obj (TopCat.of Y)).X n →ₗ[T]
    T ⊗[R] (HA.singularPair R B).X n :=
  Finsupp.linearCombination T (fun σ : SingularIndex Y n => (1 : T) ⊗ₜ[R] relGen R B n σ 1)

theorem absBack_single (σ : SingularIndex Y n) (t : T) :
    absBack R T B n (Finsupp.single σ t : SingularIndex Y n →₀ T) =
      t ⊗ₜ[R] relGen R B n σ 1 := by
  refine (Finsupp.linearCombination_single T t σ).trans ?_
  show (t * 1) ⊗ₜ[R] relGen R B n σ 1 = t ⊗ₜ[R] relGen R B n σ 1
  rw [mul_one]

theorem absBack_sub (x : SingularIndex ↥B n →₀ T) :
    absBack R T B n (Finsupp.mapDomain (subIndexMap B n) x : SingularIndex Y n →₀ T) = 0 := by
  refine (Finsupp.linearCombination_mapDomain T (subIndexMap B n) x).trans ?_
  have h : (fun σ : SingularIndex Y n => (1 : T) ⊗ₜ[R] relGen R B n σ 1) ∘
      subIndexMap B n = 0 := by
    funext τ
    show (1 : T) ⊗ₜ[R] relGen R B n (subIndexMap B n τ) 1 = 0
    rw [relGen_sub, TensorProduct.tmul_zero]
  rw [h, Finsupp.linearCombination_zero]
  rfl

theorem ker_le_absBack :
    LinearMap.ker ((HA.singularPairProj T B).f n).hom ≤ LinearMap.ker (absBack R T B n) := by
  intro x hx
  rw [ker_pairProj] at hx
  obtain ⟨y, hy⟩ := hx
  rw [LinearMap.mem_ker, ← hy]
  exact absBack_sub R T B n y

def relBack : (HA.singularPair T B).X n →ₗ[T] T ⊗[R] (HA.singularPair R B).X n :=
  (Submodule.liftQ _ (absBack R T B n) (ker_le_absBack R T B n)).comp
    (LinearMap.quotKerEquivOfSurjective _ (pairProj_surjective T B n)).symm.toLinearMap

theorem relBack_proj (x : ((HA.singularFunctor T).obj (TopCat.of Y)).X n) :
    relBack R T B n (((HA.singularPairProj T B).f n).hom x) = absBack R T B n x := by
  have h : (LinearMap.quotKerEquivOfSurjective _ (pairProj_surjective T B n)).symm
      (((HA.singularPairProj T B).f n).hom x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  unfold relBack
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

def relFwd : T ⊗[R] (HA.singularPair R B).X n →ₗ[T] (HA.singularPair T B).X n :=
  semiLift R T (relCoeff R T B n) (relCoeff_smul R T B n)

theorem relFwd_tmul (t : T) (c : (HA.singularPair R B).X n) :
    relFwd R T B n (t ⊗ₜ[R] c) = t • relCoeff R T B n c := rfl

theorem relFwd_absBack (x : SingularIndex Y n →₀ T) :
    relFwd R T B n (absBack R T B n x) = ((HA.singularPairProj T B).f n).hom x := by
  induction x using Finsupp.induction_linear with
  | h0 =>
    exact (congrArg (relFwd R T B n) (map_zero (absBack R T B n))).trans
      ((map_zero _).trans (map_zero ((HA.singularPairProj T B).f n).hom).symm)
  | hadd x y hx hy =>
    refine (congrArg (relFwd R T B n) (map_add (absBack R T B n) x y)).trans ?_
    refine (map_add _ _ _).trans ?_
    exact (congrArg₂ (fun a b => a + b) hx hy).trans
      (map_add ((HA.singularPairProj T B).f n).hom x y).symm
  | hsingle σ t =>
    rw [absBack_single, relFwd_tmul, relCoeff_gen, map_one]
    exact smul_relGen T B n σ t

theorem absBack_absCoeff (x : SingularIndex Y n →₀ R) :
    absBack R T B n (absCoeff R T n x) =
      (1 : T) ⊗ₜ[R] ((HA.singularPairProj R B).f n).hom x := by
  induction x using Finsupp.induction_linear with
  | h0 =>
    have h0 : absCoeff R T (Y := Y) n (0 : SingularIndex Y n →₀ R) = 0 := map_zero _
    rw [h0, map_zero]
    exact ((congrArg (fun c => (1 : T) ⊗ₜ[R] c)
      (map_zero ((HA.singularPairProj R B).f n).hom)).trans (TensorProduct.tmul_zero _ _)).symm
  | hadd x y hx hy =>
    have h0 : absCoeff R T (Y := Y) n (x + y : SingularIndex Y n →₀ R) =
        absCoeff R T n x + absCoeff R T n y := map_add _ _ _
    rw [h0, map_add, hx, hy, ← TensorProduct.tmul_add]
    exact congrArg (fun c => (1 : T) ⊗ₜ[R] c)
      (map_add ((HA.singularPairProj R B).f n).hom x y).symm
  | hsingle σ r =>
    have h0 : absCoeff R T (Y := Y) n (Finsupp.single σ r : SingularIndex Y n →₀ R) =
        (Finsupp.single σ (algebraMap R T r) : SingularIndex Y n →₀ T) :=
      finsuppCoeff_single R T _ σ r
    rw [h0, absBack_single, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      smul_relGen]
    rfl

/-- `T ⊗[R] Cₙ(Y, B; R) ≅ Cₙ(Y, B; T)`, `t ⊗ c ↦ t • c`. -/
def relEquiv : T ⊗[R] (HA.singularPair R B).X n ≃ₗ[T] (HA.singularPair T B).X n :=
  LinearEquiv.ofLinear (relFwd R T B n) (relBack R T B n)
    (by
      refine LinearMap.ext fun c => ?_
      obtain ⟨x, rfl⟩ := pairProj_surjective T B n c
      rw [LinearMap.comp_apply, relBack_proj, LinearMap.id_apply]
      exact relFwd_absBack R T B n x)
    (by
      refine TensorProduct.AlgebraTensorModule.ext fun t c => ?_
      obtain ⟨x, rfl⟩ := pairProj_surjective R B n c
      rw [LinearMap.comp_apply, relFwd_tmul, relCoeff_proj, map_smul, relBack_proj,
        LinearMap.id_apply]
      refine (congrArg (fun w => t • w) (absBack_absCoeff R T B n x)).trans ?_
      show (t * 1) ⊗ₜ[R] ((HA.singularPairProj R B).f n).hom x = _
      rw [mul_one])

theorem relEquiv_one (c : (HA.singularPair R B).X n) :
    relEquiv R T B n ((1 : T) ⊗ₜ[R] c) = relCoeff R T B n c := by
  change relFwd R T B n ((1 : T) ⊗ₜ[R] c) = _
  rw [relFwd_tmul, one_smul]

end Relative

/-! ## Invariants of a finite group whose order is a unit -/

section Invariants
variable {G : Type} [Group G] [Fintype G] {M : Type} [AddCommGroup M] [Module R M]
  {N : Type} [AddCommGroup N] [Module T N]
  (ρ : G →* Module.End R M) (h : IsUnit (Fintype.card G : R))
  (σ : G → Module.End T N) (e : T ⊗[R] M ≃ₗ[T] N)
  (he : ∀ (g : G) (m : M), σ g (e ((1 : T) ⊗ₜ[R] m)) = e ((1 : T) ⊗ₜ[R] ρ g m))
  (S : Submodule R M) (hS : ∀ x, x ∈ S ↔ ∀ g, ρ g x = x)
  (S' : Submodule T N) (hS' : ∀ y, y ∈ S' ↔ ∀ g, σ g y = y)

include he in
omit [Fintype G] in
theorem intertwine (g : G) (w : T ⊗[R] M) : σ g (e w) = e ((ρ g).baseChange T w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul t m =>
    have ht : t ⊗ₜ[R] m = t • ((1 : T) ⊗ₜ[R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, ht, map_smul, map_smul, he]
    have ht' : t ⊗ₜ[R] ρ g m = t • ((1 : T) ⊗ₜ[R] ρ g m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht', map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

def fixedFwd : T ⊗[R] ↥S →ₗ[T] ↥S' :=
  LinearMap.codRestrict S' (e.toLinearMap.comp (S.subtype.baseChange T)) (fun z => by
    rw [hS']
    intro g
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, intertwine R T ρ σ e he]
    congr 1
    have k : (ρ g).comp S.subtype = S.subtype := by
      ext x
      exact (hS x.1).mp x.2 g
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, k])

def retract : M →ₗ[R] ↥S :=
  LinearMap.codRestrict S (DR.averageProjector ρ h)
    (fun x => (hS _).mpr (DR.averageProjector_fixed ρ h x))

def fixedBwd : ↥S' →ₗ[T] T ⊗[R] ↥S :=
  ((retract R ρ h S hS).baseChange T).comp (e.symm.toLinearMap.comp S'.subtype)

include he in
/-- `T ⊗[R] M^G ≅ (T ⊗[R] M)^G`, transported along `e`. -/
def fixedEquiv : T ⊗[R] ↥S ≃ₗ[T] ↥S' :=
  LinearEquiv.ofLinear (fixedFwd R T ρ σ e he S hS S' hS') (fixedBwd R T ρ h e S hS S')
    (by
      refine LinearMap.ext fun y => Subtype.ext ?_
      have hy := (hS' y.1).mp y.2
      set w := e.symm y.1 with hw
      have hfix : ∀ g, DR.extendAction T ρ g w = w := by
        intro g
        apply e.injective
        change e ((ρ g).baseChange T w) = e w
        rw [← intertwine R T ρ σ e he, hw, e.apply_symm_apply]
        exact hy g
      have k : S.subtype.comp (retract R ρ h S hS) = DR.averageProjector ρ h := by
        ext x
        rfl
      change e (S.subtype.baseChange T ((retract R ρ h S hS).baseChange T w)) = y.1
      rw [← LinearMap.comp_apply (S.subtype.baseChange T), ← LinearMap.baseChange_comp, k,
        DR.averageProjector_baseChange,
        DR.averageProjector_of_fixed (DR.extendAction T ρ) (DR.orderUnit_map T h) w hfix,
        hw, e.apply_symm_apply])
    (by
      refine LinearMap.ext fun z => ?_
      have k : (retract R ρ h S hS).comp S.subtype = LinearMap.id := by
        ext x
        exact DR.averageProjector_of_fixed ρ h x.1 ((hS x.1).mp x.2)
      change (retract R ρ h S hS).baseChange T (e.symm (e (S.subtype.baseChange T z))) = z
      rw [e.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, k,
        LinearMap.baseChange_id, LinearMap.id_apply])

theorem fixedEquiv_one (x : ↥S) :
    (fixedEquiv R T ρ h σ e he S hS S' hS' ((1 : T) ⊗ₜ[R] x)).1 =
      e ((1 : T) ⊗ₜ[R] x.1) := rfl

end Invariants

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial
end
