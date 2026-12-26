import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.Algebra
import ImplicitAtlas.Impl.Full.GA.ScalarOrient.Basic

/-! Change of coefficients on the obstruction orientation line and on its dual,
and its compatibility with the group actions. -/
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_exists chg_unique chg_smul chg_hom good_obs)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]

theorem chg_add {Y : Type} [TopologicalSpace Y] (B : Set Y) (n : ℕ)
    (a a' : (HA.singularPair R B).homology n) (b b' : (HA.singularPair T B).homology n)
    (h : Chg R T B n a b) (h' : Chg R T B n a' b') : Chg R T B n (a + a') (b + b') := by
  obtain ⟨z, w, hz, hw, he⟩ := h
  obtain ⟨z', w', hz', hw', he'⟩ := h'
  refine ⟨z + z', w + w', ?_, ?_, ?_⟩
  · rw [map_add, hz, hz']
  · rw [map_add, hw, hw']
  · rw [map_add, map_add, map_add, he, he']

variable {ι : Type} (L : GA.Labels.{0,0} ι) (I : Finset ι)

def obsFun (v : GA.ObsLine L I R) : GA.ObsLine L I T :=
  Classical.choose (chg_exists R T ({0}ᶜ : Set (GA.E L I)) (GA.dimE L I) v)

theorem obsFun_chg (v : GA.ObsLine L I R) :
    Chg R T ({0}ᶜ : Set (GA.E L I)) (GA.dimE L I) v (obsFun R T L I v) :=
  Classical.choose_spec (chg_exists R T ({0}ᶜ : Set (GA.E L I)) (GA.dimE L I) v)

def obsHom : GA.ObsLine L I R →+ GA.ObsLine L I T :=
  AddMonoidHom.mk' (obsFun R T L I) (fun a b =>
    chg_unique R T _ _ _ _ _ (obsFun_chg R T L I (a + b))
      (chg_add R T _ _ _ _ _ _ (obsFun_chg R T L I a) (obsFun_chg R T L I b)))

theorem obsHom_chg (v : GA.ObsLine L I R) :
    Chg R T ({0}ᶜ : Set (GA.E L I)) (GA.dimE L I) v (obsHom R T L I v) :=
  obsFun_chg R T L I v

theorem obsHom_smul (r : R) (v : GA.ObsLine L I R) :
    obsHom R T L I (r • v) = algebraMap R T r • obsHom R T L I v :=
  chg_unique R T _ _ _ _ _ (obsHom_chg R T L I (r • v))
    (chg_smul R T _ _ _ _ (obsHom_chg R T L I v) r)

def genR : GA.ObsLine L I R := Classical.choose (good_obs R T L I)

def genT : GA.ObsLine L I T := Classical.choose (Classical.choose_spec (good_obs R T L I))

theorem gen_chg : Chg R T ({0}ᶜ : Set (GA.E L I)) (GA.dimE L I) (genR R T L I) (genT R T L I) :=
  (Classical.choose_spec (Classical.choose_spec (good_obs R T L I))).1

def lineR : R ≃ₗ[R] GA.ObsLine L I R :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (GA.ObsLine L I R) (genR R T L I))
    (Classical.choose_spec (Classical.choose_spec (good_obs R T L I))).2.1

def lineT : T ≃ₗ[T] GA.ObsLine L I T :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton T (GA.ObsLine L I T) (genT R T L I))
    (Classical.choose_spec (Classical.choose_spec (good_obs R T L I))).2.2

theorem lineR_apply (r : R) : lineR R T L I r = r • genR R T L I := rfl

theorem lineT_apply (t : T) : lineT R T L I t = t • genT R T L I := rfl

theorem lineR_symm_smul (v : GA.ObsLine L I R) :
    (lineR R T L I).symm v • genR R T L I = v :=
  (lineR R T L I).apply_symm_apply v

theorem lineT_symm_smul (v : GA.ObsLine L I T) :
    (lineT R T L I).symm v • genT R T L I = v :=
  (lineT R T L I).apply_symm_apply v

theorem lineR_symm_gen : (lineR R T L I).symm (genR R T L I) = 1 := by
  rw [LinearEquiv.symm_apply_eq, lineR_apply, one_smul]

theorem lineT_symm_gen : (lineT R T L I).symm (genT R T L I) = 1 := by
  rw [LinearEquiv.symm_apply_eq, lineT_apply, one_smul]

theorem obsHom_gen : obsHom R T L I (genR R T L I) = genT R T L I :=
  chg_unique R T _ _ _ _ _ (obsHom_chg R T L I _) (gen_chg R T L I)

def dualHom : Module.Dual R (GA.ObsLine L I R) →+ Module.Dual T (GA.ObsLine L I T) :=
  AddMonoidHom.mk'
    (fun φ => algebraMap R T (φ (genR R T L I)) •
      ((lineT R T L I).symm.toLinearMap : GA.ObsLine L I T →ₗ[T] T))
    (fun φ ψ => by
      show algebraMap R T ((φ + ψ) (genR R T L I)) • _ =
        algebraMap R T (φ (genR R T L I)) • _ + algebraMap R T (ψ (genR R T L I)) • _
      rw [LinearMap.add_apply, map_add, add_smul])

theorem dualHom_apply (φ : Module.Dual R (GA.ObsLine L I R)) (w : GA.ObsLine L I T) :
    dualHom R T L I φ w =
      algebraMap R T (φ (genR R T L I)) * (lineT R T L I).symm w := rfl

theorem dualHom_smul (r : R) (φ : Module.Dual R (GA.ObsLine L I R)) :
    dualHom R T L I (r • φ) = algebraMap R T r • dualHom R T L I φ := by
  apply LinearMap.ext
  intro w
  rw [LinearMap.smul_apply, dualHom_apply, dualHom_apply, LinearMap.smul_apply, smul_eq_mul,
    smul_eq_mul, map_mul, mul_assoc]

theorem dualHom_obs (φ : Module.Dual R (GA.ObsLine L I R)) (v : GA.ObsLine L I R) :
    dualHom R T L I φ (obsHom R T L I v) = algebraMap R T (φ v) := by
  obtain ⟨r, rfl⟩ : ∃ r : R, v = r • genR R T L I :=
    ⟨_, (lineR_symm_smul R T L I v).symm⟩
  rw [obsHom_smul, obsHom_gen, dualHom_apply, map_smul (lineT R T L I).symm,
    lineT_symm_gen, map_smul φ, smul_eq_mul, smul_eq_mul, mul_one, map_mul, mul_comm]

def orient : OrientationCoeff L I R T where
  obs := obsHom R T L I
  obs_smul := obsHom_smul R T L I
  obs_class z w h :=
    chg_unique R T _ _ _ _ _ (obsHom_chg R T L I _) ⟨z, w, rfl, rfl, h⟩
  dual := dualHom R T L I
  dual_smul := dualHom_smul R T L I
  dual_obs := dualHom_obs R T L I

def dualFwd : T ⊗[R] Module.Dual R (GA.ObsLine L I R) →ₗ[T]
    Module.Dual T (GA.ObsLine L I T) :=
  semiLift R T (dualHom R T L I) (dualHom_smul R T L I)

def dualBwd : Module.Dual T (GA.ObsLine L I T) →ₗ[T]
    T ⊗[R] Module.Dual R (GA.ObsLine L I R) where
  toFun ψ := ψ (genT R T L I) ⊗ₜ[R] (lineR R T L I).symm.toLinearMap
  map_add' ψ χ := by
    show (ψ + χ) (genT R T L I) ⊗ₜ[R] _ = ψ (genT R T L I) ⊗ₜ[R] _ + χ (genT R T L I) ⊗ₜ[R] _
    rw [LinearMap.add_apply, TensorProduct.add_tmul]
  map_smul' s ψ := by
    show (s • ψ) (genT R T L I) ⊗ₜ[R] (lineR R T L I).symm.toLinearMap =
      s • (ψ (genT R T L I) ⊗ₜ[R] (lineR R T L I).symm.toLinearMap)
    rw [LinearMap.smul_apply, TensorProduct.smul_tmul']

/-- `T ⊗[R] o_E^∨(R) ≅ o_E^∨(T)`. -/
def dualEquiv : T ⊗[R] Module.Dual R (GA.ObsLine L I R) ≃ₗ[T]
    Module.Dual T (GA.ObsLine L I T) :=
  LinearEquiv.ofLinear (dualFwd R T L I) (dualBwd R T L I)
    (by
      refine LinearMap.ext fun ψ => LinearMap.ext fun w => ?_
      change ψ (genT R T L I) * dualHom R T L I (lineR R T L I).symm.toLinearMap w = ψ w
      rw [dualHom_apply, LinearEquiv.coe_coe, lineR_symm_gen, map_one, one_mul, mul_comm,
        ← smul_eq_mul, ← map_smul ψ, lineT_symm_smul])
    (by
      refine TensorProduct.AlgebraTensorModule.ext fun t φ => ?_
      change (t * dualHom R T L I φ (genT R T L I)) ⊗ₜ[R] (lineR R T L I).symm.toLinearMap =
        t ⊗ₜ[R] φ
      have h : φ (genR R T L I) • (lineR R T L I).symm.toLinearMap = φ := by
        apply LinearMap.ext
        intro v
        rw [LinearMap.smul_apply, LinearEquiv.coe_coe, smul_eq_mul, mul_comm, ← smul_eq_mul,
          ← map_smul φ, lineR_symm_smul]
      rw [dualHom_apply, lineT_symm_gen, mul_one, mul_comm,
        ← Algebra.smul_def, TensorProduct.smul_tmul, h])

theorem dualEquiv_one (φ : Module.Dual R (GA.ObsLine L I R)) :
    dualEquiv R T L I ((1 : T) ⊗ₜ[R] φ) = dualHom R T L I φ := by
  change (1 : T) • dualHom R T L I φ = _
  exact one_smul T _

theorem obsHom_act (g : GA.Gamma L I) (v : GA.ObsLine L I R) :
    obsHom R T L I ((GA.obsLineAction (R := R) L I g).hom v) =
      (GA.obsLineAction (R := T) L I g).hom (obsHom R T L I v) :=
  chg_unique R T _ _ _ _ _ (obsHom_chg R T L I _)
    (chg_hom R T _ _ (GA.rhoMap L I g) (GA.rhoMap_mapsTo L I g) (GA.dimE L I) _ _
      (obsHom_chg R T L I v))

theorem dualHom_act (g : GA.Gamma L I) (φ : Module.Dual R (GA.ObsLine L I R)) :
    dualObs T L I g (dualHom R T L I φ) = dualHom R T L I (dualObs R L I g φ) := by
  apply LinearMap.ext
  intro w
  obtain ⟨s, rfl⟩ : ∃ s : T, w = s • obsHom R T L I (genR R T L I) :=
    ⟨(lineT R T L I).symm w, by rw [obsHom_gen, lineT_symm_smul]⟩
  rw [map_smul, map_smul]
  congr 1
  change dualHom R T L I φ ((GA.obsLineAction (R := T) L I g⁻¹).hom
      (obsHom R T L I (genR R T L I))) =
    dualHom R T L I (dualObs R L I g φ) (obsHom R T L I (genR R T L I))
  rw [← obsHom_act, dualHom_obs, dualHom_obs]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial
end
