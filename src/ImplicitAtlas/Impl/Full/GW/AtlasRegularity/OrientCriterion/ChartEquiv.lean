import ImplicitAtlas.Specs.Full.SA.ThomEuler
import ImplicitAtlas.Impl.Full.SA.ThomEuler.Standard
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Homology
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-!
# Model orientation and chart-induced local homology equivalences in `ℝ^m`

Defines:
- `gen₀ m`: the standard generator of `HA.pointH ℤ (0 : VFC.Rn m) m` and `modelEquiv m`.
- `transEquiv v`: translation isomorphism `HA.pointH ℤ v m ≃ₗ[ℤ] HA.pointH ℤ (0 : VFC.Rn m) m`.
- `chartEquiv e y hy`: chart-induced isomorphism `HA.pointH ℤ y m ≃ₗ[ℤ] HA.pointH ℤ (0 : VFC.Rn m) m`.
- `standardSimplex_cl m`: the standard affine simplex represents `gen₀ m`.
-/

noncomputable section

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Impl.Full.XP.Completion.PairStalks
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle

/-- Standard generator of `HA.pointH ℤ (0 : VFC.Rn m) m`. -/
def gen₀ (m : ℕ) : HA.pointH ℤ (0 : VFC.Rn m) m :=
  HA.relCast ℤ (SA.vectorOrientation_eq ℤ m (VFC.Rn m)) (SA.standardGenerator ℤ m)

private lemma bijective_zsmul_of_smul {M : Type*} [AddCommGroup M] (m1 m2 : Module ℤ M) (x : M)
    (h : Function.Bijective (fun a : ℤ => @HSMul.hSMul ℤ M M (@instHSMul ℤ M m1.toSMul) a x)) :
    Function.Bijective (fun a : ℤ => @HSMul.hSMul ℤ M M (@instHSMul ℤ M m2.toSMul) a x) := by
  have heq : (fun a : ℤ => @HSMul.hSMul ℤ M M (@instHSMul ℤ M m2.toSMul) a x) =
      (fun a : ℤ => @HSMul.hSMul ℤ M M (@instHSMul ℤ M m1.toSMul) a x) := by
    funext a
    induction a using Int.induction_on with
    | hz => exact (m2.zero_smul x).trans (m1.zero_smul x).symm
    | hp n ih =>
      have h2 := m2.add_smul (n : ℤ) 1 x
      have h1 := m1.add_smul (n : ℤ) 1 x
      rw [m2.one_smul x] at h2; rw [m1.one_smul x] at h1
      exact h2.trans (by rw [ih, h1])
    | hn n ih =>
      have h2 := m2.add_smul (-(n : ℤ) - 1) 1 x
      have h1 := m1.add_smul (-(n : ℤ) - 1) 1 x
      rw [sub_add_cancel, m2.one_smul x] at h2; rw [sub_add_cancel, m1.one_smul x] at h1
      exact add_right_cancel (h2.symm.trans (ih.trans h1))
  rwa [heq]

unseal SA.vectorOrientation in
lemma gen₀_bijective (m : ℕ) : Function.Bijective (fun a : ℤ => a • gen₀ m) :=
  bijective_zsmul_of_smul (HA.pointH ℤ (0 : VFC.Rn m) m).isModule
    (AddCommGroup.toIntModule _) (gen₀ m) (SA.standardGenerator_bijective ℤ m)

/-- Canonical `ℤ`-linear equivalence `ℤ ≃ₗ[ℤ] HA.pointH ℤ (0 : VFC.Rn m) m`. -/
def modelEquiv (m : ℕ) : ℤ ≃ₗ[ℤ] HA.pointH ℤ (0 : VFC.Rn m) m :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ _ (gen₀ m)) (gen₀_bijective m)

lemma modelEquiv_one (m : ℕ) : modelEquiv m 1 = gen₀ m := by
  simp [modelEquiv]

/-- Translation map `w ↦ w - v` on `ℝ^m`. -/
def subMap {m : ℕ} (v : VFC.Rn m) : C(VFC.Rn m, VFC.Rn m) :=
  ⟨fun w => w - v, continuous_id.sub continuous_const⟩

/-- Translation map `w ↦ w + v` on `ℝ^m`. -/
def addMap {m : ℕ} (v : VFC.Rn m) : C(VFC.Rn m, VFC.Rn m) :=
  ⟨fun w => w + v, continuous_id.add continuous_const⟩

lemma subMap_mapsTo {m : ℕ} (v : VFC.Rn m) :
    Set.MapsTo (subMap v) ({v}ᶜ : Set (VFC.Rn m)) ({(0 : VFC.Rn m)}ᶜ) :=
  fun _ hw h => hw (sub_eq_zero.mp h)

lemma addMap_mapsTo {m : ℕ} (v : VFC.Rn m) :
    Set.MapsTo (addMap v) ({(0 : VFC.Rn m)}ᶜ) ({v}ᶜ : Set (VFC.Rn m)) :=
  fun x hw h => hw (add_right_cancel (by simpa [addMap] using h : x + v = 0 + v))

/-- Polymorphic translation isomorphism `HA.pointH R v m ≃ₗ[R] HA.pointH R (0 : VFC.Rn m) m`. -/
def transEquivR (R : Type) [CommRing R] {m : ℕ} (v : VFC.Rn m) :
    HA.pointH R v m ≃ₗ[R] HA.pointH R (0 : VFC.Rn m) m :=
  LinearEquiv.ofLinear
    (HA.pointMap R v 0 m (subMap v) (subMap_mapsTo v))
    (HA.pointMap R 0 v m (addMap v) (addMap_mapsTo v))
    (LinearMap.ext fun a => by
      change HA.pointMap R v 0 m (subMap v) (subMap_mapsTo v)
        (HA.pointMap R 0 v m (addMap v) (addMap_mapsTo v) a) = a
      rw [← pointMap_comp R 0 v 0 m (addMap v) (subMap v) (addMap_mapsTo v) (subMap_mapsTo v)]
      exact (pointMap_congr R 0 0 m _ (ContinuousMap.id _) (fun w => add_sub_cancel_right w v)
        _ (fun _ h => h) a).trans (pointMap_id R 0 m _ a))
    (LinearMap.ext fun a => by
      change HA.pointMap R 0 v m (addMap v) (addMap_mapsTo v)
        (HA.pointMap R v 0 m (subMap v) (subMap_mapsTo v) a) = a
      rw [← pointMap_comp R v 0 v m (subMap v) (addMap v) (subMap_mapsTo v) (addMap_mapsTo v)]
      exact (pointMap_congr R v v m _ (ContinuousMap.id _) (fun w => sub_add_cancel w v)
        _ (fun _ h => h) a).trans (pointMap_id R v m _ a))

/-- Translation isomorphism `HA.pointH ℤ v m ≃ₗ[ℤ] HA.pointH ℤ (0 : VFC.Rn m) m`. -/
abbrev transEquiv {m : ℕ} (v : VFC.Rn m) := transEquivR ℤ v

lemma transEquiv_apply {m : ℕ} (v : VFC.Rn m) (a : HA.pointH ℤ v m) :
    transEquiv v a = HA.pointMap ℤ v 0 m (subMap v) (subMap_mapsTo v) a :=
  rfl

/-- Polymorphic chart-induced isomorphism `HA.pointH R y m ≃ₗ[R] HA.pointH R (0 : VFC.Rn m) m`. -/
def chartEquivR (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    (e : PartialHomeomorph Y (VFC.Rn m)) (y : Y) (hy : y ∈ e.source) :
    HA.pointH R y m ≃ₗ[R] HA.pointH R (0 : VFC.Rn m) m :=
  (HA.pointTransport R (HA.Impl.LocalExcision.pointExcision R) e y hy m).trans (transEquivR R (e y))

/-- Chart-induced isomorphism `HA.pointH ℤ y m ≃ₗ[ℤ] HA.pointH ℤ (0 : VFC.Rn m) m`. -/
abbrev chartEquiv {Y : Type} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    (e : PartialHomeomorph Y (VFC.Rn m)) (y : Y) (hy : y ∈ e.source) :=
  chartEquivR ℤ e y hy

unseal SA.vectorOrientation in
private lemma standardSimplex_clR (R : Type) [CommRing R] (m : ℕ) :
    cl R ({(0 : VFC.Rn m)}ᶜ) m
      (single R (HA.GenericShuffle.affineSimplex (SA.standardVertices m)) 1) =
      HA.relCast R (SA.vectorOrientation_eq R m (VFC.Rn m)) (SA.standardGenerator R m) := by
  let σ₀ := HA.GenericShuffle.affineSimplex (SA.standardVertices m)
  set z := Classical.choose (SA.exists_standardCycle R m)
  have hz : (HA.singularPair R ({(0 : VFC.Rn m)}ᶜ)).iCycles m z =
      pr R ({(0 : VFC.Rn m)}ᶜ) m (single R σ₀ 1) :=
    (Classical.choose_spec (SA.exists_standardCycle R m)).1
  have hrel : GA.Impl.ReliefStalk.Rel R ({(0 : VFC.Rn m)}ᶜ) m (single R σ₀ 1) := by
    unfold GA.Impl.ReliefStalk.Rel
    rw [← hz]
    exact ConcreteCategory.congr_hom
      ((HA.singularPair R ({(0 : VFC.Rn m)}ᶜ)).iCycles_d m ((ComplexShape.down ℕ).next m)) z
  rw [cl_of hrel]
  change ((HA.singularPair R ({(0 : VFC.Rn m)}ᶜ)).homologyπ m).hom _ =
    ((HA.singularPair R ({(0 : VFC.Rn m)}ᶜ)).homologyπ m).hom z
  congr 1
  apply (ModuleCat.mono_iff_injective ((HA.singularPair R ({(0 : VFC.Rn m)}ᶜ)).iCycles m)).mp inferInstance
  change (HA.singularPair R ({(0 : VFC.Rn m)}ᶜ)).iCycles m _ =
    (HA.singularPair R ({(0 : VFC.Rn m)}ᶜ)).iCycles m z
  rw [hz]
  have hlift := ConcreteCategory.congr_hom
    ((HA.singularPair R ({(0 : VFC.Rn m)}ᶜ)).liftCycles_i
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (pr R ({(0 : VFC.Rn m)}ᶜ) m (single R σ₀ 1))))
      ((ComplexShape.down ℕ).next m) rfl
      (by
        apply ModuleCat.hom_ext
        ext
        simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
          LinearMap.toSpanSingleton_apply, one_smul, ModuleCat.hom_zero, LinearMap.zero_apply]
        exact hrel)) (1 : R)
  exact hlift.trans (one_smul R _)

lemma standardSimplex_cl (m : ℕ) :
    cl ℤ ({(0 : VFC.Rn m)}ᶜ) m
      (single ℤ (HA.GenericShuffle.affineSimplex (SA.standardVertices m)) 1) = gen₀ m :=
  standardSimplex_clR ℤ m

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle
