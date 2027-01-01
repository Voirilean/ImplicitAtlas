import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.HomologyDegree
import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Regular
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Zero

/-!
# Step 4a (Part 2): Equivariant Orientation Generator on `Coeff α`

Constructs `coeffCLE : Coeff α ≃L[ℝ] Par n` (for `finrank ℝ (Coeff α) = n`, with respect to
`paramTopology α`) and `exists_coeff_equivariant_orient`, proving that `AN.SingHom.relMap ρ hmapsE d`
acts on the orientation generator `g₀ : ℤ ≃ₗ[ℤ] Vertical.localLine d 0` by
`detSign (det (actCoeff γ))` for all `d ≥ 0` (including `d = 0`).
-/

noncomputable section

open scoped Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Zero
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Transition
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

/-- Continuous linear equivalence `Coeff α ≃L[ℝ] Par n` for `paramTopology α` when `finrank = n`. -/
def coeffCLE {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W}
    {ι : Type} [Fintype ι] (α : ι → ThickeningDatum g n atlas J)
    {r : ℕ} (hr : Module.finrank ℝ (Coeff α) = r) :
    letI := paramTopology α
    Coeff α ≃L[ℝ] Par r := by
  classical
  letI : ∀ i, TopologicalSpace ((α i).E) := fun i => moduleTopology ℝ (α i).E
  haveI : ∀ i, IsModuleTopology ℝ ((α i).E) := fun i => ⟨rfl⟩
  haveI : ∀ i, Module.Finite ℝ ((α i).E) := fun i => by
    haveI := (α i).family.fin
    haveI := (α i).obstruction.finite
    haveI : Module.Finite ℝ (MonoidAlgebra ℝ (α i).family.Γ) :=
      inferInstanceAs (Module.Finite ℝ ((α i).family.Γ →₀ ℝ))
    exact Module.Finite.trans (MonoidAlgebra ℝ (α i).family.Γ) (α i).obstruction.E
  haveI : ∀ i, ContinuousAdd ((α i).E) := fun i => IsModuleTopology.toContinuousAdd ℝ _
  haveI : ∀ i, ContinuousSMul ℝ ((α i).E) := fun i => IsModuleTopology.toContinuousSMul ℝ _
  haveI : ContinuousAdd (Coeff α) := inferInstanceAs (ContinuousAdd (∀ i, (α i).E))
  haveI : ContinuousSMul ℝ (Coeff α) := inferInstanceAs (ContinuousSMul ℝ (∀ i, (α i).E))
  haveI : TopologicalAddGroup (Coeff α) :=
    { continuous_neg := by
        have := (continuous_const_smul (-1 : ℝ) : Continuous fun v : Coeff α => (-1 : ℝ) • v)
        simpa using this }
  let L : Coeff α ≃ₗ[ℝ] Par r := LinearEquiv.ofFinrankEq _ _ (by simp [Par, hr])
  have h : ∀ i, Continuous fun x : (α i).E => L (Pi.single i x) := fun i =>
    IsModuleTopology.continuous_of_linearMap
      (L.toLinearMap.comp (LinearMap.single ℝ (fun j => (α j).E) i))
  have hL : Continuous fun v : Coeff α => L v := by
    have hsum : (fun v : Coeff α => L v) = fun v => ∑ i, L (Pi.single i (v i)) := by
      funext v
      rw [← map_sum]
      exact congrArg L (Finset.univ_sum_single v).symm
    rw [hsum]
    exact continuous_finset_sum _ fun i _ => (h i).comp (continuous_apply i)
  exact
    { toLinearEquiv := L
      continuous_toFun := hL
      continuous_invFun := L.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Explicit orientation generator `g₀ : ℤ ≃ₗ[ℤ] localLine d 0` on `Coeff α` whose `AN.SingHom.relMap`
action under `γ • ·` equals multiplication by `detSign (det (actCoeff γ))` for all `d ≥ 0`. -/
theorem exists_coeff_equivariant_orient
    {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W}
    {ι : Type} [Fintype ι] (α : ι → ThickeningDatum g n atlas J) :
    letI := paramTopology α
    let d := Module.finrank ℝ (Coeff α)
    ∃ g₀ : ℤ ≃ₗ[ℤ] Vertical.localLine (Y := Coeff α) d (0 : Coeff α),
      ∀ (γ : ThickenedMap.Gamma α)
        (ρ : C(Coeff α, Coeff α))
        (_ : ∀ u i, ρ u i = (α i).obstruction.act (γ i) (u i))
        (hmapsE : ∀ u ∈ ({(0 : Coeff α)}ᶜ : Set (Coeff α)),
          ρ u ∈ ({(0 : Coeff α)}ᶜ : Set (Coeff α)))
        (v : ℤ),
        AN.SingHom.relMap ρ hmapsE d (g₀ v) =
          g₀ ((detSign (LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap) : ℤ) * v) := by
  letI := paramTopology α
  let q : Coeff α ≃L[ℝ] Par (Module.finrank ℝ (Coeff α)) := coeffCLE α rfl
  haveI : T2Space (Coeff α) := q.toHomeomorph.symm.t2Space
  haveI : Module.Finite ℝ (Coeff α) := Module.Finite.of_injective q.toLinearEquiv.toLinearMap q.injective
  set d := Module.finrank ℝ (Coeff α)
  cases hd : d with
  | zero =>
    haveI : Subsingleton (Coeff α) := Module.finrank_zero_iff (R := ℝ).mp hd
    have hopen : IsOpen ({(0 : Coeff α)} : Set (Coeff α)) := by
      have : ({(0 : Coeff α)} : Set (Coeff α)) = Set.univ := by
        ext x; simp [Subsingleton.elim x 0]
      rw [this]; exact isOpen_univ
    refine ⟨equiv0 (0 : Coeff α) hopen, fun γ ρ _ hmapsE v => ?_⟩
    have hdet1 : LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap = 1 := by
      have : (ChartEquivariance.actCoeff γ).toLinearMap = LinearMap.id := Subsingleton.elim _ _
      rw [this, LinearMap.det_id]
    rw [hdet1, detSign_pos one_pos]
    simp only [Units.val_one, one_mul]
    rw [equiv0_apply, AN.SingHom.relMap_relClass]
    congr 1
    change Finsupp.mapDomain (fun s => ρ.comp s)
        (Finsupp.single (⟨fun _ => (0 : Coeff α), continuous_const⟩ : AN.SingHom.Simplex 0 (Coeff α)) v) =
      Finsupp.single (⟨fun _ => (0 : Coeff α), continuous_const⟩ : AN.SingHom.Simplex 0 (Coeff α)) v
    rw [Finsupp.mapDomain_single]
    congr 1
    exact ContinuousMap.ext fun _ => Subsingleton.elim _ _
  | succ k =>
    let q' : Coeff α ≃L[ℝ] VFC.Rn (k + 1) := coeffCLE α hd
    have hq0 : q' 0 = 0 := map_zero q'
    let e0 : PartialHomeomorph (Coeff α) (VFC.Rn (k + 1)) := q'.toHomeomorph.toPartialHomeomorph
    let g₀ : ℤ ≃ₗ[ℤ] Vertical.localLine (Y := Coeff α) (k + 1) (0 : Coeff α) :=
      ((modelEquiv (k + 1)).toAddEquiv.trans
        ((chartAddEquiv' e0 0 trivial).symm.trans
          (anRelEquivHa k ({(0 : Coeff α)}ᶜ)).symm.toAddEquiv)).toIntLinearEquiv
    refine ⟨g₀, fun γ ρ hρ hmapsE v => ?_⟩
    let Le : VFC.Rn (k + 1) ≃ₗ[ℝ] VFC.Rn (k + 1) :=
      q'.toLinearEquiv.symm.trans ((ChartEquivariance.actCoeff γ).trans q'.toLinearEquiv)
    let L : VFC.Rn (k + 1) ≃L[ℝ] VFC.Rn (k + 1) :=
      { toLinearEquiv := Le
        continuous_toFun := LinearMap.continuous_of_finiteDimensional Le.toLinearMap
        continuous_invFun := LinearMap.continuous_of_finiteDimensional Le.symm.toLinearMap }
    have hdetL : LinearMap.det (L : VFC.Rn (k + 1) →ₗ[ℝ] VFC.Rn (k + 1)) =
        LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap := by
      have hconj : (L : VFC.Rn (k + 1) →ₗ[ℝ] VFC.Rn (k + 1)) =
          q'.toLinearEquiv.toLinearMap ∘ₗ (ChartEquivariance.actCoeff γ).toLinearMap ∘ₗ
            q'.toLinearEquiv.symm.toLinearMap := rfl
      rw [hconj, LinearMap.det_conj]
    have hρ0 : ρ 0 = 0 := by
      funext i; rw [hρ 0 i]; exact map_zero ((α i).obstruction.actLin (γ i))
    have hmaps' : ∀ u ∈ ({(0 : Coeff α)}ᶜ : Set (Coeff α)), ρ u ∈ ({ρ 0}ᶜ : Set (Coeff α)) := by
      rw [hρ0]; exact hmapsE
    apply (anRelEquivHa k ({(0 : Coeff α)}ᶜ)).injective
    apply (chartEquiv e0 0 trivial).injective
    have hrel := anRelEquivHa_relMap k ρ hmaps' (g₀ v)
    have hrel0 : anRelEquivHa k ({(0 : Coeff α)}ᶜ) (AN.SingHom.relMap ρ hmapsE (k + 1) (g₀ v)) =
        HA.pointMap ℤ (0 : Coeff α) (0 : Coeff α) (k + 1) ρ hmapsE
          (anRelEquivHa k ({(0 : Coeff α)}ᶜ) (g₀ v)) := by
      revert hmaps' hrel; rw [hρ0]; intro _ hrel; exact hrel
    rw [hrel0]
    have hg₀ : ∀ w : ℤ, chartEquiv e0 0 trivial (anRelEquivHa k ({(0 : Coeff α)}ᶜ) (g₀ w)) =
        modelEquiv (k + 1) w := fun w => by
      change chartAddEquiv' e0 0 trivial (anRelEquivHa k ({(0 : Coeff α)}ᶜ)
        ((anRelEquivHa k ({(0 : Coeff α)}ᶜ)).symm
          ((chartAddEquiv' e0 0 trivial).symm (modelEquiv (k + 1) w)))) = _
      simp
    rw [hg₀ ((detSign (LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap) : ℤ) * v)]
    have hcomp_m : Set.MapsTo
        (⟨fun u : Coeff α => e0 (ρ u) - e0 0,
          (e0.continuousOn.comp_continuous ρ.continuous fun _ => trivial).sub continuous_const⟩ :
            C(Coeff α, VFC.Rn (k + 1)))
        ({(0 : Coeff α)}ᶜ) ({(0 : VFC.Rn (k + 1))}ᶜ) := fun u hu h0 =>
      hmapsE u hu (q'.injective (sub_eq_zero.mp h0))
    rw [chartEquiv_comp_pointMap e0 0 trivial 0 ρ hρ0 (fun _ => trivial) hmapsE hcomp_m]
    have hfun : (⟨fun u : Coeff α => e0 (ρ u) - e0 0,
          (e0.continuousOn.comp_continuous ρ.continuous fun _ => trivial).sub continuous_const⟩ :
            C(Coeff α, VFC.Rn (k + 1))) =
        (⟨L, L.continuous⟩ : C(VFC.Rn (k + 1), VFC.Rn (k + 1))).comp
          (⟨fun u : Coeff α => e0 u - e0 0,
            (e0.continuousOn.comp_continuous continuous_id fun _ => trivial).sub continuous_const⟩) := by
      refine ContinuousMap.ext fun u => ?_
      show q' (ρ u) - q' 0 = q' (ChartEquivariance.actCoeff γ (q'.symm (q' u - q' 0)))
      rw [hq0, sub_zero, sub_zero, q'.symm_apply_apply]
      congr 1; funext i; exact hρ u i
    have hq_m : Set.MapsTo
        (⟨fun u : Coeff α => e0 u - e0 0,
          (e0.continuousOn.comp_continuous continuous_id fun _ => trivial).sub continuous_const⟩ :
            C(Coeff α, VFC.Rn (k + 1)))
        ({(0 : Coeff α)}ᶜ) ({(0 : VFC.Rn (k + 1))}ᶜ) := fun u hu h0 =>
      hu (q'.injective (sub_eq_zero.mp h0))
    rw [pointMap_congr ℤ 0 0 (k + 1) _ _ (fun u => DFunLike.congr_fun hfun u) hcomp_m
        ((linear_punctured L).comp hq_m),
      HA.Impl.LocalCross.pointMap_comp ℤ 0 0 0 (k + 1) _ ⟨L, L.continuous⟩ hq_m (linear_punctured L)]
    have hchart_id : HA.pointMap ℤ (0 : Coeff α) (0 : VFC.Rn (k + 1)) (k + 1)
        ⟨fun u : Coeff α => e0 u - e0 0,
          (e0.continuousOn.comp_continuous continuous_id fun _ => trivial).sub continuous_const⟩
        hq_m (anRelEquivHa k ({(0 : Coeff α)}ᶜ) (g₀ v)) =
        chartEquiv e0 0 trivial (anRelEquivHa k ({(0 : Coeff α)}ᶜ) (g₀ v)) := by
      have h1 := chartEquiv_comp_pointMap e0 0 trivial 0 (ContinuousMap.id _) rfl
        (fun _ => trivial) (fun _ h => h) hq_m (anRelEquivHa k ({(0 : Coeff α)}ᶜ) (g₀ v))
      rw [pointMap_id] at h1
      exact h1.symm
    rw [hchart_id, hg₀ v, pointMap_linear_detSign L, hdetL]
    change (detSign (LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap) : ℤ) •
        (modelEquiv (k + 1)).toAddEquiv v =
      (modelEquiv (k + 1)).toAddEquiv
        ((detSign (LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap) : ℤ) * v)
    rw [← map_zsmul, zsmul_eq_mul, Int.cast_id]

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end
