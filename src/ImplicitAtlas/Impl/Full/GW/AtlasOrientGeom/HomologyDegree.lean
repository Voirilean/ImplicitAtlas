import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.DetSign
import ImplicitAtlas.Specs.Full.GW.VerticalRegularity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across.Comparison
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Transition
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientAssemble.Main

/-!
# Step 4a: Local Relative Homology Degree of Real Linear Automorphisms & Chart Transitions

Establishes:
1. `detSign` and unit-sign algebra.
2. `anRelEquivHa_relMap`: naturality of `anRelEquivHa` between `AN.SingHom.relMap` and `HA.pointMap`.
3. `pointMap_linear_detSign`: a real linear automorphism `L : VFC.Rn m ≃L[ℝ] VFC.Rn m` acts on
   `HA.pointH ℤ 0 m` by `detSign (LinearMap.det L)`.
4. `chartEquiv_trans_linear`, `chartEquiv_comp_homeo`, and `chartEquiv_eq_detSign`: signed
   chart-transition and homeomorphism-transport identities for `OrientCriterion.ModelCycle.chartEquiv`.
-/

noncomputable section

open scoped Topology
open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Across
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.ModelCycle
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.OrientCriterion.Transition
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

private def linEquivToAddEquiv' {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {instM : Module ℤ M} {instN : Module ℤ N}
    (g : @LinearEquiv ℤ ℤ _ _ (RingHom.id ℤ) (RingHom.id ℤ) _ _ M N _ _ instM instN) :
    M ≃+ N :=
  { toFun := g.toFun
    invFun := g.invFun
    left_inv := g.left_inv
    right_inv := g.right_inv
    map_add' := g.map_add' }

/-- Additive equivalence wrapper around `chartEquiv` (avoiding `Module ℤ` instance diamonds). -/
def chartAddEquiv' {Y : Type} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    (e : PartialHomeomorph Y (VFC.Rn m)) (y : Y) (hy : y ∈ e.source) :
    HA.pointH ℤ y m ≃+ HA.pointH ℤ (0 : VFC.Rn m) m :=
  linEquivToAddEquiv' (chartEquiv e y hy)

private lemma anCycle_to_haRel' {Y : Type} [TopologicalSpace Y] (k : ℕ) (A : Set Y)
    {c : AN.SingHom.Chain (k + 1) Y} (hc : c ∈ AN.SingHom.relCycles A (k + 1)) :
    GA.Impl.ReliefStalk.Rel ℤ A (k + 1) (anToHaChain (k + 1) c) := by
  unfold GA.Impl.ReliefStalk.Rel pr
  rw [ChainComplex.next_nat_succ k]
  change (singularPair ℤ A).d (k + 1) k
    ((singularPairProj ℤ A).f (k + 1) (anToHaChain (k + 1) c)) = 0
  rw [proj_d, anToHaChain_boundaryPos, proj_eq_zero]
  exact anToHaChain_mem_supp A k hc

lemma anToHaChain_pushChain {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) (n : ℕ) (c : AN.SingHom.Chain n Y) :
    anToHaChain n (AN.SingHom.pushChain f n c) = push ℤ n f (anToHaChain n c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsingle σ m =>
    change anToHaChain n (Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single σ m)) =
      push ℤ n f (anToHaChain n (Finsupp.single σ m))
    rw [Finsupp.mapDomain_single, anToHaChain_single, anToHaChain_single, push_single]
    rfl

/-- Naturality of `anRelEquivHa` with respect to `AN.SingHom.relMap` and `HA.pointMap`. -/
theorem anRelEquivHa_relMap {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (k : ℕ) (f : C(Y, Z)) {x : Y}
    (hmaps : ∀ y ∈ ({x}ᶜ : Set Y), f y ∈ ({f x}ᶜ : Set Z))
    (v : Vertical.localLine (k + 1) x) :
    anRelEquivHa k ({f x}ᶜ) (AN.SingHom.relMap f hmaps (k + 1) v) =
      HA.pointMap ℤ x (f x) (k + 1) f hmaps (anRelEquivHa k ({x}ᶜ) v) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  change anRelEquivHa k ({f x}ᶜ)
      (AN.SingHom.relMap f hmaps (k + 1) (AN.SingHom.relClass c hc)) =
    HA.pointMap ℤ x (f x) (k + 1) f hmaps
      (anRelEquivHa k ({x}ᶜ) (AN.SingHom.relClass c hc))
  rw [AN.SingHom.relMap_relClass, anRelEquivHa_relClass, anRelEquivHa_relClass,
    anToHaChain_pushChain]
  exact (pm_cl f hmaps (anCycle_to_haRel' k ({x}ᶜ) hc)).2.symm

unseal SA.vectorOrientation in
/-- A linear automorphism `L : ℝ^m ≃L[ℝ] ℝ^m` acts on `HA.pointH ℤ 0 m` by `detSign (det L)`. -/
theorem pointMap_linear_detSign {m : ℕ} (L : VFC.Rn m ≃L[ℝ] VFC.Rn m)
    (a : HA.pointH ℤ (0 : VFC.Rn m) m) :
    HA.pointMap ℤ (0 : VFC.Rn m) (0 : VFC.Rn m) m ⟨L, L.continuous⟩ (linear_punctured L) a =
      (detSign (LinearMap.det (L : VFC.Rn m →ₗ[ℝ] VFC.Rn m)) : ℤ) • a := by
  have hact := orientationMap_det ℤ m L a
  have hrel := relCast_orientationMap ℤ m L (linear_punctured L) a
  change HA.pointMap ℤ (0 : VFC.Rn m) (0 : VFC.Rn m) m ⟨L, L.continuous⟩ (linear_punctured L) a =
    (orientationMap ℤ m L).hom a at hrel
  rw [hrel, hact]
  unfold sgn detSign
  split_ifs with h
  · rw [one_smul]; change a = (1 : ℤ) • a; simp
  · rw [neg_one_smul]; change -a = (-1 : ℤ) • a; simp

/-- Postcomposing a chart `e` by `ρ : ℝ^m ≃L[ℝ] ℝ^m` multiplies `chartEquiv` by `detSign (det ρ)`. -/
theorem chartEquiv_trans_linear {Y : Type} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    (e : PartialHomeomorph Y (VFC.Rn m)) (ρ : VFC.Rn m ≃L[ℝ] VFC.Rn m)
    (y : Y) (hy : y ∈ e.source) (b : HA.pointH ℤ y m) :
    chartEquiv (e.trans ρ.toHomeomorph.toPartialHomeomorph) y ⟨hy, trivial⟩ b =
      (detSign (LinearMap.det (ρ : VFC.Rn m →ₗ[ℝ] VFC.Rn m)) : ℤ) • chartEquiv e y hy b := by
  let ψ : C(↥e.source, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let u₀ : ↥e.source := ⟨y, hy⟩
  have hψm : Set.MapsTo ψ ({u₀}ᶜ : Set ↥e.source) ({y}ᶜ : Set Y) :=
    fun _ h he => h (Subtype.ext he)
  obtain ⟨a, rfl⟩ := (HA.Impl.LocalExcision.pointExcision ℤ Y e.source e.open_source y hy m).2 b
  change chartEquiv (e.trans ρ.toHomeomorph.toPartialHomeomorph) y ⟨hy, trivial⟩
      (HA.pointMap ℤ u₀ y m ψ hψm a) =
    (detSign (LinearMap.det (ρ : VFC.Rn m →ₗ[ℝ] VFC.Rn m)) : ℤ) •
      chartEquiv e y hy (HA.pointMap ℤ u₀ y m ψ hψm a)
  let g : C(↥e.source, VFC.Rn m) :=
    ⟨fun u => e (ψ u) - e y, (e.continuousOn.comp_continuous ψ.continuous fun u => u.2).sub
      continuous_const⟩
  have hgm : Set.MapsTo g ({u₀}ᶜ : Set ↥e.source) ({(0 : VFC.Rn m)}ᶜ) :=
    fun u hu h => hu (Subtype.ext (e.injOn u.2 hy (sub_eq_zero.mp h)))
  have hρgm : Set.MapsTo
      (⟨fun u : ↥e.source => (e.trans ρ.toHomeomorph.toPartialHomeomorph) (ψ u) -
          (e.trans ρ.toHomeomorph.toPartialHomeomorph) y,
        ((e.trans ρ.toHomeomorph.toPartialHomeomorph).continuousOn.comp_continuous
          ψ.continuous fun u => ⟨u.2, trivial⟩).sub continuous_const⟩ : C(↥e.source, VFC.Rn m))
      ({u₀}ᶜ : Set ↥e.source) ({(0 : VFC.Rn m)}ᶜ) :=
    fun u hu h => hu (Subtype.ext (e.injOn u.2 hy (ρ.injective (sub_eq_zero.mp h))))
  rw [chartEquiv_comp_pointMap (e.trans ρ.toHomeomorph.toPartialHomeomorph) y ⟨hy, trivial⟩ u₀ ψ rfl
    (fun u => ⟨u.2, trivial⟩) hψm hρgm a,
    chartEquiv_comp_pointMap e y hy u₀ ψ rfl (fun u => u.2) hψm hgm a,
    ← pointMap_linear_detSign ρ,
    ← HA.Impl.LocalCross.pointMap_comp ℤ u₀ 0 0 m g ⟨ρ, ρ.continuous⟩ hgm (linear_punctured ρ)]
  exact pointMap_congr ℤ u₀ 0 m _ _ (fun u => (ρ.map_sub (e u.1) (e y)).symm) hρgm _ a

/-- Transporting a chart by a homeomorphism `T : Y ≃ₜ Y` intertwines `chartEquiv` with `T_*`. -/
theorem chartEquiv_comp_homeo {Y : Type} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    (T : Y ≃ₜ Y) (e : PartialHomeomorph Y (VFC.Rn m)) (y : Y) (hy : y ∈ e.source)
    (hyT : T y ∈ (T.symm.toPartialHomeomorph.trans e).source)
    (hmaps : Set.MapsTo (⟨T, T.continuous⟩ : C(Y, Y)) ({y}ᶜ) ({T y}ᶜ))
    (b : HA.pointH ℤ y m) :
    chartEquiv (T.symm.toPartialHomeomorph.trans e) (T y) hyT
        (HA.pointMap ℤ y (T y) m ⟨T, T.continuous⟩ hmaps b) =
      chartEquiv e y hy b := by
  let ψ : C(↥e.source, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let u₀ : ↥e.source := ⟨y, hy⟩
  have hψm : Set.MapsTo ψ ({u₀}ᶜ : Set ↥e.source) ({y}ᶜ : Set Y) :=
    fun _ h he => h (Subtype.ext he)
  obtain ⟨a, rfl⟩ := (HA.Impl.LocalExcision.pointExcision ℤ Y e.source e.open_source y hy m).2 b
  change chartEquiv (T.symm.toPartialHomeomorph.trans e) (T y) hyT
      (HA.pointMap ℤ y (T y) m ⟨T, T.continuous⟩ hmaps (HA.pointMap ℤ u₀ y m ψ hψm a)) =
    chartEquiv e y hy (HA.pointMap ℤ u₀ y m ψ hψm a)
  rw [← HA.Impl.LocalCross.pointMap_comp ℤ u₀ y (T y) m ψ ⟨T, T.continuous⟩ hψm hmaps]
  have hTsrc : ∀ u : ↥e.source, ((⟨T, T.continuous⟩ : C(Y, Y)).comp ψ) u ∈
      (T.symm.toPartialHomeomorph.trans e).source := fun u => by
    refine ⟨trivial, ?_⟩; change T.symm (T u.1) ∈ e.source; rw [T.symm_apply_apply]; exact u.2
  have hcomp1 : Set.MapsTo
      (⟨fun u : ↥e.source => (T.symm.toPartialHomeomorph.trans e) (T u.1) -
          (T.symm.toPartialHomeomorph.trans e) (T y),
        ((T.symm.toPartialHomeomorph.trans e).continuousOn.comp_continuous
          (T.continuous.comp continuous_subtype_val) hTsrc).sub continuous_const⟩ : C(↥e.source, VFC.Rn m))
      ({u₀}ᶜ : Set ↥e.source) ({(0 : VFC.Rn m)}ᶜ) := fun u hu h => by
    have h1 : e u.1 - e y = 0 := by
      simpa [PartialHomeomorph.trans_apply, T.symm_apply_apply] using h
    exact hu (Subtype.ext (e.injOn u.2 hy (sub_eq_zero.mp h1)))
  have hcomp2 : Set.MapsTo
      (⟨fun u : ↥e.source => e u.1 - e y,
        (e.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub
          continuous_const⟩ : C(↥e.source, VFC.Rn m))
      ({u₀}ᶜ : Set ↥e.source) ({(0 : VFC.Rn m)}ᶜ) :=
    fun u hu h => hu (Subtype.ext (e.injOn u.2 hy (sub_eq_zero.mp h)))
  rw [chartEquiv_comp_pointMap (T.symm.toPartialHomeomorph.trans e) (T y) hyT u₀
      ((⟨T, T.continuous⟩ : C(Y, Y)).comp ψ) rfl hTsrc (hmaps.comp hψm) hcomp1 a,
    chartEquiv_comp_pointMap e y hy u₀ ψ rfl (fun u => u.2) hψm hcomp2 a]
  exact pointMap_congr ℤ u₀ 0 m _ _
    (fun u => by simp [PartialHomeomorph.trans_apply, T.symm_apply_apply]) hcomp1 hcomp2 a

/-- Signed chart-transition identity for any invertible transition derivative `D` (`det D ≠ 0`). -/
theorem chartEquiv_eq_detSign {Y : Type} [TopologicalSpace Y] [T2Space Y] {m : ℕ}
    (e₁ e₂ : PartialHomeomorph Y (VFC.Rn m)) (y : Y) (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source)
    (D : VFC.Rn m →L[ℝ] VFC.Rn m)
    (hD : HasFDerivAt (fun v => e₂ (e₁.symm v)) D (e₁ y))
    (hdet : LinearMap.det D.toLinearMap ≠ 0) (b : HA.pointH ℤ y m) :
    chartEquiv e₂ y hy₂ b = (detSign (LinearMap.det D.toLinearMap) : ℤ) • chartEquiv e₁ y hy₁ b := by
  by_cases hm : 0 < m
  · obtain ⟨ρ, hρ⟩ := AtlasRegularity.SmoothOrientAssemble.Main.exists_det_equiv m
      (detSign (LinearMap.det D.toLinearMap))
    have hρdet : LinearMap.det (ρ.toLinearEquiv : VFC.Rn m →ₗ[ℝ] VFC.Rn m) =
        ((detSign (LinearMap.det D.toLinearMap) : ℤ) : ℝ) := hρ hm
    let e₂' : PartialHomeomorph Y (VFC.Rn m) := e₂.trans ρ.toHomeomorph.toPartialHomeomorph
    have hD' : HasFDerivAt (fun v => e₂' (e₁.symm v))
        ((ρ : VFC.Rn m →L[ℝ] VFC.Rn m).comp D) (e₁ y) :=
      ρ.hasFDerivAt.comp (e₁ y) hD
    have hpos : 0 < LinearMap.det (((ρ : VFC.Rn m →L[ℝ] VFC.Rn m).comp D).toLinearMap) := by
      have : ((ρ : VFC.Rn m →L[ℝ] VFC.Rn m).comp D).toLinearMap =
          (ρ.toLinearEquiv : VFC.Rn m →ₗ[ℝ] VFC.Rn m).comp D.toLinearMap := rfl
      rw [this, LinearMap.det_comp, hρdet]
      exact detSign_mul_pos hdet
    have heq := chartEquiv_eq_of_pos_det e₁ e₂' y hy₁ ⟨hy₂, trivial⟩ _ hD' hpos b
    rw [chartEquiv_trans_linear e₂ ρ y hy₂ b] at heq
    have hsρ : detSign (LinearMap.det (ρ : VFC.Rn m →ₗ[ℝ] VFC.Rn m)) =
        detSign (LinearMap.det D.toLinearMap) := by
      change detSign (LinearMap.det (ρ.toLinearEquiv : VFC.Rn m →ₗ[ℝ] VFC.Rn m)) = _
      rw [hρdet]
      rcases Int.units_eq_one_or (detSign (LinearMap.det D.toLinearMap)) with h | h
      · rw [h]; simp [detSign]
      · rw [h]; simp [detSign]
    rw [hsρ] at heq
    have hmul := congrArg (fun x => (detSign (LinearMap.det D.toLinearMap) : ℤ) • x) heq
    dsimp only at hmul
    rw [← mul_smul, detSign_mul_self_int, one_smul] at hmul
    exact hmul
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    haveI : Subsingleton (VFC.Rn 0) := Module.finrank_zero_iff (R := ℝ).mp (by simp [VFC.Rn])
    have hId : D.toLinearMap = LinearMap.id := Subsingleton.elim _ _
    have hdet1 : LinearMap.det D.toLinearMap = 1 := by rw [hId, LinearMap.det_id]
    rw [hdet1, detSign_pos one_pos]
    simpa using chartEquiv_eq_of_pos_det e₁ e₂ y hy₁ hy₂ D hD (by rw [hdet1]; exact one_pos) b

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end
