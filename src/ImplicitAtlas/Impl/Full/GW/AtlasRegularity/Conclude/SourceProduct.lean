import Mathlib
import ImplicitAtlas.Specs.Full.GW.AtlasRegularityStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.RadialChart

/-!
# Dimension arithmetic, source product structure, and chart parameter equivalence

From `s.Index d m`:
- Proves `0 ≤ m` via the surjection `l : s.K →ₗ[ℝ] Z` and rank-nullity.
- Builds `AN.SourceProductStructure (fun q : s.Q => s.proj q.2) 0 d m.toNat`.
- Builds the continuous linear equivalence
  `s.Q ≃L[ℝ] AN.GWChartParameters s.nodes (s.stratum + Module.finrank ℝ s.K)`
  preserving the `Fin s.nodes → ℂ` nodal coordinates identically.
-/

noncomputable section
open Set Topology
open ImplicitAtlas.Full
open ImplicitAtlas.Full.GW.AtlasRegularityStages.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.RadialChart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.SourceProduct

private def prodCommEquiv (M N : Type*) [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] : (M × N) ≃ₗ[ℝ] (N × M) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def prodAssocEquiv (L M N : Type*) [AddCommGroup L] [Module ℝ L]
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] :
    ((L × M) × N) ≃ₗ[ℝ] (L × (M × N)) where
  toFun p := (p.1.1, (p.1.2, p.2))
  invFun p := ((p.1, p.2.1), p.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private def prodMapEquiv {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [AddCommGroup N₁] [Module ℝ N₁]
    [AddCommGroup N₂] [Module ℝ N₂]
    (e₁ : M₁ ≃ₗ[ℝ] M₂) (e₂ : N₁ ≃ₗ[ℝ] N₂) : (M₁ × N₁) ≃ₗ[ℝ] (M₂ × N₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun p := (e₁.symm p.1, e₂.symm p.2)
  map_add' p q := Prod.ext (e₁.map_add p.1 q.1) (e₂.map_add p.2 q.2)
  map_smul' c p := Prod.ext (e₁.map_smul c p.1) (e₂.map_smul c p.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv p := Prod.ext (e₁.apply_symm_apply p.1) (e₂.apply_symm_apply p.2)

variable {B : Type 1} [TopologicalSpace B] {Z : Type} [AddCommGroup Z] [Module ℝ Z]

lemma index_dim_nonneg {s : Family B Z} {d : ℕ} {m : ℤ} (hIdx : s.Index d m) :
    0 ≤ m ∧
    d + m.toNat = 2 * s.nodes + s.stratum + Module.finrank ℝ s.K := by
  rcases hIdx with ⟨hK_fd, _, _, _, ⟨l, _, hl_surj⟩, hZ_dim, hdim_eq⟩
  haveI : FiniteDimensional ℝ s.K := hK_fd
  haveI : FiniteDimensional ℝ Z := Module.Finite.of_surjective l hl_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.mpr hl_surj, finrank_top, hZ_dim] at hrk
  have hm_nonneg : 0 ≤ m := by omega
  have hsum : d + m.toNat = 2 * s.nodes + s.stratum + Module.finrank ℝ s.K := by omega
  exact ⟨hm_nonneg, hsum⟩

/-- Splits `s.Q = s.P × s.K` into `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m.toNat)`
so that `fun q => s.proj q.2` factors through the first projection. -/
theorem sourceProductStructure_of_index [TopologicalSpace Z] {s : Family B Z} {d : ℕ} {m : ℤ}
    (hIdx : s.Index d m) :
    AN.SourceProductStructure (fun q : s.Q => s.proj q.2) (0 : s.Q) d m.toNat := by
  rcases hIdx with ⟨hK_fd, _, _, _, ⟨l, hproj_eq, hl_surj⟩, hZ_dim, hdim_eq⟩
  haveI : FiniteDimensional ℝ s.K := hK_fd
  haveI : FiniteDimensional ℝ Z := Module.Finite.of_surjective l hl_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.mpr hl_surj, finrank_top, hZ_dim] at hrk
  have hm_eq : 2 * s.nodes + s.stratum + Module.finrank ℝ (LinearMap.ker l) = m.toNat := by omega
  let φ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] Z :=
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.trans
      (Module.finBasisOfFinrankEq ℝ Z hZ_dim).equivFun.symm
  obtain ⟨sec, hsec⟩ := l.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hl_surj)
  have hl_sec : ∀ z : Z, l (sec z) = z := fun z => LinearMap.congr_fun hsec z
  let splitK : s.K ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin d) × LinearMap.ker l) :=
    { toFun := fun κ =>
        (φ.symm (l κ), ⟨κ - sec (l κ), by rw [LinearMap.mem_ker, map_sub, hl_sec, sub_self]⟩)
      invFun := fun p => sec (φ p.1) + p.2.val
      map_add' := fun κ₁ κ₂ => by
        apply Prod.ext
        · simp
        · apply Subtype.ext; simp [map_add, sub_add_sub_comm]
      map_smul' := fun c κ => by
        apply Prod.ext
        · simp
        · apply Subtype.ext; simp [smul_sub]
      left_inv := fun κ => by
        simp only [LinearEquiv.apply_symm_apply]
        abel
      right_inv := fun p => by
        have hp2 : l p.2.val = 0 := p.2.property
        apply Prod.ext
        · simp [map_add, hl_sec, hp2]
        · apply Subtype.ext; simp [map_add, hl_sec, hp2] }
  have hfin_rem : Module.finrank ℝ (LinearMap.ker l × s.P) = m.toNat := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.finrank_real_complex,
      smul_eq_mul, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Module.finrank_self, smul_eq_mul, mul_one]
    omega
  let remEquiv : (LinearMap.ker l × s.P) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m.toNat) :=
    (equivEuclideanOfFinrankEq (LinearMap.ker l × s.P) hfin_rem).toLinearEquiv
  let fullLin : s.Q ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m.toNat)) :=
    (prodCommEquiv s.P s.K).trans
      ((prodMapEquiv splitK (LinearEquiv.refl ℝ s.P)).trans
        ((prodAssocEquiv (EuclideanSpace ℝ (Fin d)) (LinearMap.ker l) s.P).trans
          (prodMapEquiv (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))) remEquiv)))
  let fullHomeo : ↥(Set.univ : Set s.Q) ≃ₜ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m.toNat)) :=
    (Homeomorph.Set.univ s.Q).trans fullLin.toContinuousLinearEquiv.toHomeomorph
  refine ⟨Set.univ, isOpen_univ, mem_univ 0, fullHomeo, φ, ?_⟩
  intro t
  change s.proj t.val.2 = φ (φ.symm (l t.val.2))
  rw [φ.apply_symm_apply, hproj_eq]

/-- Continuous linear equivalence `s.Q ≃L[ℝ] AN.GWChartParameters s.nodes (s.stratum + finrank ℝ s.K)`
preserving the `Fin s.nodes → ℂ` nodal coordinate identically. -/
def gwChartEquivOfIndex {s : Family B Z} {d : ℕ} {m : ℤ} (hIdx : s.Index d m) :
    s.Q ≃L[ℝ] AN.GWChartParameters s.nodes (s.stratum + Module.finrank ℝ s.K) := by
  haveI : FiniteDimensional ℝ s.K := hIdx.1
  let kEquiv : s.K ≃ₗ[ℝ] (Fin (Module.finrank ℝ s.K) → ℝ) :=
    (Module.finBasis ℝ s.K).equivFun
  let realProdEquiv : ((Fin s.stratum → ℝ) × (Fin (Module.finrank ℝ s.K) → ℝ)) ≃ₗ[ℝ]
      (Fin (s.stratum + Module.finrank ℝ s.K) → ℝ) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun v => (fun i => v (Fin.castAdd _ i), fun j => v (Fin.natAdd _ j))
      map_add' := fun p q => by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      map_smul' := fun c p => by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      left_inv := fun p => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun v => by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  let lin : s.Q ≃ₗ[ℝ] AN.GWChartParameters s.nodes (s.stratum + Module.finrank ℝ s.K) :=
    (prodAssocEquiv (Fin s.nodes → ℂ) (Fin s.stratum → ℝ) s.K).trans
      (prodMapEquiv (LinearEquiv.refl ℝ (Fin s.nodes → ℂ))
        ((prodMapEquiv (LinearEquiv.refl ℝ (Fin s.stratum → ℝ)) kEquiv).trans
          realProdEquiv))
  exact lin.toContinuousLinearEquiv

lemma gwChartEquivOfIndex_fst {s : Family B Z} {d : ℕ} {m : ℤ} (hIdx : s.Index d m) (q : s.Q) :
    (gwChartEquivOfIndex hIdx q).1 = q.1.1 := rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Conclude.SourceProduct
