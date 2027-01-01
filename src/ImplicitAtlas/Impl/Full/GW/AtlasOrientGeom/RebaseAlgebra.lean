import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.DetSign
import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.AnchorTransport
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.Naturality.Main
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign.ComplexLinear

/-!
# Determinant & Sign Algebra for `ModelAt.rebase` (Parameterized by `RebaseFormula`)

Establishes the block-determinant formulas (`det_prodMap`, `det_first`, `det_rebaseCoeff`,
`det_adjust_pos`, `det_shear_one`) and the resulting sign identities (`modelAt_rebase_sign`,
`aligned_value_eq`, `modelAt_change_sign`, `actModelAt_sign`) parameterized by `RebaseFormula`
(which will be instantiated by merged `XT3_GW_REG_SMOOTH_ORIENT_SIGN_REBASE` in `Main.lean`,
without re-proving `SIGN_REBASE` here).
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

/-- Contract of `XT3_GW_REG_SMOOTH_ORIENT_SIGN_REBASE` (passed as an argument until `Main.lean`). -/
abbrev RebaseFormula : Prop :=
  ∀ {m d : ℕ} (a : ModelAt m d) (F : Q m d ≃ₗ[ℝ] Q m d),
    (a.rebase F).value = EL.orientationRayValue a.value (LinearMap.det F.toLinearMap)

/-- Determinant of a product of two linear endomorphisms over `ℝ`. -/
theorem det_prodMap {A B : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    (f : A →ₗ[ℝ] A) (g : B →ₗ[ℝ] B) :
    LinearMap.det (LinearMap.prodMap f g) = LinearMap.det f * LinearMap.det g := by
  classical
  let bA := Module.finBasis ℝ A
  let bB := Module.finBasis ℝ B
  rw [← LinearMap.det_toMatrix (bA.prod bB), ← LinearMap.det_toMatrix bA,
    ← LinearMap.det_toMatrix bB]
  have hM : LinearMap.toMatrix (bA.prod bB) (bA.prod bB) (LinearMap.prodMap f g) =
      Matrix.fromBlocks (LinearMap.toMatrix bA bA f) 0 0 (LinearMap.toMatrix bB bB g) := by
    ext i j
    cases i with
    | inl i => cases j with
      | inl j => simp [LinearMap.toMatrix_apply, Basis.prod_apply]
      | inr j => simp [LinearMap.toMatrix_apply, Basis.prod_apply]
    | inr i => cases j with
      | inl j => simp [LinearMap.toMatrix_apply, Basis.prod_apply]
      | inr j => simp [LinearMap.toMatrix_apply, Basis.prod_apply]
  rw [hM, Matrix.det_fromBlocks_zero₂₁]

theorem det_first {m d : ℕ} (L : Par m ≃ₗ[ℝ] Par m) :
    LinearMap.det (first L d).toLinearMap = LinearMap.det L.toLinearMap := by
  have h : (first L d).toLinearMap =
      LinearMap.prodMap L.toLinearMap (LinearMap.id : (Marks × Par d) →ₗ[ℝ] (Marks × Par d)) := rfl
  rw [h, det_prodMap, LinearMap.det_id, mul_one]

theorem det_rebaseCoeff {m d : ℕ} (R : Par d ≃ₗ[ℝ] Par d) :
    LinearMap.det (rebaseCoeff m R).toLinearMap = LinearMap.det R.toLinearMap := by
  have h : (rebaseCoeff m R).toLinearMap =
      LinearMap.prodMap (LinearMap.id : Par m →ₗ[ℝ] Par m)
        (LinearMap.prodMap (LinearMap.id : Marks →ₗ[ℝ] Marks) R.toLinearMap) := rfl
  rw [h, det_prodMap, det_prodMap, LinearMap.det_id, LinearMap.det_id, one_mul, one_mul]

theorem det_adjust_pos {m d : ℕ} (A : Marks ≃ₗ[ℂ] Marks) :
    0 < LinearMap.det (adjust m d A).toLinearMap := by
  have h : (adjust m d A).toLinearMap =
      LinearMap.prodMap (LinearMap.id : Par m →ₗ[ℝ] Par m)
        (LinearMap.prodMap (A.toLinearMap.restrictScalars ℝ) (LinearMap.id : Par d →ₗ[ℝ] Par d)) := rfl
  rw [h, det_prodMap, det_prodMap, LinearMap.det_id, LinearMap.det_id, one_mul, mul_one]
  exact det_restrictScalars_complex_pos A

/-- Any shear `I + S` with `S² = 0` on `Q m d` has real determinant `1`. -/
theorem det_shear_one {m d : ℕ} (S : Q m d →ₗ[ℝ] Q m d) (hS : ∀ v, S (S v) = 0) :
    LinearMap.det (shear S hS 1).toLinearMap = 1 := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker S)
  let e : (↥(LinearMap.ker S) × ↥W) ≃ₗ[ℝ] Q m d :=
    Submodule.prodEquivOfIsCompl (LinearMap.ker S) W hW
  let T : (↥(LinearMap.ker S) × ↥W) →ₗ[ℝ] (↥(LinearMap.ker S) × ↥W) :=
    e.symm.toLinearMap ∘ₗ (shear S hS 1).toLinearMap ∘ₗ e.toLinearMap
  have hdet : LinearMap.det (shear S hS 1).toLinearMap = LinearMap.det T :=
    (LinearMap.det_conj (shear S hS 1).toLinearMap e.symm).symm
  rw [hdet]
  have hT_apply : ∀ (k : ↥(LinearMap.ker S)) (w : ↥W),
      T (k, w) = (k + ⟨S w.1, hS w.1⟩, w) := by
    intro k w
    apply e.injective
    change e (e.symm ((shear S hS 1) (e (k, w)))) = e (k + ⟨S w.1, hS w.1⟩, w)
    rw [e.apply_symm_apply]
    change (k.1 + w.1) + (1 : ℝ) • S (k.1 + w.1) = (k.1 + S w.1) + w.1
    rw [one_smul, map_add, LinearMap.mem_ker.mp k.2, zero_add]
    abel
  let bK := Module.finBasis ℝ ↥(LinearMap.ker S)
  let bW := Module.finBasis ℝ ↥W
  rw [← LinearMap.det_toMatrix (bK.prod bW)]
  let B : Matrix (Fin (Module.finrank ℝ ↥(LinearMap.ker S)))
      (Fin (Module.finrank ℝ ↥W)) ℝ :=
    fun i j => bK.repr ⟨S (bW j).1, hS (bW j).1⟩ i
  have hTk : ∀ j, T (bK j, 0) = (bK j, 0) := fun j => by
    rw [hT_apply]
    exact Prod.ext (Subtype.ext (by simp)) rfl
  have hTw : ∀ j, T (0, bW j) = (⟨S (bW j).1, hS (bW j).1⟩, bW j) := fun j => by
    rw [hT_apply, zero_add]
  have hM : LinearMap.toMatrix (bK.prod bW) (bK.prod bW) T = Matrix.fromBlocks 1 B 0 1 := by
    ext i j
    cases i with
    | inl i => cases j with
      | inl j =>
        simp only [LinearMap.toMatrix_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
          LinearMap.coe_inl, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, hTk,
          Basis.prod_repr_inl, Basis.repr_self, Finsupp.single_apply, eq_comm]
      | inr j =>
        simp only [LinearMap.toMatrix_apply, Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
          LinearMap.coe_inr, Matrix.fromBlocks_apply₁₂, B, hTw, Basis.prod_repr_inl]
    | inr i => cases j with
      | inl j =>
        simp only [LinearMap.toMatrix_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
          LinearMap.coe_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hTk,
          Basis.prod_repr_inr, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      | inr j =>
        simp only [LinearMap.toMatrix_apply, Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
          LinearMap.coe_inr, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, hTw,
          Basis.prod_repr_inr, Basis.repr_self, Finsupp.single_apply, eq_comm]
  rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

theorem modelAt_value_eq_one_or_neg_one {m d : ℕ} (a : ModelAt m d) :
    a.value = 1 ∨ a.value = -1 := by
  haveI : Module.Finite ℝ (determinantModel a.M.D) :=
    Module.Finite.of_injective a.axis.toLinearMap a.axis.injective
  have hfr : Module.finrank ℝ (determinantModel a.M.D) = 1 :=
    a.axis.finrank_eq.trans (Module.finrank_self ℝ)
  have hv : a.axis.symm 1 ≠ 0 := fun h =>
    one_ne_zero (a.axis.symm.injective (h.trans (map_zero _).symm))
  let ev : integralOrientation (determinantModel a.M.D) ≃ₗ[ℤ] ℤ :=
    orientationEvalEquiv hfr (a.axis.symm 1) hv
  let φ : ℤ ≃ₗ[ℤ] ℤ := a.generator.trans ev
  have h1 : φ (φ.symm 1) = 1 := φ.apply_symm_apply 1
  have hmul : a.value * φ.symm 1 = 1 := by
    have hsm := φ.map_smul (φ.symm 1) (1 : ℤ)
    simp only [smul_eq_mul, mul_one] at hsm
    rw [h1] at hsm
    have hφ1 : φ 1 = a.value := rfl
    rw [hφ1] at hsm
    linarith
  exact Int.eq_one_or_neg_one_of_mul_eq_one hmul

theorem modelAt_rebase_sign (hRebase : RebaseFormula) {m d : ℕ} (a : ModelAt m d)
    (F : Q m d ≃ₗ[ℝ] Q m d) :
    (a.rebase F).sign = detSign (LinearMap.det F.toLinearMap) * a.sign := by
  have hdet_ne : LinearMap.det F.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' F).ne_zero
  have hval := hRebase a F
  unfold ModelAt.sign
  rw [hval]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · rw [detSign_neg hneg]
    have hray : EL.orientationRayValue a.value (LinearMap.det F.toLinearMap) = -a.value := by
      simp [EL.orientationRayValue, hneg, not_lt.mpr hneg.le]
    rw [hray]
    rcases modelAt_value_eq_one_or_neg_one a with hv | hv <;> simp [hv]
  · rw [detSign_pos hpos, one_mul]
    have hray : EL.orientationRayValue a.value (LinearMap.det F.toLinearMap) = a.value := by
      simp [EL.orientationRayValue, hpos]
    rw [hray]

theorem aligned_value_eq (hRebase : RebaseFormula) {m d : ℕ} {a b : ModelAt m d}
    (h : Aligned a b) : a.value = b.value := by
  obtain ⟨A, B, S, hS, _, _, hId⟩ := h
  have hnat := AtlasRegularity.SmoothOrientSign.Naturality.Main.proved a _ hId
  rw [hnat, hRebase, hRebase, hRebase]
  simp only [EL.orientationRayValue, det_adjust_pos A, ↓reduceIte,
    det_shear_one (markLift d B) (markLift_sq d B), det_shear_one S hS, one_pos]

theorem modelAt_change_sign (hRebase : RebaseFormula) {m d : ℕ} (a : ModelAt m d)
    (L : Par m ≃ₗ[ℝ] Par m) :
    (a.change L).sign = detSign (LinearMap.det L.toLinearMap) * a.sign := by
  change (a.rebase (first L d)).sign = _
  rw [modelAt_rebase_sign hRebase a (first L d), det_first]

theorem actModelAt_sign (hRebase : RebaseFormula)
    {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    (a : ModelAt m (Module.finrank ℝ (Coeff α)))
    (coeffBasis : Par (Module.finrank ℝ (Coeff α)) ≃ₗ[ℝ] Coeff α)
    (γ : ThickenedMap.Gamma α) :
    (actModelAt a coeffBasis γ).sign =
      detSign (LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap) * a.sign := by
  unfold actModelAt
  rw [modelAt_rebase_sign hRebase, det_rebaseCoeff]
  have hconj : (coeffParEquiv coeffBasis γ).toLinearMap =
      coeffBasis.symm.toLinearMap ∘ₗ (ChartEquivariance.actCoeff γ).toLinearMap ∘ₗ
        coeffBasis.symm.symm.toLinearMap := rfl
  have hdet_symm : LinearMap.det (coeffParEquiv coeffBasis γ).symm.toLinearMap =
      (LinearMap.det (ChartEquivariance.actCoeff γ).toLinearMap)⁻¹ := by
    have hprod : LinearMap.det (coeffParEquiv coeffBasis γ).toLinearMap *
        LinearMap.det (coeffParEquiv coeffBasis γ).symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have : (coeffParEquiv coeffBasis γ).toLinearMap.comp
          (coeffParEquiv coeffBasis γ).symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [this, LinearMap.det_id]
    rw [hconj, LinearMap.det_conj] at hprod
    exact eq_inv_of_mul_eq_one_right hprod
  rw [hdet_symm, detSign_inv (LinearEquiv.isUnit_det' (ChartEquivariance.actCoeff γ)).ne_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end
