import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit
import ImplicitAtlas.Specs.Full.EL.EllipticLocal

/-!
# Coordinate bridge `PlaneCoord ≃L[ℝ] ℂ`, scalar/vector `∂̄`, and real-pairing dual frame
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.NodalIndex
open scoped Topology

/-- Continuous `ℝ`-linear equivalence `PlaneCoord ≃L[ℝ] ℂ`, `y ↦ y 0 + i y 1`. -/
def planeToC : PlaneCoord ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse
    { toFun := fun y => ⟨y 0, y 1⟩
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun r x => by apply Complex.ext <;> simp
      cont := by
        change Continuous (fun y : PlaneCoord => (⟨y 0, y 1⟩ : ℂ))
        have h : (fun y : PlaneCoord => (⟨y 0, y 1⟩ : ℂ)) =
            fun y => ((y 0 : ℝ) : ℂ) + ((y 1 : ℝ) : ℂ) * Complex.I := by
          funext y; apply Complex.ext <;> simp
        rw [h]
        exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add
          ((Complex.continuous_ofReal.comp (continuous_apply 1)).mul continuous_const) }
    { toFun := fun z => ![z.re, z.im]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun r z => by ext i; fin_cases i <;> simp
      cont := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact Complex.continuous_re
        · exact Complex.continuous_im }
    (fun y => by ext i; fin_cases i <;> simp)
    (fun z => by apply Complex.ext <;> simp)

@[simp] lemma planeToC_apply (y : PlaneCoord) : planeToC y = ⟨y 0, y 1⟩ := rfl

@[simp] lemma planeToC_symm_apply (z : ℂ) : planeToC.symm z = ![z.re, z.im] := rfl

@[simp] lemma planeToC_planeDir_zero : planeToC (planeDir 0) = 1 := by
  apply Complex.ext <;> simp [planeDir]

@[simp] lemma planeToC_planeDir_one : planeToC (planeDir 1) = Complex.I := by
  apply Complex.ext <;> simp [planeDir]

@[simp] lemma planeToC_symm_one : planeToC.symm 1 = planeDir 0 := by
  ext i; fin_cases i <;> simp [planeDir]

@[simp] lemma planeToC_symm_I : planeToC.symm Complex.I = planeDir 1 := by
  ext i; fin_cases i <;> simp [planeDir]

/-- Scalar `∂̄` on `PlaneCoord`: `∂̄ u = ½ (∂₀ u + i ∂₁ u)`. -/
def dbarScalar (u : PlaneCoord → ℂ) (y : PlaneCoord) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ u y (planeDir 0) + Complex.I * fderiv ℝ u y (planeDir 1))

/-- Componentwise `∂̄` for `ℂⁿ`-valued functions on `PlaneCoord`. -/
def dbarVec {n : ℕ} (u : PlaneCoord → (Fin n → ℂ)) (y : PlaneCoord) (j : Fin n) : ℂ :=
  dbarScalar (fun x => u x j) y

lemma dbarScalar_eq_zero_of_holomorphic {u : PlaneCoord → ℂ} {y : PlaneCoord}
    (hu : DifferentiableAt ℂ (fun z => u (planeToC.symm z)) (planeToC y)) :
    dbarScalar u y = 0 := by
  have hre : HasFDerivAt (fun z => u (planeToC.symm z))
      ((fderiv ℂ (fun z => u (planeToC.symm z)) (planeToC y)).restrictScalars ℝ) (planeToC y) :=
    hu.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt u
      (((fderiv ℂ (fun z => u (planeToC.symm z)) (planeToC y)).restrictScalars ℝ).comp
        planeToC.toContinuousLinearMap) y := by
    have h := hre.comp y (planeToC : PlaneCoord →L[ℝ] ℂ).hasFDerivAt
    have heq : (fun z => u (planeToC.symm z)) ∘ planeToC = u := by
      funext x; exact congrArg u (planeToC.symm_apply_apply x)
    rwa [heq] at h
  rw [dbarScalar, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearEquiv.coe_coe, planeToC_planeDir_zero, planeToC_planeDir_one]
  have hI : fderiv ℂ (fun z => u (planeToC.symm z)) (planeToC y) Complex.I =
      Complex.I * fderiv ℂ (fun z => u (planeToC.symm z)) (planeToC y) 1 := by
    have := (fderiv ℂ (fun z => u (planeToC.symm z)) (planeToC y)).map_smul Complex.I (1 : ℂ)
    simpa only [smul_eq_mul, mul_one] using this
  rw [hI]
  ring_nf
  simp [Complex.I_sq]

lemma differentiableAt_of_dbarScalar_eq_zero {u : PlaneCoord → ℂ} {y : PlaneCoord}
    (hu : DifferentiableAt ℝ u y) (hcr : dbarScalar u y = 0) :
    DifferentiableAt ℂ (fun z => u (planeToC.symm z)) (planeToC y) := by
  have hsymm_fd : HasFDerivAt (fun z : ℂ => planeToC.symm z)
      planeToC.symm.toContinuousLinearMap (planeToC y) :=
    planeToC.symm.toContinuousLinearMap.hasFDerivAt
  have hf : HasFDerivAt (fun z => u (planeToC.symm z))
      ((fderiv ℝ u y).comp planeToC.symm.toContinuousLinearMap) (planeToC y) := by
    have h := (show HasFDerivAt u (fderiv ℝ u y) (planeToC.symm (planeToC y)) by
      rw [planeToC.symm_apply_apply]; exact hu.hasFDerivAt).comp (planeToC y) hsymm_fd
    exact h
  have hsum : fderiv ℝ u y (planeDir 0) + Complex.I * fderiv ℝ u y (planeDir 1) = 0 := by
    unfold dbarScalar at hcr
    have hne : (1 / 2 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hcr).resolve_left hne
  have h1 : fderiv ℝ u y (planeDir 1) = Complex.I * fderiv ℝ u y (planeDir 0) := by
    calc fderiv ℝ u y (planeDir 1)
        = -Complex.I * (Complex.I * fderiv ℝ u y (planeDir 1)) := by
            rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I * (-(fderiv ℝ u y (planeDir 0))) := by
            congr 1; linear_combination hsum
      _ = Complex.I * fderiv ℝ u y (planeDir 0) := by ring
  set a : ℂ := fderiv ℝ u y (planeDir 0)
  have hL : (fderiv ℝ u y).comp planeToC.symm.toContinuousLinearMap =
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ := by
    ext z
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    have hsymm_z : planeToC.symm z = z.re • planeDir 0 + z.im • planeDir 1 := by
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, planeToC_symm_one, planeToC_symm_I]
    change fderiv ℝ u y (planeToC.symm z) = z * a
    rw [hsymm_z, map_add, map_smul, map_smul, h1]
    conv_rhs => rw [hz]
    simp only [Complex.real_smul]
    ring
  rw [hL] at hf
  have hfC : HasFDerivAt (fun z => u (planeToC.symm z))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a) (planeToC y) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
    exact hf
  exact hfC.differentiableAt

lemma dbarScalar_mul {f g : PlaneCoord → ℂ} {y : PlaneCoord}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    dbarScalar (fun x => f x * g x) y = dbarScalar f y * g y + f y * dbarScalar g y := by
  have hprod : fderiv ℝ (fun x => f x * g x) y =
      f y • fderiv ℝ g y + g y • fderiv ℝ f y := by
    have h := hf.hasFDerivAt.mul hg.hasFDerivAt
    simpa [add_comm] using h.fderiv
  unfold dbarScalar
  rw [hprod]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The real-pairing dual frame `E^* : (Fin n → ℂ) →ₗ[ℝ] (ι → ℝ)` of `E : (Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)`,
characterized by `∑ i, E u i * dualFrame E w i = (∑ j, u j * w j).re`. -/
def dualFrame {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (E : (Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)) : (Fin n → ℂ) →ₗ[ℝ] (ι → ℝ) where
  toFun w i := (∑ j : Fin n, E.symm (Pi.single i 1) j * w j).re
  map_add' w₁ w₂ := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r w := by
    ext i
    change (∑ j : Fin n, E.symm (Pi.single i 1) j * ((r : ℂ) * w j)).re =
      r * (∑ j : Fin n, E.symm (Pi.single i 1) j * w j).re
    have h : (∑ j : Fin n, E.symm (Pi.single i 1) j * ((r : ℂ) * w j)) =
        (r : ℂ) * ∑ j : Fin n, E.symm (Pi.single i 1) j * w j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h, Complex.re_ofReal_mul]

lemma sum_mul_dualFrame {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (E : (Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)) (u w : Fin n → ℂ) :
    (∑ i : ι, E u i * dualFrame E w i) = (∑ j : Fin n, u j * w j).re := by
  have hdecomp : E u = ∑ i : ι, E u i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    ext k; simp [Pi.single_apply]
  have hsymm : u = ∑ i : ι, E u i • E.symm (Pi.single i (1 : ℝ) : ι → ℝ) := by
    calc u = E.symm (E u) := (E.symm_apply_apply u).symm
      _ = E.symm (∑ i : ι, E u i • (Pi.single i (1 : ℝ) : ι → ℝ)) := by rw [← hdecomp]
      _ = ∑ i : ι, E u i • E.symm (Pi.single i (1 : ℝ) : ι → ℝ) := by
            rw [map_sum]; simp [map_smul]
  calc ∑ i : ι, E u i * dualFrame E w i
      = ∑ i : ι, E u i * (∑ j : Fin n, E.symm (Pi.single i 1) j * w j).re := rfl
    _ = (∑ i : ι, ∑ j : Fin n, (E u i : ℂ) * (E.symm (Pi.single i 1) j * w j)).re := by
          simp only [Complex.re_sum, Complex.re_ofReal_mul, Finset.mul_sum]
    _ = (∑ j : Fin n, (∑ i : ι, (E u i : ℂ) * E.symm (Pi.single i 1) j) * w j).re := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = (∑ j : Fin n, u j * w j).re := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hj := congrFun hsymm j
          simpa [Finset.sum_apply, Pi.smul_apply, Complex.real_smul] using hj.symm

lemma dualFrame_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (E : (Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)) : Function.Injective (dualFrame E) := by
  intro w₁ w₂ h
  ext j
  have h0 : ∀ u : Fin n → ℂ, (∑ k : Fin n, u k * (w₁ k - w₂ k)).re = 0 := by
    intro u
    have h1 := sum_mul_dualFrame E u w₁
    have h2 := sum_mul_dualFrame E u w₂
    rw [h] at h1
    have hdiff : (∑ k : Fin n, u k * w₁ k).re - (∑ k : Fin n, u k * w₂ k).re = 0 := by
      linarith
    have heq : (∑ k : Fin n, u k * (w₁ k - w₂ k)).re =
        (∑ k : Fin n, u k * w₁ k).re - (∑ k : Fin n, u k * w₂ k).re := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [heq, hdiff]
  have hre := h0 (Pi.single j 1)
  have him := h0 (Pi.single j (-Complex.I))
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Complex.sub_re, Complex.neg_re, Complex.I_mul_re] at hre him
  apply Complex.ext
  · linarith
  · simp only [Complex.sub_im] at him
    linarith

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
