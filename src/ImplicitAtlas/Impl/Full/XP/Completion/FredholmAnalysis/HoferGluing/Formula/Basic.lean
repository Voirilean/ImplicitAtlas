import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic

/-!
# C.13.5: existence and uniqueness of the kernel-gluing orientation isomorphism

For any gluing diagram `d`, stabilization `S`, and kernel isomorphism `κ`, there is a
unique orientation isomorphism `Φ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation`
satisfying `FloerGluingFormula d S κ Φ` (Pardon arXiv:1309.2370v6, (C.13.5), p.193).

The proof chooses reference kernel and auxiliary frames, obtains the isomorphism from the
signed three-line comparison (`signedLine`), and checks that the frame-change determinants
in `stabilizationScalar` and `joinedFrame` cancel exactly (the relative sign of
`stabilizationScalar` and `joinedFrame` under a change of kernel and auxiliary frames).
-/

noncomputable section

open scoped TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core

section AuxLemmas

variable {A : Type} [AddCommGroup A] [Module ℝ A]

/-- The determinant of a change of frames is nonzero. -/
theorem det_frame_ne_zero (p q : DetFrame.Frame A) : p.det q ≠ 0 := by
  intro h0
  have h := det_frame_swap p q
  rw [h0, zero_mul] at h
  exact zero_ne_one h

/-- `s⁻¹ 1` is nonzero for a linear equivalence `s : V ≃ ℝ`. -/
theorem symm_one_ne_zero {V : Type} [AddCommGroup V] [Module ℝ V]
    (s : V ≃ₗ[ℝ] ℝ) : s.symm 1 ≠ 0 := by
  intro h
  have h' : (1 : ℝ) = 0 := s.symm.injective (by rw [h, map_zero])
  exact one_ne_zero h'

/-- If `s' = λ • s` pointwise with `λ ≠ 0`, then the preimage of `1` scales by `λ⁻¹`. -/
theorem linearEquiv_symm_one_of_apply_eq {V : Type} [AddCommGroup V] [Module ℝ V]
    (s s' : V ≃ₗ[ℝ] ℝ) (c : ℝ) (hc : c ≠ 0) (h : ∀ y, s' y = c * s y) :
    s'.symm 1 = c⁻¹ • s.symm 1 := by
  apply s'.injective
  rw [h (c⁻¹ • s.symm 1), s'.apply_symm_apply, map_smul, s.apply_symm_apply]
  simp [hc]

section FrameChange

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Change of frames for the stabilization coordinate. -/
theorem stabilizationScalar_frameChange {n : ℕ} (D : W →L[ℝ] Y) (h : fredholmCondition D)
    (L : Aux n →ₗ[ℝ] Y) (hs : Function.Surjective (stabilizedValue D L))
    (k k' : DetFrame.Frame (stabilizedKernel D L)) (f f' : DetFrame.Frame (Aux n))
    (y : determinantModel D) :
    stabilizationScalar D h L hs k' f' y =
      (k'.det k * f.det f') * stabilizationScalar D h L hs k f y := by
  haveI : FiniteDimensional ℝ (stabilizedKernel D L) := stabilized_finite D L h
  rw [stabilizationScalar, LinearEquiv.trans_apply, stabilizationScalar, LinearEquiv.trans_apply]
  exact coord_frameChange k k' f f' (stabilizationChart D L h hs y)

/-- The unit vector attached to a stabilization frame scales by the inverse determinant
under a change of kernel and auxiliary frames. -/
theorem stabilizationScalar_symm_one_frameChange {n : ℕ} (D : W →L[ℝ] Y) (h : fredholmCondition D)
    (L : Aux n →ₗ[ℝ] Y) (hs : Function.Surjective (stabilizedValue D L))
    (k k' : DetFrame.Frame (stabilizedKernel D L)) (f f' : DetFrame.Frame (Aux n)) :
    (stabilizationScalar D h L hs k' f').symm 1 =
      (k'.det k * f.det f')⁻¹ • (stabilizationScalar D h L hs k f).symm 1 :=
  linearEquiv_symm_one_of_apply_eq _ _ _
    (mul_ne_zero (det_frame_ne_zero k' k) (det_frame_ne_zero f f'))
    (fun y => stabilizationScalar_frameChange D h L hs k k' f f' y)

end FrameChange

end AuxLemmas

/-- C.13.5: for any gluing diagram, stabilization and kernel isomorphism there is a unique
orientation isomorphism satisfying `FloerGluingFormula`. -/
theorem proved : FloerGluingFormulaUnique := by
  unfold FloerGluingFormulaUnique
  intro T p q r k δ m₁ m₂ d S κ
  haveI hK₁ : FiniteDimensional ℝ (stabilizedKernel m₁.op S.L₁) :=
    stabilized_finite m₁.op S.L₁ m₁.fredholm
  haveI hK₂ : FiniteDimensional ℝ (stabilizedKernel m₂.op S.L₂) :=
    stabilized_finite m₂.op S.L₂ m₂.fredholm
  haveI hK₃ : FiniteDimensional ℝ (stabilizedKernel d.glued.op S.L₃) :=
    stabilized_finite d.glued.op S.L₃ d.glued.fredholm
  have hfr₁ : Module.finrank ℝ (determinantModel m₁.op) = 1 :=
    determinantModel_finrank m₁.op m₁.fredholm
  have hfr₂ : Module.finrank ℝ (determinantModel m₂.op) = 1 :=
    determinantModel_finrank m₂.op m₂.fredholm
  have hfr₃ : Module.finrank ℝ (determinantModel d.glued.op) = 1 :=
    determinantModel_finrank d.glued.op d.glued.fredholm
  haveI : FiniteDimensional ℝ (determinantModel m₁.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr₁]; exact one_pos)
  haveI : FiniteDimensional ℝ (determinantModel m₂.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr₂]; exact one_pos)
  haveI : FiniteDimensional ℝ (determinantModel d.glued.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr₃]; exact one_pos)
  let k₁₀ : DetFrame.Frame (stabilizedKernel m₁.op S.L₁) := Module.finBasis ℝ _
  let f₁₀ : DetFrame.Frame (Aux S.n₁) := Module.finBasis ℝ _
  let k₂₀ : DetFrame.Frame (stabilizedKernel m₂.op S.L₂) := Module.finBasis ℝ _
  let f₂₀ : DetFrame.Frame (Aux S.n₂) := Module.finBasis ℝ _
  let v₁ : determinantModel m₁.op :=
    (stabilizationScalar m₁.op m₁.fredholm S.L₁ S.surj₁ k₁₀ f₁₀).symm 1
  let v₂ : determinantModel m₂.op :=
    (stabilizationScalar m₂.op m₂.fredholm S.L₂ S.surj₂ k₂₀ f₂₀).symm 1
  let v₃ : determinantModel d.glued.op :=
    (stabilizationScalar d.glued.op d.glued.fredholm S.L₃ S.surj₃
      (joinedFrame κ k₁₀ k₂₀) (joinedFrame S.e f₁₀ f₂₀)).symm 1
  have hv₁ : v₁ ≠ 0 := symm_one_ne_zero _
  have hv₂ : v₂ ≠ 0 := symm_one_ne_zero _
  have hv₃ : v₃ ≠ 0 := symm_one_ne_zero _
  let σ : ℤ := (-1 : ℤ) ^
    ((Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + S.n₁) * S.n₂)
  have hσ : σ * σ = 1 := by
    dsimp only [σ]
    rw [← pow_add]
    have h2 : (Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + S.n₁) * S.n₂ +
        (Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + S.n₁) * S.n₂ =
        2 * ((Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + S.n₁) * S.n₂) := by ring
    rw [h2, pow_mul]
    norm_num
  have hσ_real : (σ : ℝ) = (-1 : ℝ) ^
      ((Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) + S.n₁) * S.n₂) := by
    dsimp only [σ]
    push_cast
    rfl
  obtain ⟨m, hm, hm_uniq⟩ := signedLine hfr₁ hfr₂ hfr₃ v₁ hv₁ v₂ hv₂ v₃ hv₃ σ hσ
  refine ⟨m, ?_, ?_⟩
  · intro k₁ f₁ k₂ f₂ x₁ x₂
    let a₁ : ℝ := k₁.det k₁₀ * f₁₀.det f₁
    let a₂ : ℝ := k₂.det k₂₀ * f₂₀.det f₂
    have ha₁ : a₁ ≠ 0 :=
      mul_ne_zero (det_frame_ne_zero k₁ k₁₀) (det_frame_ne_zero f₁₀ f₁)
    have ha₂ : a₂ ≠ 0 :=
      mul_ne_zero (det_frame_ne_zero k₂ k₂₀) (det_frame_ne_zero f₂₀ f₂)
    let t : ℝ := a₁⁻¹
    let u : ℝ := a₂⁻¹
    have h1 : (stabilizationScalar m₁.op m₁.fredholm S.L₁ S.surj₁ k₁ f₁).symm 1 = t • v₁ := by
      dsimp only [t]
      exact stabilizationScalar_symm_one_frameChange m₁.op m₁.fredholm S.L₁ S.surj₁
        k₁₀ k₁ f₁₀ f₁
    have h2 : (stabilizationScalar m₂.op m₂.fredholm S.L₂ S.surj₂ k₂ f₂).symm 1 = u • v₂ := by
      dsimp only [u]
      exact stabilizationScalar_symm_one_frameChange m₂.op m₂.fredholm S.L₂ S.surj₂
        k₂₀ k₂ f₂₀ f₂
    have h3 : (stabilizationScalar d.glued.op d.glued.fredholm S.L₃ S.surj₃
        (joinedFrame κ k₁ k₂) (joinedFrame S.e f₁ f₂)).symm 1 = (t * u) • v₃ := by
      have hbase := stabilizationScalar_symm_one_frameChange d.glued.op d.glued.fredholm S.L₃
        S.surj₃ (joinedFrame κ k₁₀ k₂₀) (joinedFrame κ k₁ k₂)
        (joinedFrame S.e f₁₀ f₂₀) (joinedFrame S.e f₁ f₂)
      have hker : (joinedFrame κ k₁ k₂).det (joinedFrame κ k₁₀ k₂₀) =
          k₁.det k₁₀ * k₂.det k₂₀ := joinedFrame_det κ k₁ k₁₀ k₂ k₂₀
      have haux : (joinedFrame S.e f₁₀ f₂₀).det (joinedFrame S.e f₁ f₂) =
          f₁₀.det f₁ * f₂₀.det f₂ := joinedFrame_det S.e f₁₀ f₁ f₂₀ f₂
      have hprod :
          ((joinedFrame κ k₁ k₂).det (joinedFrame κ k₁₀ k₂₀)) *
            ((joinedFrame S.e f₁₀ f₂₀).det (joinedFrame S.e f₁ f₂)) = a₁ * a₂ := by
        rw [hker, haux]
        dsimp only [a₁, a₂]
        ring
      rw [hbase, hprod, mul_inv_rev]
      dsimp only [t, u]
      rw [mul_comm a₂⁻¹ a₁⁻¹]
    rw [h1, h2, h3]
    have hZ := hm t u x₁ x₂
    rw [hZ]
    push_cast
    rw [hσ_real]
    ring
  · intro Φ hΦ
    apply hm_uniq Φ
    intro x₁ x₂
    have h := hΦ k₁₀ f₁₀ k₂₀ f₂₀ x₁ x₂
    apply Int.cast_injective (α := ℝ)
    rw [h]
    push_cast
    rw [hσ_real]
    ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
