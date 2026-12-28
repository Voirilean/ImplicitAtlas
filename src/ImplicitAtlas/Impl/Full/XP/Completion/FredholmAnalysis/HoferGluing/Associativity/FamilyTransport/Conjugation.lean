import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocSplit
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality.Basic

/-!
# Conjugation naturality of `stabilizationScalar`

Proves the second conjunct of `TripleFamilyTransportStep` (Pardon arXiv:1309.2370v6, §C.13.2,
p. 193): conjugating a Fredholm operator `D` by continuous linear equivalences `e : W₁ ≃L[ℝ] W`
and `f : Y₁ ≃L[ℝ] Y` and matching stabilizations `L₁, L₂` via `u : Aux n₁ ≃ₗ[ℝ] Aux n₂` with
`f (L₁ a) = L₂ (u a)` intertwines `Conjugation.orientation` with the unit vectors of
`stabilizationScalar`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality

/-- Conjugation naturality of `stabilizationScalar` under `Conjugation.orientation`. -/
theorem stabilizationScalar_conj
    {W₁ Y₁ W Y : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W₁ →L[ℝ] Y₁) (hD : fredholmCondition D) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y)
    (c : Conjugation D e f) {n₁ n₂ : ℕ} (L₁ : Aux n₁ →ₗ[ℝ] Y₁) (L₂ : Aux n₂ →ₗ[ℝ] Y)
    (hs₁ : Function.Surjective (stabilizedValue D L₁))
    (hs₂ : Function.Surjective (stabilizedValue (conjugated D e f) L₂))
    (u : Aux n₁ ≃ₗ[ℝ] Aux n₂) (hu : ∀ a, f (L₁ a) = L₂ (u a))
    (k₁ : DetFrame.Frame (stabilizedKernel D L₁)) (f₁ : DetFrame.Frame (Aux n₁))
    (φ : fredholmOrientation D) :
    (c.orientation D e f hD φ).val
      ((stabilizationScalar (conjugated D e f) c.fredholm L₂ hs₂
          (DetFrame.push k₁ (stabilizedKernelConj D e f L₁ L₂ u hu))
          (DetFrame.push f₁ u)).symm 1)
      = φ.val ((stabilizationScalar D hD L₁ hs₁ k₁ f₁).symm 1) := by
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  let a₀ : DetFrame.Frame (operatorKernel D) := Module.finBasis ℝ (operatorKernel D)
  let b₀ : DetFrame.Frame (operatorCokernel D) := Module.finBasis ℝ (operatorCokernel D)
  let T : determinantModel D ≃ₗ[ℝ] determinantModel (conjugated D e f) :=
    DetFrame.transport a₀ b₀ c.ker c.coker
  let v : stabilizedKernel D L₁ ≃ₗ[ℝ] stabilizedKernel (conjugated D e f) L₂ :=
    stabilizedKernelConj D e f L₁ L₂ u hu
  have hincl : ∀ a : operatorKernel D,
      v (stabilizationInclusion D L₁ a) =
        stabilizationInclusion (conjugated D e f) L₂ (c.ker a) := by
    intro a
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change u 0 = 0
      exact map_zero u
    · change e a.val = (c.ker a).val
      exact (c.ker_apply a).symm
  have hproj : ∀ k : stabilizedKernel D L₁,
      u (stabilizationProjection D L₁ k) =
        stabilizationProjection (conjugated D e f) L₂ (v k) :=
    fun _ => rfl
  have hbd : ∀ a : Aux n₁,
      c.coker (stabilizationBoundary D L₁ a) =
        stabilizationBoundary (conjugated D e f) L₂ (u a) := by
    intro a
    change c.coker ((LinearMap.range D.toLinearMap).mkQ (L₁ a)) =
      (LinearMap.range (conjugated D e f).toLinearMap).mkQ (L₂ (u a))
    rw [c.coker_apply, hu]
  let x : determinantModel D := (stabilizationScalar D hD L₁ hs₁ k₁ f₁).symm 1
  have hnat := chartNaturality_spec D L₁ hD hs₁ (conjugated D e f) L₂ c.fredholm hs₂
    c.ker v u c.coker hincl hproj hbd a₀ k₁ f₁ b₀ x
  have hval :
      stabilizationScalar (conjugated D e f) c.fredholm L₂ hs₂
        (DetFrame.push k₁ v) (DetFrame.push f₁ u) (T x) = 1 := by
    unfold stabilizationScalar
    rw [LinearEquiv.trans_apply, hnat]
    change DetFrame.coord (DetFrame.push k₁ v) (DetFrame.push f₁ u)
      (DetFrame.transport k₁ f₁ v u (stabilizationChart D L₁ hD hs₁ x)) = 1
    simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact (stabilizationScalar D hD L₁ hs₁ k₁ f₁).apply_symm_apply 1
  have hsymm :
      (stabilizationScalar (conjugated D e f) c.fredholm L₂ hs₂
        (DetFrame.push k₁ v) (DetFrame.push f₁ u)).symm 1 = T x :=
    (LinearEquiv.symm_apply_eq _).mpr hval.symm
  change φ.val (T.symm ((stabilizationScalar (conjugated D e f) c.fredholm L₂ hs₂
    (DetFrame.push k₁ v) (DetFrame.push f₁ u)).symm 1)) = φ.val x
  rw [hsymm, T.symm_apply_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport
