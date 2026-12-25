import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerCovariantDerivative
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Pointwise.Basic

/-!
Pardon, arXiv:1309.2370, C.13.4: the first variation of the unthickened residual along a `C²`
family of maps is the projected tensor, corrected by the target connection.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

open Set Filter ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped Manifold ContDiff Topology

/-- The spatial derivative of a `C²` family is differentiable in the parameter, with derivative
the spatial derivative of the parameter derivative. -/
private theorem hasDerivAt_spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ → ℝ × ℝ → E) (z : ℝ × ℝ) (hU : ContDiffAt ℝ 2 (Function.uncurry U) (0, z)) :
    HasDerivAt (fun r => fderiv ℝ (U r) z)
      (fderiv ℝ (fun w => deriv (fun r => U r w) 0) z) 0 := by
  set G := Function.uncurry U with hG
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), z), ContDiffAt ℝ 2 G p := hU.eventually (by simp)
  have hdiff : ∀ᶠ p in 𝓝 ((0 : ℝ), z), DifferentiableAt ℝ G p :=
    hev.mono fun p hp => hp.differentiableAt (by norm_num)
  have hr : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ G (r, z) :=
    ((continuous_id.prod_mk continuous_const).tendsto (0 : ℝ)).eventually hdiff
  have hw : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ G (0, w) :=
    ((continuous_const.prod_mk continuous_id).tendsto z).eventually hdiff
  have hsp : ∀ (r : ℝ) (w : ℝ × ℝ), DifferentiableAt ℝ G (r, w) →
      fderiv ℝ (U r) w = (fderiv ℝ G (r, w)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) := by
    intro r w hp
    have h := hp.hasFDerivAt.comp w ((hasFDerivAt_const r w).prod (hasFDerivAt_id w))
    exact h.fderiv
  have htime : ∀ w : ℝ × ℝ, DifferentiableAt ℝ G (0, w) →
      deriv (fun r => U r w) 0 = fderiv ℝ G (0, w) (1, 0) := by
    intro w hp
    have h := hp.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) w))
    exact h.deriv
  have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) (0, z)) (0, z) :=
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have ht : HasDerivAt (fun r => fderiv ℝ G (r, z))
      (fderiv ℝ (fderiv ℝ G) (0, z) (1, 0)) 0 :=
    h2.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) z))
  have hD := ht.clm_comp
    (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))
  have hs : HasFDerivAt (fun w => fderiv ℝ G (0, w))
      ((fderiv ℝ (fderiv ℝ G) (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) z :=
    h2.comp z ((hasFDerivAt_const (0 : ℝ) z).prod (hasFDerivAt_id z))
  have hY := (hs.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ × ℝ)) z)).fderiv
  have hYev : (fun w => deriv (fun r => U r w) 0) =ᶠ[𝓝 z] fun w => fderiv ℝ G (0, w) (1, 0) :=
    hw.mono fun w hp => htime w hp
  have hsymm : IsSymmSndFDerivAt ℝ G (0, z) := hU.isSymmSndFDerivAt (by simp)
  refine (hD.congr_of_eventuallyEq (hr.mono fun r hp => hsp r z hp)).congr_deriv ?_
  rw [hYev.fderiv_eq, hY]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [ContinuousLinearMap.comp_zero, add_zero, zero_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.inr_apply]
  exact hsymm (1, 0) (0, v)

/-- **C.13.4.** The `C²` first variation of a cylinder representative. -/
theorem variationCorrespondence :
    ∀ F : FloerCylinderInput, FloerVariationCorrespondence F := by
  intro F C mode a z hz U hU h0 Y R v
  have hy : F.localMap a z ∈ (F.localChart a).target := (F.localChart a).map_source hz
  have h0z : U 0 z = F.localMap a z := h0.self_of_nhds
  have hD0 : fderiv ℝ (U 0) z = fderiv ℝ (F.localMap a) z := h0.fderiv_eq
  obtain ⟨hX, hJ, -, hP⟩ := pointwise_identities F C z a _ hy
  rw [← h0z] at hX hJ hP
  have hG : DifferentiableAt ℝ (Function.uncurry U) (0, z) := hU.differentiableAt (by norm_num)
  have hYd : HasDerivAt (fun r => U r z) (Y z) 0 := by
    have h : DifferentiableAt ℝ (Function.uncurry U ∘ fun r : ℝ => (r, z)) 0 :=
      DifferentiableAt.comp (𝕜 := ℝ) (g := Function.uncurry U) (f := fun r : ℝ => (r, z)) (0 : ℝ)
        hG (differentiableAt_id.prod (differentiableAt_const z))
    exact h.hasDerivAt
  have hDd : HasDerivAt (fun r => fderiv ℝ (U r) z) (fderiv ℝ Y z) 0 :=
    hasDerivAt_spatial U z hU
  have h := C.jet_derivative mode a z (fun r => U r z) (fun r => fderiv ℝ (U r) z)
    (Y z) (fderiv ℝ Y z) hYd hDd hJ hX hP v
  refine h.congr_deriv ?_
  unfold floerPrincipalValue
  simp only [← h0z, ← hD0]
  rfl

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
