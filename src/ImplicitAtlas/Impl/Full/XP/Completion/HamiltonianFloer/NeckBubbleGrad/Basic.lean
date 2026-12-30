import Mathlib
import ImplicitAtlas.Specs.Full.HF.NeckDecaySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad.HoferRescale

/-!
# Pardon Lemma B.11.3 (`BubbleNeckGradBound`): small-energy `W^{1,2} → W^{1,∞}` gradient bound

Assembles the coordinate/target transport (`Coords.lean`), the unit-ball small-gradient
`W^{2,2}` elliptic bootstrap (`EnergyStep.lean`), and the conformal rescaling + Hofer
point-selection argument (`HoferRescale.lean`) to prove
`ImplicitAtlas.Full.HF.NeckDecaySplit.BubbleNeckGradBound`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad.Basic

open MeasureTheory Metric Set
open scoped ContDiff Topology
open ImplicitAtlas.Full
open ImplicitAtlas.Full.EL (BallModel PlaneCoord)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.LinearAux
  (D)
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad

/-- **Pardon Lemma B.11.3** (`BubbleNeckGradBound`): for every `n : ℕ`, there exist `ε > 0` and
`C > 0` such that any `J`-holomorphic map `u : [-1, 1]² → B_{2n}(1)` with
`AN.BubbleStructureNear n J ε` and square Dirichlet energy `< ε` satisfies
`‖fderiv ℝ u (s, t)‖ ≤ C * √(energy on [-1, 1]²)` on `[-1/2, 1/2]²`. -/
theorem proved : ImplicitAtlas.Full.HF.NeckDecaySplit.BubbleNeckGradBound := by
  intro n
  obtain ⟨ε₀, hε₀, C₀, hC₀, hball⟩ := interior_ball_grad_bound n
  set ε : ℝ := min (1 / 2) (ε₀ / 2) with hεdef
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_half0 : ε ≤ ε₀ / 2 := min_le_right _ _
  refine ⟨ε, hε_pos, 2 * C₀, by positivity, fun J hJ u hu_cd hu_holo hE s t hs ht => ?_⟩
  set z₀ : PlaneCoord := eDom.symm (s, t)
  set j : BallModel n → BallModel n →L[ℝ] BallModel n := transportJ n J
  set w : PlaneCoord → BallModel n := transportU n u
  have hj : ModelJ n j := modelJ_transport hJ hε_half
  obtain ⟨hw_cd, hw_ball, hw_CR⟩ := transportU_holo hJ hu_cd hu_holo hs ht
  have hE_le := transportU_energy_le hu_cd hs ht
  set E_spec : ℝ := ∫ σ in Icc (-1 : ℝ) 1, ∫ τ in Icc (-1 : ℝ) 1,
    (‖fderiv ℝ u (σ, τ) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (σ, τ) (0, 1)‖ ^ 2)
  have hE_ball_lt : ∫ x in ball z₀ (1 / 2), (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) < ε₀ := by
    have h1 : 2 * E_spec < ε₀ := by linarith only [hE, hε_half0]
    exact hE_le.trans_lt h1
  have hE_int : IntegrableOn (fun x => ‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) (ball z₀ (1 / 2)) := by
    set S : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
    set S_p : Set PlaneCoord := eDom.symm '' S
    have hBS : ball z₀ (1 / 2) ⊆ S_p := fun x hx =>
      ⟨eDom x, eDom_mapsTo_unitSquare hs ht hx, eDom.symm_apply_apply x⟩
    have hFc : ContinuousOn (fun x => ‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) S_p := by
      intro x hx
      rcases hx with ⟨q, hq, rfl⟩
      have hu_at : ContDiffAt ℝ ∞ u (eDom (eDom.symm q)) := by
        rw [eDom.apply_symm_apply]
        exact (hu_cd q hq).of_le le_top
      have hcd : ContDiffAt ℝ ∞ w (eDom.symm q) :=
        ((eTgt n : AN.NeckTarget n →L[ℝ] BallModel n).contDiff.contDiffAt.comp (eDom.symm q)
          (hu_at.comp (eDom.symm q) (eDom : PlaneCoord →L[ℝ] ℝ × ℝ).contDiff.contDiffAt))
      have hfd : ContDiffAt ℝ ∞ (fderiv ℝ w) (eDom.symm q) :=
        hcd.fderiv_right (m := ∞) (by exact_mod_cast le_top)
      have h1 : ContinuousAt (fun p => ‖D [0] w p‖ ^ 2) (eDom.symm q) :=
        ((hfd.clm_apply contDiffAt_const).continuousAt.norm).pow 2
      have h2 : ContinuousAt (fun p => ‖D [1] w p‖ ^ 2) (eDom.symm q) :=
        ((hfd.clm_apply contDiffAt_const).continuousAt.norm).pow 2
      exact (h1.add h2).continuousWithinAt
    exact (hFc.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).image eDom.symm.continuous)).mono_set hBS
  have hgrad_w : ‖fderiv ℝ w z₀‖ ≤
      C₀ * Real.sqrt (∫ x in ball z₀ (1 / 2), (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2)) :=
    hball j w z₀ hj hw_cd hw_ball hw_CR hE_int hE_ball_lt
  have hst_mem : (s, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    have hs1 : |s| ≤ 1 := by linarith only [hs]
    have ht1 : |t| ≤ 1 := by linarith only [ht]
    exact ⟨abs_le.1 hs1, abs_le.1 ht1⟩
  have hu_diff : DifferentiableAt ℝ u (s, t) :=
    ((hu_cd (s, t) hst_mem).of_le le_top).differentiableAt (by exact_mod_cast le_top)
  have hgrad_u : ‖fderiv ℝ u (s, t)‖ ≤ Real.sqrt 2 * ‖fderiv ℝ w z₀‖ :=
    norm_fderiv_u_le_transportU hu_diff
  have hsqrt_le : Real.sqrt (∫ x in ball z₀ (1 / 2), (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2)) ≤
      Real.sqrt 2 * Real.sqrt E_spec := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hE_le
  calc ‖fderiv ℝ u (s, t)‖
      ≤ Real.sqrt 2 * ‖fderiv ℝ w z₀‖ := hgrad_u
    _ ≤ Real.sqrt 2 *
          (C₀ * Real.sqrt (∫ x in ball z₀ (1 / 2), (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hgrad_w (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * (C₀ * (Real.sqrt 2 * Real.sqrt E_spec)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hC₀.le) (Real.sqrt_nonneg _)
    _ = (Real.sqrt 2 * Real.sqrt 2) * C₀ * Real.sqrt E_spec := by ring
    _ = 2 * C₀ * Real.sqrt E_spec := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad.Basic
