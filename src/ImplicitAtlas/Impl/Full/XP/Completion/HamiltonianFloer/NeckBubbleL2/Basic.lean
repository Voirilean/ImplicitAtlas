import ImplicitAtlas.Specs.Full.HF.NeckDecaySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2.Euclidean
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2.Poincare
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2.ActionEnergy

/-!
# Pardon Lemma B.11.2: `W^{1,2}` Exponential Energy Decay on Finite Bubble Necks

Proves `ImplicitAtlas.Full.HF.NeckDecaySplit.BubbleNeckL2Decay` with uniform witnesses
`ε = 1 / 20` and `C = 3 / 2`.

For any `J` satisfying `AN.BubbleStructureNear n J (1 / 20)` and any `u` satisfying
`AN.HolomorphicOnBubbleNeck n J R u` with `1 ≤ R`:
1. The slice action satisfies `|A(s)| ≤ (1 / 4) ∫_0^1 |u_t(s, t)|_E² dt` by the
   1-periodic isoperimetric inequality (`Poincare.loop_action_abs_le`).
2. Pointwise coercivity (`Euclidean.eNormSq_apply_le_three_halves_symp`) yields
   `|A(s)| ≤ (3 / 8) D(s) ≤ (1 / 2) D(s)` for every `s ∈ [-R, R]`.
3. Setting `E(r) := A(r) - A(-r) = ∫_{-r}^r D(s) ds`, we obtain `2 E(r) ≤ E'(r)` for
   `r ∈ (0, R)`, so `r ↦ exp(-2r) E(r)` is monotone nondecreasing on `[0, R]`.
4. Hence for every `0 ≤ r ≤ R` and `μ < 1`:
   `E(r) ≤ exp(2(r - R)) E(R) ≤ exp(2μ(r - R)) E(R)`.
5. Comparing `E(R)` with `AN.neckBoundaryEnergy n u R` (`E(R) ≤ (1 / 2) neckBoundaryEnergy`)
   and the bulk sup-norm energy with `3 E(r)` yields the final constant `C = 3 / 2`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2.Basic

open MeasureTheory Filter Topology
open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2

private lemma slice_ut_continuousOn {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ AN.bubbleNeckDomain R, ContDiffAt ℝ ⊤ u z)
    {s : ℝ} (hs : |s| ≤ R) :
    ContinuousOn (fun t => fderiv ℝ u (s, t) (0, 1)) (Set.Icc (0 : ℝ) 1) := by
  intro t _
  have h2 : ContDiffAt ℝ 2 u (s, t) := (hu_cd (s, t) hs).of_le le_top
  have hfd : ContinuousAt (fderiv ℝ u) (s, t) :=
    (h2.fderiv_right (m := 0) (by norm_num)).continuousAt
  have h1 : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ u p (0, 1)) (s, t) :=
    (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.continuousAt.comp hfd
  have hmap : ContinuousAt (fun τ : ℝ => (s, τ)) t :=
    continuousAt_const.prod continuousAt_id
  exact (h1.comp hmap).continuousWithinAt

private lemma slice_symp_continuousOn {n : ℕ} {R : ℝ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ AN.bubbleNeckDomain R, ContDiffAt ℝ ⊤ u z)
    {s : ℝ} (hs : |s| ≤ R) :
    ContinuousOn
      (fun t => eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1)))
      (Set.Icc (0 : ℝ) 1) := by
  intro t _
  have h2 : ContDiffAt ℝ 2 u (s, t) := (hu_cd (s, t) hs).of_le le_top
  have hfd : ContinuousAt (fderiv ℝ u) (s, t) :=
    (h2.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hmap : ContinuousAt (fun τ : ℝ => (s, τ)) t :=
    continuousAt_const.prod continuousAt_id
  have h_us : ContinuousAt (fun τ => AN.Jstd n (fderiv ℝ u (s, τ) (1, 0))) t :=
    ((AN.Jstd n).continuous.continuousAt.comp
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.continuousAt.comp hfd)).comp hmap
  have h_ut : ContinuousAt (fun τ => fderiv ℝ u (s, τ) (0, 1)) t :=
    ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.continuousAt.comp hfd).comp hmap
  exact (((continuous_fst.continuousAt.comp h_us).inner (continuous_fst.continuousAt.comp h_ut)).add
    ((continuous_snd.continuousAt.comp h_us).inner (continuous_snd.continuousAt.comp h_ut))).continuousWithinAt

private lemma abs_bubbleAction_le_quarter_eNormSq_ut {n : ℕ} {R : ℝ}
    {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    {u : ℝ × ℝ → AN.NeckTarget n}
    (hu : AN.HolomorphicOnBubbleNeck n J R u)
    {s : ℝ} (hs : |s| ≤ R) :
    |bubbleAction n u s| ≤
      (1 / 4 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1, eNormSq (fderiv ℝ u (s, t) (0, 1)) := by
  have hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ => u (s, τ)) (fderiv ℝ u (s, t) (0, 1)) t := fun t _ =>
    hasDerivAt_slice_t_of_contDiffAt ((hu.1 (s, t) hs).of_le le_top)
  have hγ' : ContinuousOn (fun t => fderiv ℝ u (s, t) (0, 1)) (Set.Icc (0 : ℝ) 1) :=
    slice_ut_continuousOn hu.1 hs
  have hclosed : u (s, 1) = u (s, 0) := by
    simpa using (hu.2 s 0 hs).1
  exact loop_action_abs_le hγ hγ' hclosed

private lemma abs_bubbleAction_le_half_density {n : ℕ} {R : ℝ}
    {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hJ : AN.BubbleStructureNear n J (1 / 20))
    {u : ℝ × ℝ → AN.NeckTarget n}
    (hu : AN.HolomorphicOnBubbleNeck n J R u)
    {s : ℝ} (hs : |s| ≤ R) :
    |bubbleAction n u s| ≤ (1 / 2 : ℝ) * bubbleEnergyDensity n u s := by
  have h1 := abs_bubbleAction_le_quarter_eNormSq_ut hu hs
  have hc_ut : ContinuousOn (fun t => eNormSq (fderiv ℝ u (s, t) (0, 1))) (Set.Icc (0 : ℝ) 1) := by
    have h := slice_ut_continuousOn hu.1 hs
    exact ((continuous_fst.comp_continuousOn h).norm.pow 2).add
      ((continuous_snd.comp_continuousOn h).norm.pow 2)
  have hc_symp := slice_symp_continuousOn hu.1 hs
  have hmono : (∫ t in Set.Icc (0 : ℝ) 1, eNormSq (fderiv ℝ u (s, t) (0, 1))) ≤
      (3 / 2 : ℝ) * bubbleEnergyDensity n u s := by
    rw [bubbleEnergyDensity, ← integral_mul_left]
    refine MeasureTheory.setIntegral_mono_on hc_ut.integrableOn_Icc
      (continuousOn_const.mul hc_symp).integrableOn_Icc measurableSet_Icc ?_
    intro t _
    rcases hu.2 s t hs with ⟨_, hball, hcr⟩
    have hJdiff : ‖J (u (s, t)) - AN.Jstd n‖ ≤ 1 / 20 := (hJ.2 (u (s, t)) hball).2.1
    rw [hcr]
    exact eNormSq_apply_le_three_halves_symp hJdiff (fderiv ℝ u (s, t) (1, 0))
  have hdens_nn : 0 ≤ bubbleEnergyDensity n u s := by
    refine integral_nonneg fun t => ?_
    rcases hu.2 s t hs with ⟨_, hball, hcr⟩
    have hJdiff : ‖J (u (s, t)) - AN.Jstd n‖ ≤ 1 / 20 := (hJ.2 (u (s, t)) hball).2.1
    rw [hcr]
    exact symp_nonneg hJdiff (fderiv ℝ u (s, t) (1, 0))
  linarith only [h1, hmono, hdens_nn]

private lemma bubbleEnergy_boundary_bound {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    {u : ℝ × ℝ → AN.NeckTarget n}
    (hu : AN.HolomorphicOnBubbleNeck n J R u) :
    bubbleAction n u R - bubbleAction n u (-R) ≤ (1 / 2 : ℝ) * AN.neckBoundaryEnergy n u R := by
  have hR_pos : 0 ≤ R := by linarith only [hR]
  have hpos := abs_bubbleAction_le_quarter_eNormSq_ut hu (by rw [abs_of_nonneg hR_pos])
  have hneg := abs_bubbleAction_le_quarter_eNormSq_ut hu (by rw [abs_neg, abs_of_nonneg hR_pos])
  have hslice_le : ∀ s : ℝ, |s| ≤ R →
      (∫ t in Set.Icc (0 : ℝ) 1, eNormSq (fderiv ℝ u (s, t) (0, 1))) ≤
        2 * ∫ t in Set.Icc (0 : ℝ) 1, ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2 := by
    intro s hs
    have h := slice_ut_continuousOn hu.1 hs
    have hc1 : ContinuousOn (fun t => eNormSq (fderiv ℝ u (s, t) (0, 1))) (Set.Icc (0 : ℝ) 1) :=
      ((continuous_fst.comp_continuousOn h).norm.pow 2).add
        ((continuous_snd.comp_continuousOn h).norm.pow 2)
    have hc2 : ContinuousOn (fun t => ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
      h.norm.pow 2
    rw [← integral_mul_left]
    exact MeasureTheory.setIntegral_mono_on hc1.integrableOn_Icc
      (continuousOn_const.mul hc2).integrableOn_Icc measurableSet_Icc
      (fun t _ => eNormSq_le_two_norm_sq _)
  have hR_le := hslice_le R (by rw [abs_of_nonneg hR_pos])
  have hmR_le := hslice_le (-R) (by rw [abs_neg, abs_of_nonneg hR_pos])
  have habs_pos := (abs_le.mp hpos).2
  have habs_neg := (abs_le.mp hneg).1
  rw [AN.neckBoundaryEnergy]
  linarith only [habs_pos, habs_neg, hR_le, hmR_le]

private lemma bubbleEnergy_gronwall {n : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hJ : AN.BubbleStructureNear n J (1 / 20))
    {u : ℝ × ℝ → AN.NeckTarget n}
    (hu : AN.HolomorphicOnBubbleNeck n J R u)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    bubbleAction n u r - bubbleAction n u (-r) ≤
      Real.exp (2 * (r - R)) * (bubbleAction n u R - bubbleAction n u (-R)) := by
  let E : ℝ → ℝ := fun ρ => bubbleAction n u ρ - bubbleAction n u (-ρ)
  let φ : ℝ → ℝ := fun ρ => Real.exp (-2 * ρ) * E ρ
  have hA_cont : ContinuousOn (bubbleAction n u) (Set.Icc (-R) R) :=
    continuousOn_bubbleAction hu.1
  have hE_cont : ContinuousOn E (Set.Icc (0 : ℝ) R) := by
    have h1 : ContinuousOn (bubbleAction n u) (Set.Icc (0 : ℝ) R) :=
      hA_cont.mono fun ρ hρ => ⟨by linarith only [hρ.1, hR], hρ.2⟩
    have h2 : ContinuousOn (fun ρ => bubbleAction n u (-ρ)) (Set.Icc (0 : ℝ) R) :=
      hA_cont.comp continuousOn_neg fun ρ hρ => ⟨by linarith only [hρ.2], by linarith only [hρ.1, hR]⟩
    exact h1.sub h2
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) R) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hE_cont
  have hφ_deriv : ∀ ρ ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt φ
        (Real.exp (-2 * ρ) * ((bubbleEnergyDensity n u ρ + bubbleEnergyDensity n u (-ρ)) - 2 * E ρ))
        ρ := by
    intro ρ hρ
    have hρ_pos : ρ ∈ Set.Ioo (-R) R := ⟨by linarith only [hρ.1, hR], hρ.2⟩
    have hρ_neg : -ρ ∈ Set.Ioo (-R) R := ⟨by linarith only [hρ.2], by linarith only [hρ.1, hR]⟩
    have hu_per : ∀ s t : ℝ, |s| ≤ R → u (s, t + 1) = u (s, t) := fun s t hs => (hu.2 s t hs).1
    have hd1 : HasDerivAt (bubbleAction n u) (bubbleEnergyDensity n u ρ) ρ :=
      hasDerivAt_bubbleAction hu.1 hu_per hρ_pos
    have hd2 : HasDerivAt (fun x => bubbleAction n u (-x)) (-bubbleEnergyDensity n u (-ρ)) ρ := by
      have hc := (hasDerivAt_bubbleAction hu.1 hu_per hρ_neg).comp ρ (hasDerivAt_neg ρ)
      simpa using hc
    have hdE : HasDerivAt E (bubbleEnergyDensity n u ρ + bubbleEnergyDensity n u (-ρ)) ρ := by
      have h := hd1.sub hd2
      simpa [E, sub_neg_eq_add] using h
    have hdexp : HasDerivAt (fun x => Real.exp (-2 * x)) ((-2 : ℝ) * Real.exp (-2 * ρ)) ρ := by
      have h := ((hasDerivAt_id' ρ).const_mul (-2 : ℝ)).exp
      convert h using 1
      ring
    have hprod := hdexp.mul hdE
    convert hprod using 1
    ring
  have hφ_mono : MonotoneOn φ (Set.Icc (0 : ℝ) R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) R) hφ_cont ?_ ?_
    · intro ρ hρ
      rw [interior_Icc] at hρ
      exact (hφ_deriv ρ hρ).differentiableAt.differentiableWithinAt
    · intro ρ hρ
      rw [interior_Icc] at hρ
      rw [(hφ_deriv ρ hρ).deriv]
      refine mul_nonneg (Real.exp_pos _).le ?_
      have h1 := abs_bubbleAction_le_half_density hJ hu (s := ρ)
        (abs_le.mpr ⟨by linarith only [hρ.1, hR], hρ.2.le⟩)
      have h2 := abs_bubbleAction_le_half_density hJ hu (s := -ρ)
        (abs_le.mpr ⟨by linarith only [hρ.2], by linarith only [hρ.1, hR]⟩)
      have h1' := (abs_le.mp h1).2
      have h2' := (abs_le.mp h2).1
      dsimp only [E]
      linarith only [h1', h2']
  have hle : φ r ≤ φ R := hφ_mono ⟨hr0, hrR⟩ ⟨by linarith only [hR], le_refl R⟩ hrR
  have hexp_pos : 0 < Real.exp (2 * r) := Real.exp_pos _
  have hmul : Real.exp (2 * r) * φ r ≤ Real.exp (2 * r) * φ R :=
    mul_le_mul_of_nonneg_left hle hexp_pos.le
  have hlhs : Real.exp (2 * r) * φ r = E r := by
    dsimp only [φ]
    rw [← mul_assoc, ← Real.exp_add]
    have hzero : 2 * r + -2 * r = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  have hrhs : Real.exp (2 * r) * φ R = Real.exp (2 * (r - R)) * E R := by
    dsimp only [φ]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Main theorem for `XT3_HF_NECK_BUBBLE_L2` (Pardon Lemma B.11.2, pp. 159–160):
`W^{1,2}` exponential energy decay on finite `J`-holomorphic bubble necks `[-R, R] × S¹`. -/
theorem proved : ImplicitAtlas.Full.HF.NeckDecaySplit.BubbleNeckL2Decay := by
  intro n μ hμ
  refine ⟨1 / 20, by norm_num, 3 / 2, by norm_num, ?_⟩
  intro J hJ R hR u hu r hr0 hrR
  have hu_per : ∀ s t : ℝ, |s| ≤ R → u (s, t + 1) = u (s, t) := fun s t hs => (hu.2 s t hs).1
  have hsub_r : Set.Icc (-r) r ⊆ Set.Icc (-R) R := fun s hs =>
    ⟨by linarith only [hs.1, hrR], by linarith only [hs.2, hrR]⟩
  -- Step 1: Bound the sup-norm bulk integral by 3 * ∫_{-r}^r D(s) ds
  have hbulk : (∫ s in Set.Icc (-r) r, ∫ t in Set.Icc (0 : ℝ) 1,
      (‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2)) ≤
      3 * ∫ s in Set.Icc (-r) r, bubbleEnergyDensity n u s := by
    change (∫ s in Set.Icc (-r) r, bubbleSupEnergyDensity n u s) ≤
      3 * ∫ s in Set.Icc (-r) r, bubbleEnergyDensity n u s
    rw [← integral_mul_left]
    refine MeasureTheory.setIntegral_mono_on
      (((continuousOn_bubbleSupEnergyDensity hu.1).mono hsub_r).integrableOn_Icc)
      ((continuousOn_const.mul ((continuousOn_bubbleEnergyDensity hu.1).mono hsub_r)).integrableOn_Icc)
      measurableSet_Icc ?_
    intro s hs
    have hs_abs : |s| ≤ R := abs_le.mpr (hsub_r hs)
    rw [bubbleSupEnergyDensity, bubbleEnergyDensity, ← integral_mul_left]
    have hfd_c : ContinuousOn (fun t => fderiv ℝ u (s, t)) (Set.Icc (0 : ℝ) 1) := by
      intro t _
      have h2 : ContDiffAt ℝ 2 u (s, t) := (hu.1 (s, t) hs_abs).of_le le_top
      have hfd := (h2.fderiv_right (m := 0) (by norm_num)).continuousAt
      exact (hfd.comp (continuousAt_const.prod continuousAt_id)).continuousWithinAt
    have hc_lhs : ContinuousOn (fun t =>
        ‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
      (((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp_continuousOn hfd_c).norm.pow 2).add
        (((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp_continuousOn hfd_c).norm.pow 2)
    have hc_rhs := slice_symp_continuousOn hu.1 hs_abs
    refine MeasureTheory.setIntegral_mono_on hc_lhs.integrableOn_Icc
      (continuousOn_const.mul hc_rhs).integrableOn_Icc measurableSet_Icc ?_
    intro t _
    rcases hu.2 s t hs_abs with ⟨_, hball, hcr⟩
    have hJdiff : ‖J (u (s, t)) - AN.Jstd n‖ ≤ 1 / 20 := (hJ.2 (u (s, t)) hball).2.1
    rw [hcr]
    exact norm_sq_sum_le_three_symp hJdiff (fderiv ℝ u (s, t) (1, 0))
  -- Step 2: Stokes' identity ∫_{-r}^r D(s) ds = A(r) - A(-r)
  have hstokes_r := integral_bubbleEnergyDensity_eq_sub hu.1 hu_per hr0 hrR
  have hstokes_R := integral_bubbleEnergyDensity_eq_sub hu.1 hu_per (by linarith only [hR]) (le_refl R)
  -- Step 3: Nonnegativity of E(R) = ∫_{-R}^R D(s) ds
  have hER_nn : 0 ≤ bubbleAction n u R - bubbleAction n u (-R) := by
    rw [← hstokes_R]
    refine MeasureTheory.setIntegral_nonneg measurableSet_Icc fun s hs => ?_
    have hs_abs : |s| ≤ R := abs_le.mpr hs
    refine integral_nonneg fun t => ?_
    rcases hu.2 s t hs_abs with ⟨_, hball, hcr⟩
    have hJdiff : ‖J (u (s, t)) - AN.Jstd n‖ ≤ 1 / 20 := (hJ.2 (u (s, t)) hball).2.1
    rw [hcr]
    exact symp_nonneg hJdiff (fderiv ℝ u (s, t) (1, 0))
  -- Step 4: Grönwall decay E(r) ≤ exp(2(r - R)) E(R) ≤ exp(2μ(r - R)) E(R)
  have hgron := bubbleEnergy_gronwall hR hJ hu hr0 hrR
  have hexp_le : Real.exp (2 * (r - R)) ≤ Real.exp (2 * μ * (r - R)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hμ, hrR]
  have hdecay : bubbleAction n u r - bubbleAction n u (-r) ≤
      Real.exp (2 * μ * (r - R)) * (bubbleAction n u R - bubbleAction n u (-R)) :=
    hgron.trans (mul_le_mul_of_nonneg_right hexp_le hER_nn)
  -- Step 5: Boundary energy comparison E(R) ≤ (1 / 2) neckBoundaryEnergy
  have hbdry := bubbleEnergy_boundary_bound hR hu
  have hexp_pos : 0 < Real.exp (2 * μ * (r - R)) := Real.exp_pos _
  have hcomb : bubbleAction n u r - bubbleAction n u (-r) ≤
      Real.exp (2 * μ * (r - R)) * ((1 / 2 : ℝ) * AN.neckBoundaryEnergy n u R) :=
    hdecay.trans (mul_le_mul_of_nonneg_left hbdry hexp_pos.le)
  rw [hstokes_r] at hbulk
  linarith only [hbulk, hcomb]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleL2.Basic
