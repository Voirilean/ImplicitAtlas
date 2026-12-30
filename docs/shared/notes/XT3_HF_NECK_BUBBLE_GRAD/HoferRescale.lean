import Mathlib
import Mathlib.Analysis.Hofer
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad.EnergyStep

/-!
# Conformal rescaling and Hofer point-selection for Pardon Lemma B.11.3

Combines the unit-ball small-gradient bound (`unitBall_smallGrad_bound`) with 2D conformal
invariance of the Dirichlet energy and Hofer's lemma (`Mathlib.Analysis.Hofer.hofer`) to
remove the a priori gradient bound under a small-energy assumption.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology RealInnerProductSpace
open ImplicitAtlas.Full.EL (BallModel PlaneCoord planeDir)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.LinearAux
  (D diffAt)

/-! ### Conformal rescaling of maps and 2D Dirichlet energy -/

theorem affine_mem_ball {c : PlaneCoord} {r : ℝ} (hr : 0 < r) {y : PlaneCoord}
    (hy : y ∈ ball (0 : PlaneCoord) 1) : c + r • y ∈ ball c r := by
  rw [mem_ball_zero_iff] at hy
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr hy

theorem affine_mem_ball_iff {c : PlaneCoord} {r : ℝ} (hr : 0 < r) (y : PlaneCoord) :
    c + r • y ∈ ball c r ↔ y ∈ ball (0 : PlaneCoord) 1 := by
  rw [mem_ball, mem_ball_zero_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr.le]
  exact ⟨fun h => by nlinarith only [h, hr], fun h => mul_lt_of_lt_one_right hr h⟩

theorem fderiv_comp_affine {n : ℕ} {w : PlaneCoord → BallModel n} {c y : PlaneCoord} {r : ℝ}
    (hw : DifferentiableAt ℝ w (c + r • y)) :
    fderiv ℝ (fun z => w (c + r • z)) y = r • fderiv ℝ w (c + r • y) := by
  have haff : HasFDerivAt (fun z : PlaneCoord => c + r • z)
      (r • ContinuousLinearMap.id ℝ PlaneCoord) y :=
    ((hasFDerivAt_id y).const_smul r).const_add c
  have hcomp : HasFDerivAt (fun z => w (c + r • z))
      ((fderiv ℝ w (c + r • y)).comp (r • ContinuousLinearMap.id ℝ PlaneCoord)) y :=
    hw.hasFDerivAt.comp y haff
  rw [hcomp.fderiv]
  ext v
  simp

theorem opNorm_smul_le_of_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 ≤ r) (L : E →L[ℝ] F) :
    ‖r • L‖ ≤ r * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hr (ContinuousLinearMap.opNorm_nonneg L))
    fun v => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.le_opNorm v) hr

theorem opNorm_smul_of_pos {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 < r) (L : E →L[ℝ] F) :
    ‖r • L‖ = r * ‖L‖ := by
  refine le_antisymm (opNorm_smul_le_of_nonneg hr.le L) ?_
  have h1 : ‖L‖ ≤ r⁻¹ * ‖r • L‖ := by
    have heq : L = r⁻¹ • (r • L) := by
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    conv_lhs => rw [heq]
    exact opNorm_smul_le_of_nonneg (inv_nonneg.2 hr.le) (r • L)
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at h2

theorem energy_rescale_eq (f : PlaneCoord → ℝ) (c : PlaneCoord) {r : ℝ} (hr : 0 < r) :
    ∫ y in ball (0 : PlaneCoord) 1, r ^ 2 * f (c + r • y) = ∫ x in ball c r, f x := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hind : (fun y : PlaneCoord =>
      (ball (0 : PlaneCoord) 1).indicator (fun z => r ^ 2 * f (c + r • z)) y) =
      fun y => r ^ 2 * (ball c r).indicator f (c + r • y) := by
    funext y
    by_cases hy : y ∈ ball (0 : PlaneCoord) 1
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((affine_mem_ball_iff hr y).2 hy)]
    · rw [Set.indicator_of_not_mem hy,
        Set.indicator_of_not_mem (fun h => hy ((affine_mem_ball_iff hr y).1 h)), mul_zero]
  rw [hind, integral_mul_left]
  set g : PlaneCoord → ℝ := fun x => (ball c r).indicator f (c + x)
  have hmap := (Homeomorph.smul (α := PlaneCoord) (Units.mk0 r hr.ne')).measurableEmbedding.integral_map
    (μ := volume) g
  have hcoe : (Homeomorph.smul (α := PlaneCoord) (Units.mk0 r hr.ne') : PlaneCoord → PlaneCoord) =
      fun y => r • y := rfl
  have hfin : Module.finrank ℝ PlaneCoord = 2 := by
    simp [PlaneCoord]
  rw [hcoe, Measure.map_addHaar_smul volume hr.ne', hfin, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.2 (pow_pos hr 2)), smul_eq_mul] at hmap
  have hshift : ∫ x : PlaneCoord, g x = ∫ x : PlaneCoord, (ball c r).indicator f x :=
    integral_add_left_eq_self ((ball c r).indicator f) c
  change r ^ 2 * ∫ y : PlaneCoord, g (r • y) = ∫ x : PlaneCoord, (ball c r).indicator f x
  rw [← hmap, hshift]
  have hr2 : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
  field_simp [hr2]

/-! ### Rescaled small-gradient bound on arbitrary balls `ball c r` -/

theorem smallGrad_ball_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n)
        (w : PlaneCoord → BallModel n) (c : PlaneCoord) (r : ℝ),
        0 < r →
        ModelJ n j →
        ContDiffOn ℝ ∞ w (ball c r) →
        (∀ x ∈ ball c r, w x ∈ ball (0 : BallModel n) 1) →
        (∀ x ∈ ball c r, D [0] w x + j (w x) (D [1] w x) = 0) →
        (∀ x ∈ ball c r, ‖fderiv ℝ w x‖ ≤ 1 / r) →
        ‖fderiv ℝ w c‖ ≤
          (C / r) * Real.sqrt (∫ x in ball c r, (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2)) := by
  obtain ⟨C, hC, hunit⟩ := unitBall_smallGrad_bound n
  refine ⟨C, hC, fun j w c r hr hj hw hwball hCR hgrad => ?_⟩
  set W : PlaneCoord → BallModel n := fun y => w (c + r • y) with hWdef
  have haff_cd : ContDiff ℝ ∞ (fun y : PlaneCoord => c + r • y) :=
    contDiff_const.add (contDiff_id.const_smul r)
  have hW_cd : ContDiffOn ℝ ∞ W (ball (0 : PlaneCoord) 1) :=
    hw.comp haff_cd.contDiffOn (fun y hy => affine_mem_ball hr hy)
  have hW_ball : ∀ y ∈ ball (0 : PlaneCoord) 1, W y ∈ ball (0 : BallModel n) 1 :=
    fun y hy => hwball _ (affine_mem_ball hr hy)
  have hW_fd : ∀ y ∈ ball (0 : PlaneCoord) 1,
      fderiv ℝ W y = r • fderiv ℝ w (c + r • y) :=
    fun y hy => fderiv_comp_affine (diffAt isOpen_ball hw (affine_mem_ball hr hy))
  have hW_D : ∀ (a : Fin 2) {y : PlaneCoord}, y ∈ ball (0 : PlaneCoord) 1 →
      D [a] W y = r • D [a] w (c + r • y) := by
    intro a y hy
    show fderiv ℝ W y (planeDir a) = _
    rw [hW_fd y hy]
    rfl
  have hW_CR : ∀ y ∈ ball (0 : PlaneCoord) 1, D [0] W y + j (W y) (D [1] W y) = 0 := by
    intro y hy
    rw [hW_D 0 hy, hW_D 1 hy, _root_.map_smul, ← smul_add,
      hCR _ (affine_mem_ball hr hy), smul_zero]
  have hW_grad : ∀ y ∈ ball (0 : PlaneCoord) 1, ‖fderiv ℝ W y‖ ≤ 1 := by
    intro y hy
    rw [hW_fd y hy, opNorm_smul_of_pos hr]
    have hg := hgrad _ (affine_mem_ball hr hy)
    calc r * ‖fderiv ℝ w (c + r • y)‖ ≤ r * (1 / r) :=
          mul_le_mul_of_nonneg_left hg hr.le
      _ = 1 := mul_one_div_cancel hr.ne'
  have hmain := hunit j W hj hW_cd hW_ball hW_CR hW_grad
  have hW0 : ‖fderiv ℝ W 0‖ = r * ‖fderiv ℝ w c‖ := by
    rw [hW_fd 0 (mem_ball_self zero_lt_one), smul_zero, add_zero, opNorm_smul_of_pos hr]
  have hEeq : ∫ y in ball (0 : PlaneCoord) 1, (‖D [0] W y‖ ^ 2 + ‖D [1] W y‖ ^ 2) =
      ∫ x in ball c r, (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) := by
    have hcongr : ∫ y in ball (0 : PlaneCoord) 1, (‖D [0] W y‖ ^ 2 + ‖D [1] W y‖ ^ 2) =
        ∫ y in ball (0 : PlaneCoord) 1,
          r ^ 2 * (‖D [0] w (c + r • y)‖ ^ 2 + ‖D [1] w (c + r • y)‖ ^ 2) := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      rw [hW_D 0 hy, hW_D 1 hy, norm_smul, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, mul_pow]
      ring
    rw [hcongr]
    exact energy_rescale_eq (fun x => ‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) c hr
  rw [hW0, hEeq] at hmain
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm]
  exact hmain

/-! ### Hofer point-selection no-blowup lemma and interior gradient bound -/

/-- Under small energy `E(w, ball z R) < 1 / (4 * C₀²)`, the gradient at the center satisfies
`‖fderiv ℝ w z‖ ≤ 8 / R`. -/
theorem no_blowup_ball {n : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hsmall : ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n)
      (w : PlaneCoord → BallModel n) (c : PlaneCoord) (r : ℝ),
      0 < r → ModelJ n j → ContDiffOn ℝ ∞ w (ball c r) →
      (∀ x ∈ ball c r, w x ∈ ball (0 : BallModel n) 1) →
      (∀ x ∈ ball c r, D [0] w x + j (w x) (D [1] w x) = 0) →
      (∀ x ∈ ball c r, ‖fderiv ℝ w x‖ ≤ 1 / r) →
      ‖fderiv ℝ w c‖ ≤
        (C₀ / r) * Real.sqrt (∫ x in ball c r, (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2)))
    {j : BallModel n → BallModel n →L[ℝ] BallModel n} (hj : ModelJ n j)
    {w : PlaneCoord → BallModel n} {z : PlaneCoord} {R : ℝ} (hR : 0 < R)
    (hw : ContDiffOn ℝ ∞ w (ball z R))
    (hwball : ∀ x ∈ ball z R, w x ∈ ball (0 : BallModel n) 1)
    (hCR : ∀ x ∈ ball z R, D [0] w x + j (w x) (D [1] w x) = 0)
    (hEint : IntegrableOn (fun x => ‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) (ball z R))
    (hE : ∫ x in ball z R, (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) < 1 / (4 * C₀ ^ 2)) :
    ‖fderiv ℝ w z‖ ≤ 8 / R := by
  by_contra hlt
  rw [not_le] at hlt
  have hsub : closedBall z (3 * R / 4) ⊆ ball z R := closedBall_subset_ball (by linarith only [hR])
  haveI : CompleteSpace (closedBall z (3 * R / 4)) :=
    (isCompact_closedBall z (3 * R / 4)).isComplete.completeSpace_coe
  have hfd_cont : ContinuousOn (fun x => ‖fderiv ℝ w x‖) (ball z R) := by
    intro x hx
    exact (((hw.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := ∞)
      (by exact_mod_cast le_top)).continuousAt.norm).continuousWithinAt
  have hFc : Continuous fun x : closedBall z (3 * R / 4) => ‖fderiv ℝ w x.1‖ :=
    (hfd_cont.mono hsub).restrict
  obtain ⟨δ, hδ0, a', hδR, hdist, hprod, hloc⟩ :=
    hofer (⟨z, mem_closedBall_self (by linarith only [hR])⟩ : closedBall z (3 * R / 4))
      (R / 4) (by linarith only [hR]) hFc (fun _ => norm_nonneg _)
  set a : PlaneCoord := a'.1
  set μ : ℝ := ‖fderiv ℝ w a‖
  have hdist' : dist a z ≤ 2 * (R / 4) := hdist
  have hprod' : R / 4 * ‖fderiv ℝ w z‖ ≤ δ * μ := hprod
  have hprod2 : 2 < δ * μ := by
    have h1 : R / 4 * (8 / R) < R / 4 * ‖fderiv ℝ w z‖ :=
      mul_lt_mul_of_pos_left hlt (by linarith only [hR])
    have h2 : R / 4 * (8 / R) = 2 := by
      field_simp [hR.ne']
      ring
    linarith only [h1, h2, hprod']
  have hμ0 : 0 < μ := by
    by_contra h
    rw [not_lt] at h
    have hnp := mul_nonpos_of_nonneg_of_nonpos hδ0.le h
    linarith only [hprod2, hnp]
  set r' : ℝ := 1 / (2 * μ)
  have hr'0 : 0 < r' := by positivity
  have hr'δ : r' < δ := by
    have h1 : r' * (2 * μ) = 1 := one_div_mul_cancel (by positivity)
    have h2 : 1 < δ * μ := by linarith only [hprod2]
    have h3 : 2 * μ * r' < 2 * μ * δ := by linarith only [h1, h2, hprod2]
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  have hball_sub_closed : ball a r' ⊆ closedBall z (3 * R / 4) := by
    intro y hy
    rw [mem_ball] at hy
    rw [mem_closedBall]
    have htri := dist_triangle y a z
    linarith only [htri, hy, hr'δ, hδR, hdist']
  have hball_sub : ball a r' ⊆ ball z R := hball_sub_closed.trans hsub
  have hgrad' : ∀ y ∈ ball a r', ‖fderiv ℝ w y‖ ≤ 1 / r' := by
    intro y hy
    have hyc : y ∈ closedBall z (3 * R / 4) := hball_sub_closed hy
    have hd : dist a' ⟨y, hyc⟩ ≤ δ := by
      change dist a y ≤ δ
      rw [dist_comm]
      exact (mem_ball.1 hy).le.trans hr'δ.le
    have h2μ : ‖fderiv ℝ w y‖ ≤ 2 * μ := hloc ⟨y, hyc⟩ hd
    have heq : 1 / r' = 2 * μ := by
      rw [one_div_one_div]
    rwa [heq]
  have hbound := hsmall j w a r' hr'0 hj (hw.mono hball_sub)
    (fun y hy => hwball y (hball_sub hy)) (fun y hy => hCR y (hball_sub hy)) hgrad'
  have hEmono : ∫ x in ball a r', (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) ≤
      ∫ x in ball z R, (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) :=
    setIntegral_mono_set hEint
      (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (HasSubset.Subset.eventuallyLE hball_sub)
  have hElt : ∫ x in ball a r', (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) < 1 / (4 * C₀ ^ 2) :=
    hEmono.trans_lt hE
  have hsqrt_lt : Real.sqrt (∫ x in ball a r', (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2)) <
      1 / (2 * C₀) := by
    have hsq : (1 / (2 * C₀)) ^ 2 = 1 / (4 * C₀ ^ 2) := by
      field_simp [hC₀.ne']
      ring
    rw [Real.sqrt_lt' (by positivity), hsq]
    exact hElt
  have hcoeff : C₀ / r' = 2 * C₀ * μ := by
    show C₀ / (1 / (2 * μ)) = 2 * C₀ * μ
    field_simp [hμ0.ne']
    ring
  rw [hcoeff] at hbound
  have hlt_μ : (2 * C₀ * μ) *
      Real.sqrt (∫ x in ball a r', (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2)) < μ := by
    have h1 := mul_lt_mul_of_pos_left hsqrt_lt (show 0 < 2 * C₀ * μ by positivity)
    have h2 : (2 * C₀ * μ) * (1 / (2 * C₀)) = μ := by
      field_simp [hC₀.ne']
    linarith only [h1, h2]
  linarith only [hbound, hlt_μ]

/-- Small-energy interior gradient bound on `ball z₀ (1 / 2)` for `j`-holomorphic maps. -/
theorem interior_ball_grad_bound (n : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (j : BallModel n → BallModel n →L[ℝ] BallModel n)
        (w : PlaneCoord → BallModel n) (z₀ : PlaneCoord),
        ModelJ n j →
        ContDiffOn ℝ ∞ w (ball z₀ (1 / 2)) →
        (∀ x ∈ ball z₀ (1 / 2), w x ∈ ball (0 : BallModel n) 1) →
        (∀ x ∈ ball z₀ (1 / 2), D [0] w x + j (w x) (D [1] w x) = 0) →
        IntegrableOn (fun x => ‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) (ball z₀ (1 / 2)) →
        (∫ x in ball z₀ (1 / 2), (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2)) < ε →
        ‖fderiv ℝ w z₀‖ ≤
          C * Real.sqrt (∫ x in ball z₀ (1 / 2), (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := smallGrad_ball_bound n
  refine ⟨1 / (4 * C₀ ^ 2), by positivity, 36 * C₀, by positivity,
    fun j w z₀ hj hw hwball hCR hEint hE => ?_⟩
  have hsub36 : ball z₀ (1 / 36) ⊆ ball z₀ (1 / 2) := ball_subset_ball (by norm_num)
  have hgrad36 : ∀ y ∈ ball z₀ (1 / 36), ‖fderiv ℝ w y‖ ≤ 1 / (1 / 36 : ℝ) := by
    intro y hy
    have hy_sub : ball y (1 / 4) ⊆ ball z₀ (1 / 2) := by
      intro x hx
      rw [mem_ball] at hx hy ⊢
      have htri := dist_triangle x y z₀
      linarith only [htri, hx, hy]
    have hE_y : ∫ x in ball y (1 / 4), (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) <
        1 / (4 * C₀ ^ 2) :=
      (setIntegral_mono_set hEint
        (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        (HasSubset.Subset.eventuallyLE hy_sub)).trans_lt hE
    have hnb := no_blowup_ball hC₀ hsmall hj (by norm_num : (0 : ℝ) < 1 / 4)
      (hw.mono hy_sub) (fun x hx => hwball x (hy_sub hx)) (fun x hx => hCR x (hy_sub hx))
      (hEint.mono_set hy_sub) hE_y
    linarith only [hnb]
  have hbound := hsmall j w z₀ (1 / 36) (by norm_num) hj (hw.mono hsub36)
    (fun x hx => hwball x (hsub36 hx)) (fun x hx => hCR x (hsub36 hx)) hgrad36
  have hEmono : ∫ x in ball z₀ (1 / 36), (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) ≤
      ∫ x in ball z₀ (1 / 2), (‖D [0] w x‖ ^ 2 + ‖D [1] w x‖ ^ 2) :=
    setIntegral_mono_set hEint
      (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (HasSubset.Subset.eventuallyLE hsub36)
  have hcoeff : C₀ / (1 / 36 : ℝ) = 36 * C₀ := by ring
  rw [hcoeff] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEmono) (by positivity))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad
