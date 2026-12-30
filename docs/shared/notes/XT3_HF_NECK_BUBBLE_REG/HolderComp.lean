import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Iterate
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Quantitative Hölder composition on convex open domains and `iteratedFDeriv` bounds

Provides:
1. `HC_comp_on_convex`: explicit `C^{m,α}` bound for `z ↦ f (y₀ + h z) - f y₀` depending ONLY on
   `m` and the uniform `C^{m+1}` bound `B` of `f` on an open convex set `U`.
2. `norm_iteratedFDeriv_le_of_HC`: explicit bound `‖iteratedFDeriv ℝ m f z‖ ≤ 2 ^ m * C` from
   `HC α m f C`.
3. `holBd_cutoff_of_lipschitz`: `m = 0` base case for a Lipschitz function vanishing at `0`
   multiplied by a smooth compactly supported bump.
-/

noncomputable section

open Set Metric Complex
open scoped ContDiff
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg

/-- Explicit recursive constant for `HC α m` composition on a convex open domain. -/
def compConst : ℕ → ℝ → ℝ
  | 0, B => B
  | m + 1, B => B + 2 ^ (m + 1) * (compConst m B + B)

theorem compConst_nonneg {B : ℝ} (hB : 0 ≤ B) (m : ℕ) : 0 ≤ compConst m B := by
  induction m with
  | zero => exact hB
  | succ m ih =>
    simp only [compConst]
    positivity

theorem norm_iteratedFDeriv_fderiv_eq {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (j : ℕ) (f : F → H) (x : F) :
    ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_left]
  exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => F) H).symm.norm_map _).symm

theorem norm_fderiv_eq_iteratedFDeriv_one {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : F → H) (x : F) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  have h := norm_iteratedFDeriv_fderiv_eq 0 f x
  rw [norm_iteratedFDeriv_zero] at h
  exact h

/-- Quantitative `HC α m` bound for composition `z ↦ f (y₀ + h z) - f y₀` when `y₀ + h z` stays
inside an open convex set `U` on which `f` has `‖D^j f‖ ≤ B` for all `j ≤ m + 1`. -/
theorem HC_comp_on_convex {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (m : ℕ) :
    ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      {U : Set F} (_hUo : IsOpen U) (_hUc : Convex ℝ U)
      {f : F → H} (_hf : ContDiffOn ℝ ⊤ f U) {B : ℝ} (_hB : 0 ≤ B)
      (_hJB : ∀ j ≤ m + 1, ∀ x ∈ U, ‖iteratedFDeriv ℝ j f x‖ ≤ B)
      {y₀ : F} (_hy₀ : y₀ ∈ U) {h : ℂ → F} {δ : ℝ} (_hδ1 : δ ≤ 1)
      (_hhU : ∀ z, y₀ + h z ∈ U) (_hh : HC α m h δ),
      HC α m (fun z => f (y₀ + h z) - f y₀) (compConst m B * δ) := by
  induction m with
  | zero =>
    intro H _ _ U hUo hUc f hf B hB hJB y₀ hy₀ h δ _ hhU hh
    have hlip : ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ B * ‖x - y‖ := by
      intro x hx y hy
      refine hUc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun w hw => (hf.contDiffAt (hUo.mem_nhds hw)).differentiableAt (by simp))
        (fun w hw => ?_) hy hx
      rw [norm_fderiv_eq_iteratedFDeriv_one]
      exact hJB 1 le_rfl w hw
    have hh0 : HolBd α h δ := hh
    refine ⟨mul_nonneg hB hh0.nonneg, fun z => ?_, fun z w => ?_⟩
    · refine (hlip (y₀ + h z) (hhU z) y₀ hy₀).trans ?_
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (hh0.bound z) hB
    · rw [sub_sub_sub_cancel_right]
      refine (hlip (y₀ + h z) (hhU z) (y₀ + h w) (hhU w)).trans ?_
      rw [add_sub_add_left_eq_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh0.holder z w) hB
  | succ m ih =>
    intro H _ _ U hUo hUc f hf B hB hJB y₀ hy₀ h δ hδ1 hhU hh
    have hlip : ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ B * ‖x - y‖ := by
      intro x hx y hy
      refine hUc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun w hw => (hf.contDiffAt (hUo.mem_nhds hw)).differentiableAt (by simp))
        (fun w hw => ?_) hy hx
      rw [norm_fderiv_eq_iteratedFDeriv_one]
      exact hJB 1 (by omega) w hw
    have hh0 : HolBd α h δ := hh.1
    have hδ0 : 0 ≤ δ := hh0.nonneg
    have hhd : Differentiable ℝ h := hh.2.1
    have hbase : HolBd α (fun z => f (y₀ + h z) - f y₀) (B * δ) := by
      refine ⟨mul_nonneg hB hδ0, fun z => ?_, fun z w => ?_⟩
      · refine (hlip (y₀ + h z) (hhU z) y₀ hy₀).trans ?_
        rw [add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (hh0.bound z) hB
      · rw [sub_sub_sub_cancel_right]
        refine (hlip (y₀ + h z) (hhU z) (y₀ + h w) (hhU w)).trans ?_
        rw [add_sub_add_left_eq_sub, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hh0.holder z w) hB
    have hf' : ContDiffOn ℝ ⊤ (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hUo (by simp)
    have hJB' : ∀ j ≤ m + 1, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖ ≤ B := by
      intro j hj x hx
      rw [norm_iteratedFDeriv_fderiv_eq]
      exact hJB (j + 1) (by omega) x hx
    have hDsub : HC α m (fun z => fderiv ℝ f (y₀ + h z) - fderiv ℝ f y₀) (compConst m B * δ) :=
      ih hUo hUc hf' hB hJB' hy₀ hδ1 hhU (HC.pred hh)
    have hfy₀ : ‖fderiv ℝ f y₀‖ ≤ B := by
      rw [norm_fderiv_eq_iteratedFDeriv_one]
      exact hJB 1 (by omega) y₀ hy₀
    have hD : HC α m (fun z => fderiv ℝ f (y₀ + h z)) (compConst m B + B) := by
      have h1 := hDsub.mono (mul_le_of_le_one_right (compConst_nonneg hB m) hδ1)
      have h2 := h1.add ((HC.const (α := α) m (fderiv ℝ f y₀)).mono hfy₀)
      simpa only [sub_add_cancel] using h2
    have hd_comp : ∀ z, HasFDerivAt (fun x => f (y₀ + h x) - f y₀)
        ((fderiv ℝ f (y₀ + h z)).comp (fderiv ℝ h z)) z := by
      intro z
      have hfz : HasFDerivAt f (fderiv ℝ f (y₀ + h z)) (y₀ + h z) :=
        ((hf.contDiffAt (hUo.mem_nhds (hhU z))).differentiableAt (by simp)).hasFDerivAt
      have hhz : HasFDerivAt (fun x => y₀ + h x) (fderiv ℝ h z) z :=
        (hhd z).hasFDerivAt.const_add y₀
      exact (hfz.comp z hhz).sub_const (f y₀)
    let ev : (F →L[ℝ] H) →L[ℝ] F →L[ℝ] H := ContinuousLinearMap.id ℝ (F →L[ℝ] H)
    have hev : ‖ev‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hpd : ∀ e : ℂ, pd e (fun z => f (y₀ + h z) - f y₀) =
        fun z => ev (fderiv ℝ f (y₀ + h z)) (pd e h z) := by
      intro e
      funext z
      simp only [pd, ev, ContinuousLinearMap.id_apply]
      rw [(hd_comp z).fderiv]
      rfl
    have hder : ∀ e : ℂ, HC α m (pd e h) δ →
        HC α m (pd e fun z => f (y₀ + h z) - f y₀) (compConst (m + 1) B * δ) := by
      intro e he
      rw [hpd e]
      refine (HC.bilin ev hD he).mono ?_
      have hcb : 0 ≤ compConst m B + B := add_nonneg (compConst_nonneg hB m) hB
      have h1 : 2 ^ (m + 1) * ‖ev‖ ≤ (2 : ℝ) ^ (m + 1) * 1 :=
        mul_le_mul_of_nonneg_left hev (by positivity)
      rw [mul_one] at h1
      have h2 : 2 ^ (m + 1) * ‖ev‖ * (compConst m B + B) ≤
          2 ^ (m + 1) * (compConst m B + B) :=
        mul_le_mul_of_nonneg_right h1 hcb
      have h3 : 2 ^ (m + 1) * ‖ev‖ * (compConst m B + B) ≤ compConst (m + 1) B := by
        simp only [compConst]
        linarith only [h2, hB]
      exact mul_le_mul_of_nonneg_right h3 hδ0
    have hbase' : HolBd α (fun z => f (y₀ + h z) - f y₀) (compConst (m + 1) B * δ) := by
      refine hbase.mono (mul_le_mul_of_nonneg_right ?_ hδ0)
      simp only [compConst]
      have hpos : 0 ≤ (2 : ℝ) ^ (m + 1) * (compConst m B + B) := by
        have := compConst_nonneg hB m
        positivity
      linarith only [hpos]
    exact ⟨hbase', fun z => (hd_comp z).differentiableAt, hder 1 hh.2.2.1, hder I hh.2.2.2⟩

theorem norm_smulRightL_reCLM_le (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ‖ContinuousLinearMap.smulRightL ℝ ℂ G Complex.reCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun z => ?_
  simp only [ContinuousLinearMap.smulRightL_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, norm_smul, Real.norm_eq_abs]
  rw [mul_comm, Complex.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_abs z) (norm_nonneg v)

theorem norm_smulRightL_imCLM_le (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ‖ContinuousLinearMap.smulRightL ℝ ℂ G Complex.imCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun z => ?_
  simp only [ContinuousLinearMap.smulRightL_apply, ContinuousLinearMap.smulRight_apply,
    Complex.imCLM_apply, norm_smul, Real.norm_eq_abs]
  rw [mul_comm, Complex.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_abs z) (norm_nonneg v)

/-- `HC α m f C` implies `‖iteratedFDeriv ℝ m f z‖ ≤ 2 ^ m * C` for all `z`. -/
theorem norm_iteratedFDeriv_le_of_HC {α : ℝ} (hα : 0 < α) (m : ℕ) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : ℂ → G} {C : ℝ}, HC α m f C → ∀ z : ℂ, ‖iteratedFDeriv ℝ m f z‖ ≤ 2 ^ m * C := by
  induction m with
  | zero =>
    intro G _ _ f C hf z
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    exact hf.bound z
  | succ m ih =>
    intro G _ _ f C hf z
    rw [← norm_iteratedFDeriv_fderiv_eq]
    have ef : fderiv ℝ f =
        fun x => (ContinuousLinearMap.smulRightL ℝ ℂ G Complex.reCLM) (pd 1 f x) +
          (ContinuousLinearMap.smulRightL ℝ ℂ G Complex.imCLM) (pd I f x) := by
      funext x
      rw [fderiv_eq_assemble f x]
      rfl
    rw [ef]
    have h1c : ContDiff ℝ m (pd 1 f) := hf.2.2.1.contDiff hα
    have h2c : ContDiff ℝ m (pd I f) := hf.2.2.2.contDiff hα
    let L1 : G →L[ℝ] (ℂ →L[ℝ] G) := ContinuousLinearMap.smulRightL ℝ ℂ G Complex.reCLM
    let L2 : G →L[ℝ] (ℂ →L[ℝ] G) := ContinuousLinearMap.smulRightL ℝ ℂ G Complex.imCLM
    have hadd : iteratedFDeriv ℝ m (fun x => L1 (pd 1 f x) + L2 (pd I f x)) z =
        iteratedFDeriv ℝ m (fun x => L1 (pd 1 f x)) z +
          iteratedFDeriv ℝ m (fun x => L2 (pd I f x)) z :=
      iteratedFDeriv_add_apply (L1.contDiff.comp h1c).contDiffAt (L2.contDiff.comp h2c).contDiffAt
    rw [hadd]
    refine (norm_add_le _ _).trans ?_
    have hL1 : ‖iteratedFDeriv ℝ m (fun x => L1 (pd 1 f x)) z‖ ≤ ‖L1‖ * ‖iteratedFDeriv ℝ m (pd 1 f) z‖ := by
      rw [show (fun x => L1 (pd 1 f x)) = L1 ∘ pd 1 f from rfl,
        L1.iteratedFDeriv_comp_left h1c.contDiffAt (le_refl _)]
      exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le L1 _
    have hL2 : ‖iteratedFDeriv ℝ m (fun x => L2 (pd I f x)) z‖ ≤ ‖L2‖ * ‖iteratedFDeriv ℝ m (pd I f) z‖ := by
      rw [show (fun x => L2 (pd I f x)) = L2 ∘ pd I f from rfl,
        L2.iteratedFDeriv_comp_left h2c.contDiffAt (le_refl _)]
      exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le L2 _
    have hb1 : ‖iteratedFDeriv ℝ m (pd 1 f) z‖ ≤ 2 ^ m * C := ih hf.2.2.1 z
    have hb2 : ‖iteratedFDeriv ℝ m (pd I f) z‖ ≤ 2 ^ m * C := ih hf.2.2.2 z
    have hC0 : 0 ≤ C := hf.1.nonneg
    have h1' : ‖L1‖ * ‖iteratedFDeriv ℝ m (pd 1 f) z‖ ≤ 1 * (2 ^ m * C) :=
      mul_le_mul (norm_smulRightL_reCLM_le G) hb1 (norm_nonneg _) zero_le_one
    have h2' : ‖L2‖ * ‖iteratedFDeriv ℝ m (pd I f) z‖ ≤ 1 * (2 ^ m * C) :=
      mul_le_mul (norm_smulRightL_imCLM_le G) hb2 (norm_nonneg _) zero_le_one
    rw [pow_succ']
    linarith only [hL1, hL2, h1', h2']

/-- Base-case `HolBd (1/2)` bound for `η z • v z` when `η` is supported in `closedBall 0 R`,
`v 0 = 0`, and `v` is `L`-Lipschitz on `closedBall 0 R`. -/
theorem holBd_cutoff_of_lipschitz {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {η : ℂ → ℝ} {Cη R : ℝ} (hη : HolBd (1/2) η Cη) (hR : 0 ≤ R)
    (hsupp : ∀ z, R < ‖z‖ → η z = 0)
    {v : ℂ → G} {L : ℝ} (hL : 0 ≤ L) (hv0 : v 0 = 0)
    (hvlip : ∀ z w, ‖z‖ ≤ R → ‖w‖ ≤ R → ‖v z - v w‖ ≤ L * ‖z - w‖) :
    HolBd (1/2) (fun z => η z • v z) (Cη * (2 * R + 1) * L) := by
  have hCη := hη.nonneg
  have hvb : ∀ z, ‖z‖ ≤ R → ‖v z‖ ≤ L * R := by
    intro z hz
    have h := hvlip z 0 hz (by rw [norm_zero]; exact hR)
    rw [hv0, sub_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hz hL)
  have hK : 0 ≤ Cη * (2 * R + 1) * L := by positivity
  have hstep : ∀ z w, ‖z‖ ≤ R →
      ‖η z • v z - η w • v w‖ ≤ Cη * (2 * R + 1) * L * ‖z - w‖ ^ (1 / 2 : ℝ) := by
    intro z w hz
    have hp : 0 ≤ ‖z - w‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hw : ‖w‖ ≤ R
    · have key : η z • v z - η w • v w = (η z - η w) • v z + η w • (v z - v w) := by
        rw [sub_smul, smul_sub]; abel
      rw [key]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h1 : ‖η z - η w‖ * ‖v z‖ ≤ (Cη * ‖z - w‖ ^ (1 / 2 : ℝ)) * (L * R) :=
        mul_le_mul (hη.holder z w) (hvb z hz) (norm_nonneg _) (mul_nonneg hCη hp)
      have h2 : ‖η w‖ * ‖v z - v w‖ ≤ Cη * (L * ‖z - w‖) :=
        mul_le_mul (hη.bound w) (hvlip z w hz hw) (norm_nonneg _) hCη
      have hzw : ‖z - w‖ ≤ (R + 1) * ‖z - w‖ ^ (1 / 2 : ℝ) := by
        rcases le_total ‖z - w‖ 1 with hle | hge
        · have hpow : ‖z - w‖ ≤ ‖z - w‖ ^ (1 / 2 : ℝ) := by
            conv_lhs => rw [← Real.rpow_one ‖z - w‖]
            exact Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) hle (by norm_num)
              (fun _ h1 => absurd h1 one_ne_zero)
          nlinarith [hp, hR]
        · have hpow : 1 ≤ ‖z - w‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow hge (by norm_num)
          have hdist : ‖z - w‖ ≤ 2 * R := by
            have := norm_sub_le z w
            linarith only [this, hz, hw]
          have hle2 : ‖z - w‖ ≤ (R + 1) * ‖z - w‖ ^ (1 / 2 : ℝ) := by
            have hsq : ‖z - w‖ = ‖z - w‖ ^ (1 / 2 : ℝ) * ‖z - w‖ ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hge)]
              norm_num
            have hrt : ‖z - w‖ ^ (1 / 2 : ℝ) ≤ R + 1 := by
              have hle' : ‖z - w‖ ≤ (R + 1) ^ 2 := by nlinarith [hR, sq_nonneg R]
              have h1' := Real.rpow_le_rpow (norm_nonneg _) hle' (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rw [← Real.rpow_natCast (R + 1) 2, ← Real.rpow_mul (by linarith only [hR])] at h1'
              norm_num at h1'
              exact h1'
            calc ‖z - w‖ = ‖z - w‖ ^ (1 / 2 : ℝ) * ‖z - w‖ ^ (1 / 2 : ℝ) := hsq
              _ ≤ (R + 1) * ‖z - w‖ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hrt hp
          exact hle2
      have h3 : Cη * (L * ‖z - w‖) ≤ Cη * (L * ((R + 1) * ‖z - w‖ ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzw hL) hCη
      nlinarith only [h1, h2, h3]
    · have hwgt : R < ‖w‖ := not_le.1 hw
      rw [hsupp w hwgt, zero_smul, sub_zero, norm_smul]
      have hηw : η z - η w = η z := by rw [hsupp w hwgt, sub_zero]
      have h1 : ‖η z‖ ≤ Cη * ‖z - w‖ ^ (1 / 2 : ℝ) := by
        rw [← hηw]; exact hη.holder z w
      have h2 := mul_le_mul h1 (hvb z hz) (norm_nonneg _) (mul_nonneg hCη hp)
      have hpos : 0 ≤ Cη * (R + 1) * L * ‖z - w‖ ^ (1 / 2 : ℝ) := by positivity
      nlinarith only [h2, hpos]
  refine ⟨hK, fun z => ?_, fun z w => ?_⟩
  · by_cases hz : ‖z‖ ≤ R
    · rw [norm_smul]
      have h1 := mul_le_mul (hη.bound z) (hvb z hz) (norm_nonneg _) hCη
      have hpos : 0 ≤ Cη * (R + 1) * L := by positivity
      nlinarith only [h1, hpos]
    · rw [hsupp z (not_le.1 hz), zero_smul, norm_zero]
      exact hK
  · by_cases hz : ‖z‖ ≤ R
    · exact hstep z w hz
    · by_cases hw : ‖w‖ ≤ R
      · rw [norm_sub_rev, norm_sub_rev z]
        exact hstep w z hw
      · rw [hsupp z (not_le.1 hz), hsupp w (not_le.1 hw), zero_smul, zero_smul, sub_zero, norm_zero]
        exact mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg
end
