import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg.LinearFrame
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg.HolderComp
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg.LinearStep
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Cauchy

/-!
# Quantitative interior `C^{m, 1/2}` bootstrap for `J`-holomorphic maps on `[-1/2, 1/2]²`

Proves `bubble_bootstrap`: for fixed `n : ℕ`, `B > 0`, and any `m : ℕ`, there exist a radius
`R ∈ (0, 1/3]` and a constant `A ≥ 0` depending only on `n, B, m` such that any `J`-holomorphic
map `u : ℝ × ℝ → NeckTarget n` on `[-1/2, 1/2]²` into `bubbleUnitBall n` with
`BubbleStructureNear n J (1/2)`, `∀ j ≤ m, ‖D^j J‖ ≤ B` on `bubbleUnitBall n`, and
`‖fderiv ℝ u‖ ≤ M` (`0 ≤ M ≤ 1/2`) admits, in the normalized frame `Φ` at `u(0,0)`, a global
cutoff extension `W : ℂ → Cn n` agreeing with `v(z) = Φ (u(z.re, z.im) - u(0, 0))` on `ball 0 R`
with `HC (1/2) m W (A * M)`.
-/

noncomputable section

open Set Metric Complex Filter Topology
open scoped ContDiff
open ImplicitAtlas.Full
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg

/-- The real-linear map sending `A : End(NeckTarget n)` to `(1/2) • (i ∘ Φ ∘ A ∘ Φ⁻¹)`. -/
def conjCoeffMap {n : ℕ} (Φ : AN.NeckTarget n ≃L[ℝ] Cn n) :
    (AN.NeckTarget n →L[ℝ] AN.NeckTarget n) →L[ℝ] (Cn n →L[ℝ] Cn n) :=
  (2 : ℝ)⁻¹ •
    ((ContinuousLinearMap.compL ℝ (Cn n) (Cn n) (Cn n) (mulI n)).comp
      ((ContinuousLinearMap.compL ℝ (Cn n) (AN.NeckTarget n) (Cn n)
        (Φ : AN.NeckTarget n →L[ℝ] Cn n)).comp
        ((ContinuousLinearMap.compL ℝ (Cn n) (AN.NeckTarget n) (AN.NeckTarget n)).flip
          (Φ.symm : Cn n →L[ℝ] AN.NeckTarget n))))

theorem conjCoeffMap_apply {n : ℕ} (Φ : AN.NeckTarget n ≃L[ℝ] Cn n)
    (A : AN.NeckTarget n →L[ℝ] AN.NeckTarget n) (x : Cn n) :
    conjCoeffMap Φ A x = (2 : ℝ)⁻¹ • (I • Φ (A (Φ.symm x))) := rfl

theorem norm_conjCoeffMap_le {n : ℕ} (Φ : AN.NeckTarget n ≃L[ℝ] Cn n)
    (hΦ : ‖(Φ : AN.NeckTarget n →L[ℝ] Cn n)‖ ≤ 3)
    (hΦs : ‖(Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)‖ ≤ 2) :
    ‖conjCoeffMap Φ‖ ≤ 3 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun A => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [conjCoeffMap_apply, norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul,
    Complex.norm_I, one_mul]
  have h1 : ‖Φ (A (Φ.symm x))‖ ≤ ‖(Φ : AN.NeckTarget n →L[ℝ] Cn n)‖ * ‖A (Φ.symm x)‖ :=
    (Φ : AN.NeckTarget n →L[ℝ] Cn n).le_opNorm _
  have h2 : ‖A (Φ.symm x)‖ ≤ ‖A‖ * ‖Φ.symm x‖ := A.le_opNorm _
  have h3 : ‖Φ.symm x‖ ≤ ‖(Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)‖ * ‖x‖ :=
    (Φ.symm : Cn n →L[ℝ] AN.NeckTarget n).le_opNorm _
  have hA0 : 0 ≤ ‖A‖ := norm_nonneg _
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have h23 : ‖A (Φ.symm x)‖ ≤ ‖A‖ * (2 * ‖x‖) :=
    h2.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right hΦs hx0)) hA0)
  have h123 : ‖Φ (A (Φ.symm x))‖ ≤ 3 * (‖A‖ * (2 * ‖x‖)) :=
    h1.trans (mul_le_mul hΦ h23 (norm_nonneg _) (by norm_num))
  linarith only [h123]

theorem conjCoeffMap_sub_apply {n : ℕ} (Φ : AN.NeckTarget n ≃L[ℝ] Cn n)
    {A₀ A : AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    (hA₀ : ∀ v, Φ (A₀ v) = I • Φ v) (x : Cn n) :
    conjCoeffMap Φ (A - A₀) x = (2 : ℝ)⁻¹ • (x + I • Φ (A (Φ.symm x))) := by
  rw [conjCoeffMap_apply, ContinuousLinearMap.sub_apply, map_sub, hA₀, Φ.apply_symm_apply,
    smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]

theorem mem_square_of_norm_le_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    complexToProd z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  have hre : |z.re| ≤ 1 / 2 := (abs_re_le_norm_c z).trans hz
  have him : |z.im| ≤ 1 / 2 := (abs_im_le_norm_c z).trans hz
  rw [abs_le] at hre him
  refine ⟨⟨?_, hre.2⟩, ⟨?_, him.2⟩⟩
  · change -1 / 2 ≤ z.re; linarith only [hre.1]
  · change -1 / 2 ≤ z.im; linarith only [him.1]

theorem norm_re_im_le_of_norm_le {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) :
    |z.re| ≤ r ∧ |z.im| ≤ r :=
  ⟨(abs_re_le_norm_c z).trans hz, (abs_im_le_norm_c z).trans hz⟩

theorem bump_eventuallyEq_zero {χ : ContDiffBump (0 : ℂ)} {z : ℂ} (hz : χ.rOut < ‖z‖) :
    (χ : ℂ → ℝ) =ᶠ[𝓝 z] (fun _ => 0) := by
  have h : (χ : ℂ → ℝ) =ᶠ[𝓝 z] 0 := by
    rw [← not_mem_tsupport_iff_eventuallyEq, χ.tsupport_eq, mem_closedBall, dist_zero_right]
    exact not_le.2 hz
  exact h

/-- Normalized hypotheses for a `J`-holomorphic map `u` on `[-1/2, 1/2]²`. -/
structure BubbleMapHyp (n m : ℕ) (B M : ℝ)
    (J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n)
    (u : ℝ × ℝ → AN.NeckTarget n) : Prop where
  near : AN.BubbleStructureNear n J (1 / 2)
  jbound : ∀ j ≤ m, ∀ x ∈ AN.bubbleUnitBall n, ‖iteratedFDeriv ℝ j J x‖ ≤ B
  smooth : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2), ContDiffAt ℝ ⊤ u z
  hol : ∀ s t : ℝ, |s| ≤ 1 / 2 → |t| ≤ 1 / 2 →
    u (s, t) ∈ AN.bubbleUnitBall n ∧
    fderiv ℝ u (s, t) (0, 1) = J (u (s, t)) (fderiv ℝ u (s, t) (1, 0))
  m_nonneg : 0 ≤ M
  m_le : M ≤ 1 / 2
  grad : ∀ s t : ℝ, |s| ≤ 1 / 2 → |t| ≤ 1 / 2 → ‖fderiv ℝ u (s, t)‖ ≤ M

theorem BubbleMapHyp.mono_order {n m₁ m₂ : ℕ} {B M : ℝ}
    {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    {u : ℝ × ℝ → AN.NeckTarget n} (h : BubbleMapHyp n m₂ B M J u) (hle : m₁ ≤ m₂) :
    BubbleMapHyp n m₁ B M J u :=
  ⟨h.near, fun j hj => h.jbound j (hj.trans hle), h.smooth, h.hol, h.m_nonneg, h.m_le, h.grad⟩

/-- Derivative and Cauchy-Riemann properties of `v z = Φ (u (z.re, z.im) - u (0, 0))`. -/
theorem framed_map_props {n m : ℕ} {B M : ℝ}
    {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    {u : ℝ × ℝ → AN.NeckTarget n} (hu : BubbleMapHyp n m B M J u)
    (Φ : AN.NeckTarget n ≃L[ℝ] Cn n)
    (hΦ : ‖(Φ : AN.NeckTarget n →L[ℝ] Cn n)‖ ≤ 3) :
    let v : ℂ → Cn n := fun z => Φ (u (complexToProd z) - u (0, 0))
    v 0 = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ContDiffAt ℝ ⊤ v z) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖fderiv ℝ v z‖ ≤ 3 * M) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      pd I v z = Φ (J (u (complexToProd z)) (Φ.symm (pd 1 v z)))) := by
  intro v
  have hv0 : v 0 = 0 := by
    simp only [v, complexToProd_apply, Complex.zero_re, Complex.zero_im, sub_self, map_zero]
  have hsmooth : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ContDiffAt ℝ ⊤ v z := by
    intro z hz
    have h1 : ContDiffAt ℝ ⊤ u (complexToProd z) := hu.smooth _ (mem_square_of_norm_le_half hz)
    have h2 : ContDiffAt ℝ ⊤ (fun x : ℂ => u (complexToProd x) - u (0, 0)) z :=
      (h1.comp z (complexToProd : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffAt).sub contDiffAt_const
    exact (Φ : AN.NeckTarget n →L[ℝ] Cn n).contDiff.contDiffAt.comp z h2
  have hfderiv : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      HasFDerivAt v
        ((Φ : AN.NeckTarget n →L[ℝ] Cn n).comp
          ((fderiv ℝ u (complexToProd z)).comp (complexToProd : ℂ →L[ℝ] ℝ × ℝ))) z := by
    intro z hz
    have hud : DifferentiableAt ℝ u (complexToProd z) :=
      (hu.smooth _ (mem_square_of_norm_le_half hz)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun x : ℂ => u (complexToProd x) - u (0, 0))
        ((fderiv ℝ u (complexToProd z)).comp (complexToProd : ℂ →L[ℝ] ℝ × ℝ)) z :=
      (hud.hasFDerivAt.comp z (complexToProd : ℂ →L[ℝ] ℝ × ℝ).hasFDerivAt).sub_const _
    exact (Φ : AN.NeckTarget n →L[ℝ] Cn n).hasFDerivAt.comp z h1
  refine ⟨hv0, hsmooth, fun z hz => ?_, fun z hz => ?_⟩
  · rw [(hfderiv z hz).fderiv]
    have hre_im := norm_re_im_le_of_norm_le hz
    have hg : ‖fderiv ℝ u (complexToProd z)‖ ≤ M := hu.grad z.re z.im hre_im.1 hre_im.2
    have h1 := ContinuousLinearMap.opNorm_comp_le (Φ : AN.NeckTarget n →L[ℝ] Cn n)
      ((fderiv ℝ u (complexToProd z)).comp (complexToProd : ℂ →L[ℝ] ℝ × ℝ))
    have h2 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ u (complexToProd z))
      (complexToProd : ℂ →L[ℝ] ℝ × ℝ)
    have h3 : ‖(fderiv ℝ u (complexToProd z)).comp (complexToProd : ℂ →L[ℝ] ℝ × ℝ)‖ ≤ M := by
      refine h2.trans ?_
      have := mul_le_mul hg norm_complexToProd_le (norm_nonneg _) hu.m_nonneg
      linarith only [this]
    refine h1.trans ?_
    exact mul_le_mul hΦ h3 (norm_nonneg _) (by norm_num)
  · have hre_im := norm_re_im_le_of_norm_le hz
    have hhol := (hu.hol z.re z.im hre_im.1 hre_im.2).2
    have hp1 : pd 1 v z = Φ (fderiv ℝ u (complexToProd z) (1, 0)) := by
      simp only [pd, (hfderiv z hz).fderiv, ContinuousLinearMap.comp_apply, complexToProd_apply,
        Complex.one_re, Complex.one_im]
      rfl
    have hpI : pd I v z = Φ (fderiv ℝ u (complexToProd z) (0, 1)) := by
      simp only [pd, (hfderiv z hz).fderiv, ContinuousLinearMap.comp_apply, complexToProd_apply,
        Complex.I_re, Complex.I_im]
      rfl
    rw [hpI, hp1, Φ.symm_apply_apply]
    exact congrArg Φ hhol

/-- Linear-in-`M` `HC (1/2) m` bound for the cutoff right-hand side `kr`. -/
theorem kr_HC_bound {n m : ℕ} {χ : ℂ → ℝ} {Vr : ℂ → Cn n} {br : ℂ → Cn n →L[ℝ] Cn n}
    {Cχ1 Cχ2 Am εm M : ℝ} (hCχ1 : 0 ≤ Cχ1) (hCχ2 : 0 ≤ Cχ2) (hAm : 0 ≤ Am)
    (hεm : 0 ≤ εm) (hM : 0 ≤ M)
    (hχ1 : HC (1 / 2) m (pd 1 χ) Cχ1) (hχ2 : HC (1 / 2) m (pd I χ) Cχ2)
    (hVr : HC (1 / 2) m Vr (Am * M)) (hbr : HC (1 / 2) m br εm) :
    HC (1 / 2) m
      (fun z => (2 : ℝ)⁻¹ • (pd 1 χ z • Vr z + I • (pd I χ z • Vr z)) - br z (pd 1 χ z • Vr z))
      (((2 : ℝ)⁻¹ * (2 ^ (m + 1) * Cχ1 * Am + 2 ^ (m + 1) * Cχ2 * Am) +
        2 ^ (m + 1) * εm * (2 ^ (m + 1) * Cχ1 * Am)) * M) := by
  have ht1 : HC (1 / 2) m (fun z => scal (pd 1 χ z) (Vr z)) (2 ^ (m + 1) * Cχ1 * (Am * M)) :=
    HC.scalar hχ1 hVr
  have ht2 : HC (1 / 2) m (fun z => scal (pd I χ z) (Vr z)) (2 ^ (m + 1) * Cχ2 * (Am * M)) :=
    HC.scalar hχ2 hVr
  have hmulI : ‖mulI n‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, mulI_apply, norm_smul, Complex.norm_I, one_mul]
  have ht2I : HC (1 / 2) m (fun z => mulI n (scal (pd I χ z) (Vr z)))
      (2 ^ (m + 1) * Cχ2 * (Am * M)) :=
    (ht2.clm (mulI n)).mono (mul_le_of_le_one_left (by positivity) hmulI)
  have hhalf : ‖((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Cn n) : Cn n →L[ℝ] Cn n)‖ ≤ 2⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
  have ht12 : HC (1 / 2) m
      (fun z => ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Cn n))
        (scal (pd 1 χ z) (Vr z) + mulI n (scal (pd I χ z) (Vr z))))
      ((2 : ℝ)⁻¹ * (2 ^ (m + 1) * Cχ1 * (Am * M) + 2 ^ (m + 1) * Cχ2 * (Am * M))) :=
    ((ht1.add ht2I).clm _).mono (mul_le_mul_of_nonneg_right hhalf (by positivity))
  have hbil : HC (1 / 2) m (fun z => br z (scal (pd 1 χ z) (Vr z)))
      (2 ^ (m + 1) * εm * (2 ^ (m + 1) * Cχ1 * (Am * M))) := by
    have h1 := HC.bilin (ContinuousLinearMap.id ℝ (Cn n →L[ℝ] Cn n)) hbr ht1
    refine h1.mono ?_
    have hid : ‖ContinuousLinearMap.id ℝ (Cn n →L[ℝ] Cn n)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have h2 : 2 ^ (m + 1) * ‖ContinuousLinearMap.id ℝ (Cn n →L[ℝ] Cn n)‖ ≤
        (2 : ℝ) ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left hid (by positivity)
    rw [mul_one] at h2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hεm) (by positivity)
  have hneg : ‖(-ContinuousLinearMap.id ℝ (Cn n) : Cn n →L[ℝ] Cn n)‖ ≤ 1 := by
    rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
  have ht3 : HC (1 / 2) m (fun z => (-ContinuousLinearMap.id ℝ (Cn n)) (br z (scal (pd 1 χ z) (Vr z))))
      (2 ^ (m + 1) * εm * (2 ^ (m + 1) * Cχ1 * (Am * M))) :=
    (hbil.clm _).mono (mul_le_of_le_one_left (by positivity) hneg)
  have hsum := ht12.add ht3
  have hfun : (fun z =>
      ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (Cn n))
        (scal (pd 1 χ z) (Vr z) + mulI n (scal (pd I χ z) (Vr z))) +
      (-ContinuousLinearMap.id ℝ (Cn n)) (br z (scal (pd 1 χ z) (Vr z)))) =
      (fun z => (2 : ℝ)⁻¹ • (pd 1 χ z • Vr z + I • (pd I χ z • Vr z)) - br z (pd 1 χ z • Vr z)) := by
    funext z
    simp only [scal, mulI, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.neg_apply, sub_eq_add_neg]
  rw [hfun] at hsum
  refine hsum.mono (le_of_eq ?_)
  ring

/-- Base case `m = 0` of the quantitative bootstrap. -/
theorem bubble_bootstrap_base (n : ℕ) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 3 ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ (J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n)
        (u : ℝ × ℝ → AN.NeckTarget n) (M : ℝ),
        BubbleMapHyp n 0 B M J u →
        ∀ (Φ : AN.NeckTarget n ≃L[ℝ] Cn n),
          (∀ v, Φ (J (u (0, 0)) v) = I • Φ v) →
          ‖(Φ : AN.NeckTarget n →L[ℝ] Cn n)‖ ≤ 3 →
          ‖(Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)‖ ≤ 2 →
          ∃ W : ℂ → Cn n,
            (∀ z ∈ ball (0 : ℂ) R, W z = Φ (u (complexToProd z) - u (0, 0))) ∧
            HC (1 / 2) 0 W (A * M) := by
  let η₀ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩
  obtain ⟨Cη, hCη, hη_hc⟩ := exists_HC_of_compact (α := 1 / 2) (by norm_num) (by norm_num) 0
    η₀.contDiff η₀.hasCompactSupport
  have hη_hol : HolBd (1 / 2) (η₀ : ℂ → ℝ) Cη := hη_hc
  refine ⟨1 / 4, by norm_num, by norm_num, Cη * (2 * (1 / 3) + 1) * 3, by positivity, ?_⟩
  intro J u M hu Φ _ hΦ _
  set v : ℂ → Cn n := fun z => Φ (u (complexToProd z) - u (0, 0)) with hv_def
  obtain ⟨hv0, hvsmooth, hvgrad, _⟩ := framed_map_props hu Φ hΦ
  refine ⟨fun z => η₀ z • v z, fun z hz => ?_, ?_⟩
  · have h1 : η₀ z = 1 := η₀.one_of_mem_closedBall
      (by rw [mem_closedBall, dist_zero_right]; rw [mem_ball, dist_zero_right] at hz; exact hz.le)
    dsimp only
    rw [h1, one_smul]
  · have hvlip : ∀ z w : ℂ, ‖z‖ ≤ 1 / 3 → ‖w‖ ≤ 1 / 3 → ‖v z - v w‖ ≤ (3 * M) * ‖z - w‖ := by
      intro z w hz hw
      refine (convex_closedBall (0 : ℂ) (1 / 3)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun x hx => (hvsmooth x (by
          rw [mem_closedBall, dist_zero_right] at hx; linarith only [hx])).differentiableAt
          (by simp))
        (fun x hx => hvgrad x (by
          rw [mem_closedBall, dist_zero_right] at hx; linarith only [hx]))
        (by rw [mem_closedBall, dist_zero_right]; exact hw)
        (by rw [mem_closedBall, dist_zero_right]; exact hz)
    have hsupp : ∀ z : ℂ, 1 / 3 < ‖z‖ → η₀ z = 0 := fun z hz =>
      η₀.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
    have hbd := holBd_cutoff_of_lipschitz hη_hol (by norm_num : (0 : ℝ) ≤ 1 / 3) hsupp
      (by linarith only [hu.m_nonneg] : 0 ≤ 3 * M) hv0 hvlip
    have heq : Cη * (2 * (1 / 3) + 1) * (3 * M) = Cη * (2 * (1 / 3) + 1) * 3 * M := by ring
    rwa [heq] at hbd

/-- Choose a zoom scale `r ∈ (0, 1/3]` small enough for both domain containment (`3 * r < Rm`)
and perturbation smallness (`cH * r^(1/2) ≤ 1`, `cB * r^(1/2) ≤ εm`). -/
theorem exists_bootstrap_scale {Rm cH cB εm : ℝ} (hRm0 : 0 < Rm) (hRm13 : Rm ≤ 1 / 3)
    (hεm0 : 0 < εm) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ 3 * r < Rm ∧ r ≤ 1 / 3 ∧
      cH * r ^ (1 / 2 : ℝ) ≤ 1 ∧ cB * r ^ (1 / 2 : ℝ) ≤ εm := by
  let S : ℝ := max 1 (max cH cB)
  have hS1 : 1 ≤ S := le_max_left _ _
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  let t : ℝ := min 1 (min (Rm / 4) (min (1 / S) (εm / S)))
  have ht0 : 0 < t := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have ht1 : t ≤ 1 := min_le_left _ _
  let r : ℝ := t ^ 2
  have hr0 : 0 < r := sq_pos_of_pos ht0
  have hr1 : r ≤ 1 := by
    calc r = t * t := sq t
      _ ≤ 1 * 1 := mul_le_mul ht1 ht1 ht0.le zero_le_one
      _ = 1 := one_mul 1
  have hr_le_t : r ≤ t := by
    calc r = t * t := sq t
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht1 ht0.le
      _ = t := mul_one t
  have h3r : 3 * r < Rm := by
    have htRm : t ≤ Rm / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hr_le_t, htRm, hRm0]
  have hr_le_third : r ≤ 1 / 3 := by linarith only [h3r, hRm13]
  have hr_sqrt : r ^ (1 / 2 : ℝ) = t := by
    rw [show r = t ^ (2 : ℕ) from rfl, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
    norm_num
  have hδ1 : cH * r ^ (1 / 2 : ℝ) ≤ 1 := by
    rw [hr_sqrt]
    have htS : t ≤ 1 / S := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have hcHS : cH ≤ S := (le_max_left _ _).trans (le_max_right _ _)
    calc cH * t ≤ S * (1 / S) := mul_le_mul hcHS htS ht0.le hS0.le
      _ = 1 := mul_one_div_cancel hS0.ne'
  have hεb : cB * r ^ (1 / 2 : ℝ) ≤ εm := by
    rw [hr_sqrt]
    have htS : t ≤ εm / S := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hcBS : cB ≤ S := (le_max_right _ _).trans (le_max_right _ _)
    calc cB * t ≤ S * (εm / S) := mul_le_mul hcBS htS ht0.le hS0.le
      _ = εm := mul_div_cancel₀ εm hS0.ne'
  exact ⟨r, hr0, hr1, h3r, hr_le_third, hδ1, hεb⟩

/-- Build the cut-off perturbation coefficient `br` on `ball 0 3` with `HC (1/2) m br εm` and
the PDE relation `br z (pd 1 Vr z) = (1/2) (pd 1 Vr z + i pd I Vr z)` for `‖z‖ ≤ 2`. -/
theorem build_perturbation_br {n m : ℕ} {B Rm Am Cχb Kres εm r M : ℝ}
    {χb : ContDiffBump (0 : ℂ)} (hχb_in : χb.rIn = 2) (hχb_out : χb.rOut = 3)
    (hB : 0 < B) (hRm0 : 0 < Rm) (hRm13 : Rm ≤ 1 / 3) (hAm0 : 0 ≤ Am)
    (hKres : 0 ≤ Kres)
    (hχb : HC (1 / 2) m (χb : ℂ → ℝ) Cχb)
    (hRes : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (W : ℂ → G) (C : ℝ)
      (z₀ : ℂ) (r' : ℝ), 0 < r' → r' ≤ 1 → HC (1 / 2) m W C →
        HC (1 / 2) m (fun z => χb z • (W (z₀ + r' • z) - W z₀)) (Kres * C * r' ^ (1 / 2 : ℝ)))
    (hr0 : 0 < r) (hr1 : r ≤ 1) (h3r : 3 * r < Rm)
    (hδ1 : Kres * (2 * Am * (1 / 2)) * r ^ (1 / 2 : ℝ) ≤ 1)
    (hεb : 2 ^ (m + 1) * Cχb * (3 * (compConst m B * (Kres * (2 * Am * (1 / 2))))) *
      r ^ (1 / 2 : ℝ) ≤ εm)
    {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    {u : ℝ × ℝ → AN.NeckTarget n} (hu : BubbleMapHyp n (m + 1) B M J u)
    {Φ : AN.NeckTarget n ≃L[ℝ] Cn n}
    (hΦA : ∀ v, Φ (J (u (0, 0)) v) = I • Φ v)
    (hΦ : ‖(Φ : AN.NeckTarget n →L[ℝ] Cn n)‖ ≤ 3)
    (hΦs : ‖(Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)‖ ≤ 2)
    {Wm : ℂ → Cn n}
    (hWm_eq : ∀ z ∈ ball (0 : ℂ) Rm, Wm z = Φ (u (complexToProd z) - u (0, 0)))
    (hWm_HC : HC (1 / 2) m Wm (Am * M)) :
    ∃ br : ℂ → Cn n →L[ℝ] Cn n,
      HC (1 / 2) m br εm ∧
      (∀ z : ℂ, 3 < ‖z‖ → br z = 0) ∧
      (∀ z : ℂ, ‖z‖ ≤ 2 →
        br z (pd 1 (fun x => Wm (r • x)) z) =
          (2 : ℝ)⁻¹ • (pd 1 (fun x => Wm (r • x)) z + I • pd I (fun x => Wm (r • x)) z)) := by
  set y₀ : AN.NeckTarget n := u (0, 0) with hy₀_def
  set v : ℂ → Cn n := fun z => Φ (u (complexToProd z) - y₀) with hv_def
  obtain ⟨hv0, hvsmooth, _, hvhol⟩ := framed_map_props hu Φ hΦ
  have hM0 : 0 ≤ M := hu.m_nonneg
  have hWm0 : Wm 0 = 0 := by
    rw [hWm_eq 0 (mem_ball_self hRm0)]
    exact hv0
  have hy₀_mem : y₀ ∈ AN.bubbleUnitBall n := (hu.hol 0 0 (by norm_num) (by norm_num)).1
  have hcomp0 : 0 ≤ compConst m B := compConst_nonneg hB.le m
  set hrf : ℂ → AN.NeckTarget n :=
    fun z => χb z • (Φ.symm (Wm (0 + r • z)) - Φ.symm (Wm 0)) with hhrf_def
  have hhrf_HC : HC (1 / 2) m hrf (Kres * (2 * Am * (1 / 2)) * r ^ (1 / 2 : ℝ)) := by
    have hWsym : HC (1 / 2) m (fun z => Φ.symm (Wm z)) (2 * (Am * M)) :=
      (hWm_HC.clm (Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)).mono
        (mul_le_mul_of_nonneg_right hΦs (by positivity))
    have h1 := hRes (fun z => Φ.symm (Wm z)) (2 * (Am * M)) 0 r hr0 hr1 hWsym
    refine h1.mono ?_
    have hMle : 2 * (Am * M) ≤ 2 * Am * (1 / 2) := by
      have := mul_le_mul_of_nonneg_left hu.m_le (by positivity : 0 ≤ 2 * Am)
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left hMle hKres
    exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le _)
  have hhrf_ball : ∀ z : ℂ, y₀ + hrf z ∈ AN.bubbleUnitBall n := by
    intro z
    by_cases hz : ‖z‖ < 3
    · have hrz : r • z ∈ ball (0 : ℂ) Rm := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
        have h1 : r * ‖z‖ < r * 3 := mul_lt_mul_of_pos_left hz hr0
        linarith only [h1, h3r]
      have hWrz : Wm (r • z) = v (r • z) := hWm_eq (r • z) hrz
      have hrz_half : ‖r • z‖ ≤ 1 / 2 := by
        rw [mem_ball, dist_zero_right] at hrz
        linarith only [hrz, hRm13]
      have hre_im := norm_re_im_le_of_norm_le hrz_half
      have hurz : u (complexToProd (r • z)) ∈ AN.bubbleUnitBall n :=
        (hu.hol (r • z).re (r • z).im hre_im.1 hre_im.2).1
      have hval : y₀ + hrf z = (1 - χb z) • y₀ + χb z • u (complexToProd (r • z)) := by
        simp only [hrf, zero_add, hWm0, map_zero, sub_zero, hWrz, v, Φ.symm_apply_apply]
        module
      rw [hval]
      exact bubbleUnitBall_convex n hy₀_mem hurz (sub_nonneg.2 χb.le_one) χb.nonneg
        (sub_add_cancel 1 (χb z))
    · have hz3 : χb.rOut ≤ ‖z‖ := by rw [hχb_out]; exact not_lt.1 hz
      have hχ0' : χb z = 0 := χb.zero_of_le_dist (by rw [dist_zero_right]; exact hz3)
      simp only [hrf, hχ0', zero_smul, add_zero]
      exact hy₀_mem
  let br : ℂ → Cn n →L[ℝ] Cn n :=
    fun z => scal (χb z) (conjCoeffMap Φ (J (y₀ + hrf z) - J y₀))
  refine ⟨br, ?_, ?_, ?_⟩
  · have hJcomp : HC (1 / 2) m (fun z => J (y₀ + hrf z) - J y₀)
        (compConst m B * (Kres * (2 * Am * (1 / 2)) * r ^ (1 / 2 : ℝ))) :=
      HC_comp_on_convex (α := 1 / 2) m (bubbleUnitBall_isOpen n)
        (bubbleUnitBall_convex n) hu.near.1 hB.le hu.jbound hy₀_mem hδ1 hhrf_ball hhrf_HC
    have hJconj : HC (1 / 2) m (fun z => conjCoeffMap Φ (J (y₀ + hrf z) - J y₀))
        (3 * (compConst m B * (Kres * (2 * Am * (1 / 2)) * r ^ (1 / 2 : ℝ)))) :=
      (hJcomp.clm (conjCoeffMap Φ)).mono
        (mul_le_mul_of_nonneg_right (norm_conjCoeffMap_le Φ hΦ hΦs) (by positivity))
    refine (HC.scalar hχb hJconj).mono ?_
    have heq : 2 ^ (m + 1) * Cχb * (3 * (compConst m B * (Kres * (2 * Am * (1 / 2)) * r ^ (1 / 2 : ℝ)))) =
        2 ^ (m + 1) * Cχb * (3 * (compConst m B * (Kres * (2 * Am * (1 / 2))))) * r ^ (1 / 2 : ℝ) := by
      ring
    rw [heq]
    exact hεb
  · intro z hz
    have h0 : χb z = 0 := χb.zero_of_le_dist (by rw [dist_zero_right, hχb_out]; exact hz.le)
    change scal (χb z) _ = 0
    rw [h0, scal_zero]
  · intro z hz
    have hz3 : ‖z‖ < 3 := by linarith only [hz]
    have hχb1 : χb z = 1 :=
      χb.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, hχb_in]; exact hz)
    have hrz : r • z ∈ ball (0 : ℂ) Rm := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
      have h1 : r * ‖z‖ ≤ r * 2 := mul_le_mul_of_nonneg_left hz hr0.le
      linarith only [h1, h3r, hr0]
    have hrz_half : ‖r • z‖ ≤ 1 / 2 := by
      rw [mem_ball, dist_zero_right] at hrz
      linarith only [hrz, hRm13]
    have hyhrf : y₀ + hrf z = u (complexToProd (r • z)) := by
      simp only [hrf, hχb1, one_smul, zero_add, hWm0, map_zero, sub_zero,
        hWm_eq (r • z) hrz, v, Φ.symm_apply_apply]
      abel
    have hVr_eq : (fun x : ℂ => Wm (r • x)) =ᶠ[𝓝 z] fun x => v (r • x) := by
      have hopen : IsOpen ((fun x : ℂ => r • x) ⁻¹' ball (0 : ℂ) Rm) :=
        isOpen_ball.preimage (continuous_const.smul continuous_id)
      filter_upwards [hopen.mem_nhds hrz] with x hx
      exact hWm_eq (r • x) hx
    have hpd_r : ∀ e : ℂ, pd e (fun x => Wm (r • x)) z = r • pd e v (r • z) := by
      intro e
      have hvd : DifferentiableAt ℝ v (r • z) :=
        (hvsmooth (r • z) hrz_half).differentiableAt (by simp)
      have hsc : HasFDerivAt (fun x : ℂ => r • x) (r • ContinuousLinearMap.id ℝ ℂ) z :=
        (hasFDerivAt_id z).const_smul r
      have hcomp : HasFDerivAt (fun x : ℂ => v (r • x))
          ((fderiv ℝ v (r • z)).comp (r • ContinuousLinearMap.id ℝ ℂ)) z :=
        hvd.hasFDerivAt.comp z hsc
      simp only [pd, hVr_eq.fderiv_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_smul]
    change scal (χb z) (conjCoeffMap Φ (J (y₀ + hrf z) - J y₀)) (pd 1 (fun x => Wm (r • x)) z) = _
    rw [hχb1, scal_one, hyhrf, conjCoeffMap_sub_apply Φ hΦA]
    rw [hpd_r 1, hpd_r I, map_smul Φ.symm, map_smul (J _), map_smul Φ, hvhol (r • z) hrz_half]

/-- Inductive step `m → m + 1` of the quantitative bootstrap. -/
theorem bubble_bootstrap_step (n m : ℕ) (B Rm Am : ℝ) (hB : 0 < B)
    (hRm0 : 0 < Rm) (hRm13 : Rm ≤ 1 / 3) (hAm0 : 0 ≤ Am)
    (hIH : ∀ (J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n)
      (u : ℝ × ℝ → AN.NeckTarget n) (M : ℝ),
      BubbleMapHyp n m B M J u →
      ∀ (Φ : AN.NeckTarget n ≃L[ℝ] Cn n),
        (∀ v, Φ (J (u (0, 0)) v) = I • Φ v) →
        ‖(Φ : AN.NeckTarget n →L[ℝ] Cn n)‖ ≤ 3 →
        ‖(Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)‖ ≤ 2 →
        ∃ W : ℂ → Cn n,
          (∀ z ∈ ball (0 : ℂ) Rm, W z = Φ (u (complexToProd z) - u (0, 0))) ∧
          HC (1 / 2) m W (Am * M)) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 3 ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ (J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n)
        (u : ℝ × ℝ → AN.NeckTarget n) (M : ℝ),
        BubbleMapHyp n (m + 1) B M J u →
        ∀ (Φ : AN.NeckTarget n ≃L[ℝ] Cn n),
          (∀ v, Φ (J (u (0, 0)) v) = I • Φ v) →
          ‖(Φ : AN.NeckTarget n →L[ℝ] Cn n)‖ ≤ 3 →
          ‖(Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)‖ ≤ 2 →
          ∃ W : ℂ → Cn n,
            (∀ z ∈ ball (0 : ℂ) R, W z = Φ (u (complexToProd z) - u (0, 0))) ∧
            HC (1 / 2) (m + 1) W (A * M) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let χb : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  obtain ⟨Cχ0, hCχ0, hχ0⟩ := exists_HC_of_compact (α := 1 / 2) (by norm_num) (by norm_num) 0
    χ.contDiff χ.hasCompactSupport
  obtain ⟨Cχ1, hCχ1, hχ1⟩ := exists_HC_of_compact (α := 1 / 2) (by norm_num) (by norm_num) m
    (contDiff_pd χ.contDiff 1) (hasCompactSupport_pd χ.hasCompactSupport 1)
  obtain ⟨Cχ2, hCχ2, hχ2⟩ := exists_HC_of_compact (α := 1 / 2) (by norm_num) (by norm_num) m
    (contDiff_pd χ.contDiff I) (hasCompactSupport_pd χ.hasCompactSupport I)
  obtain ⟨Cχb, hCχb, hχb⟩ := exists_HC_of_compact (α := 1 / 2) (by norm_num) (by norm_num) m
    χb.contDiff χb.hasCompactSupport
  obtain ⟨Kres, hKres, hRes⟩ := exists_HC_rescale (α := 1 / 2) (by norm_num) (by norm_num) m
    χb χb.contDiff χb.hasCompactSupport
  obtain ⟨εm, hεm0, Lm, hLm0, hStep⟩ := exists_step_linear (cauchyOps n) m
  have hcomp0 : 0 ≤ compConst m B := compConst_nonneg hB.le m
  obtain ⟨r, hr0, hr1, h3r, hr_le_third, hδ1, hεb⟩ :=
    exists_bootstrap_scale (cH := Kres * (2 * Am * (1 / 2)))
      (cB := 2 ^ (m + 1) * Cχb * (3 * (compConst m B * (Kres * (2 * Am * (1 / 2))))))
      hRm0 hRm13 hεm0
  let Ck_coeff : ℝ :=
    (2 : ℝ)⁻¹ * (2 ^ (m + 1) * Cχ1 * Am + 2 ^ (m + 1) * Cχ2 * Am) +
      2 ^ (m + 1) * εm * (2 ^ (m + 1) * Cχ1 * Am)
  let Cu_coeff : ℝ := 2 * Cχ0 * Am
  let Aprime : ℝ := max Cu_coeff (Lm * Ck_coeff)
  have hAprime0 : 0 ≤ Aprime := le_trans (by positivity) (le_max_left _ _)
  let A_next : ℝ := Aprime * (max 1 |r⁻¹|) ^ (m + 1 + 1)
  refine ⟨r, hr0, hr_le_third, A_next, by positivity, ?_⟩
  intro J u M hu Φ hΦA hΦ hΦs
  set v : ℂ → Cn n := fun z => Φ (u (complexToProd z) - u (0, 0))
  obtain ⟨_, hvsmooth, _, _⟩ := framed_map_props hu Φ hΦ
  obtain ⟨Wm, hWm_eq, hWm_HC⟩ := hIH J u M (hu.mono_order (Nat.le_succ m)) Φ hΦA hΦ hΦs
  have hM0 : 0 ≤ M := hu.m_nonneg
  obtain ⟨br, hbr_HC, hbr_supp, hbr_eq⟩ :=
    build_perturbation_br (rfl : χb.rIn = 2) (rfl : χb.rOut = 3)
      hB hRm0 hRm13 hAm0 hKres hχb hRes hr0 hr1 h3r hδ1 hεb hu hΦA hΦ hΦs hWm_eq hWm_HC
  let Vr : ℂ → Cn n := fun z => Wm (r • z)
  have hVr_HC : HC (1 / 2) m Vr (Am * M) := by
    have h1 := HC.comp_affine (α := 1 / 2) (by norm_num) (by norm_num) hWm_HC r 0
    have hmax : max (1 : ℝ) |r| = 1 := by
      rw [abs_of_pos hr0, max_eq_left hr1]
    have hfun : (fun z : ℂ => Wm (r • z + 0)) = Vr := by funext z; simp only [Vr, add_zero]
    rw [hfun, hmax, one_pow, mul_one] at h1
    exact h1
  let Ur : ℂ → Cn n := fun z => χ z • Vr z
  have hUr_supp : ∀ z : ℂ, 3 < ‖z‖ → Ur z = 0 := by
    intro z hz
    have h0 : χ z = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; change (2 : ℝ) ≤ ‖z‖; linarith only [hz])
    change χ z • Vr z = 0
    rw [h0, zero_smul]
  have hVr_cd : ∀ z : ℂ, ‖z‖ < 3 → ContDiffAt ℝ 1 Vr z := by
    intro z hz
    have hrz : r • z ∈ ball (0 : ℂ) Rm := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
      have h1 : r * ‖z‖ < r * 3 := mul_lt_mul_of_pos_left hz hr0
      linarith only [h1, h3r]
    have hrz_le : ‖r • z‖ ≤ 1 / 2 := by
      rw [mem_ball, dist_zero_right] at hrz
      linarith only [hrz, hRm13]
    have hVr_eq : Vr =ᶠ[𝓝 z] fun x => v (r • x) := by
      have hopen : IsOpen ((fun x : ℂ => r • x) ⁻¹' ball (0 : ℂ) Rm) :=
        isOpen_ball.preimage (continuous_const.smul continuous_id)
      filter_upwards [hopen.mem_nhds hrz] with x hx
      exact hWm_eq (r • x) hx
    have hv_at : ContDiffAt ℝ 1 (fun x : ℂ => v (r • x)) z :=
      ((hvsmooth (r • z) hrz_le).of_le le_top).comp z
        (contDiff_const.smul contDiff_id).contDiffAt
    exact hv_at.congr_of_eventuallyEq hVr_eq
  have hUr_cd : ContDiff ℝ 1 Ur := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : ‖z‖ < 3
    · exact (χ.contDiff (n := 1)).contDiffAt.smul (hVr_cd z hz)
    · have hz2 : χ.rOut < ‖z‖ := by change (2 : ℝ) < ‖z‖; linarith only [not_lt.1 hz]
      refine (contDiffAt_const (c := (0 : Cn n))).congr_of_eventuallyEq ?_
      filter_upwards [bump_eventuallyEq_zero hz2] with x hx
      change χ x • Vr x = 0
      rw [show χ x = 0 from hx, zero_smul]
  have hUr_hol : HolBd (1 / 2) Ur (Cu_coeff * M) := by
    have h1 := HC.scalar (α := 1 / 2) (m := 0) hχ0 hVr_HC.holBd
    have heq : (2 : ℝ) ^ (0 + 1) * Cχ0 * (Am * M) = Cu_coeff * M := by
      dsimp only [Cu_coeff]; ring
    rw [heq] at h1
    exact h1
  let kr : ℂ → Cn n := fun z =>
    (2 : ℝ)⁻¹ • (pd 1 χ z • Vr z + I • (pd I χ z • Vr z)) - br z (pd 1 χ z • Vr z)
  have hUr_pde : ∀ z : ℂ, dbar Ur z = kr z + br z (dbar Ur z + dz Ur z) := fun z =>
    cutoff_equation_local (χ.contDiff (n := 1))
      (fun w hw => bump_eventuallyEq_zero (by change (2 : ℝ) < ‖w‖; exact hw))
      (fun w hw => (hVr_cd w (by linarith only [hw])).differentiableAt le_rfl)
      br hbr_eq z
  have hkr_supp : ∀ z : ℂ, 3 < ‖z‖ → kr z = 0 := by
    intro z hz
    have hχz := bump_eventuallyEq_zero (χ := χ) (z := z) (by change (2 : ℝ) < ‖z‖; linarith only [hz])
    have hp1 : pd 1 χ z = 0 := by simp [pd, hχz.fderiv_eq]
    have hpI : pd I χ z = 0 := by simp [pd, hχz.fderiv_eq]
    change (2 : ℝ)⁻¹ • (pd 1 χ z • Vr z + I • (pd I χ z • Vr z)) - br z (pd 1 χ z • Vr z) = 0
    rw [hp1, hpI, zero_smul, smul_zero, add_zero, smul_zero, map_zero, sub_zero]
  have hkr_HC : HC (1 / 2) m kr (Ck_coeff * M) :=
    kr_HC_bound hCχ1 hCχ2 hAm0 hεm0.le hM0 hχ1 hχ2 hVr_HC hbr_HC
  have hUr_HC1 : HC (1 / 2) (m + 1) Ur (Aprime * M) := by
    have h1 := hStep br kr Ur (Ck_coeff * M) (Cu_coeff * M) hbr_HC hbr_supp hkr_HC hkr_supp
      hUr_cd hUr_supp hUr_hol hUr_pde
    refine h1.mono (le_of_eq ?_)
    rw [← mul_assoc Lm Ck_coeff M, ← max_mul_of_nonneg _ _ hM0]
  refine ⟨fun z => Ur (r⁻¹ • z), fun z hz => ?_, ?_⟩
  · rw [mem_ball, dist_zero_right] at hz
    have hrz1 : ‖r⁻¹ • z‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, inv_mul_le_iff₀ hr0, mul_one]
      exact hz.le
    have hχ1' : χ (r⁻¹ • z) = 1 :=
      χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hrz1)
    have hsm : r • (r⁻¹ • z) = z := by
      rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have hzRm : z ∈ ball (0 : ℂ) Rm := by
      rw [mem_ball, dist_zero_right]
      linarith only [hz, h3r, hr0]
    change χ (r⁻¹ • z) • Wm (r • (r⁻¹ • z)) = _
    rw [hχ1', one_smul, hsm]
    exact hWm_eq z hzRm
  · have h1 := HC.comp_affine (α := 1 / 2) (by norm_num) (by norm_num) hUr_HC1 r⁻¹ 0
    have hfun : (fun z : ℂ => Ur (r⁻¹ • z + 0)) = fun z => Ur (r⁻¹ • z) := by
      funext z; rw [add_zero]
    have hconst : Aprime * M * max 1 |r⁻¹| ^ (m + 1 + 1) = A_next * M := by
      dsimp only [A_next]; ring
    rw [hfun, hconst] at h1
    exact h1

/-- Main inductive bootstrap: for every order `m`, there exist `R ∈ (0, 1/3]` and `A ≥ 0`
depending ONLY on `n, B, m` giving a global extension `W` of `v` on `ball 0 R` with
`HC (1/2) m W (A * M)`. -/
theorem bubble_bootstrap (n : ℕ) (B : ℝ) (hB : 0 < B) :
    ∀ m : ℕ, ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 3 ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ (J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n)
        (u : ℝ × ℝ → AN.NeckTarget n) (M : ℝ),
        BubbleMapHyp n m B M J u →
        ∀ (Φ : AN.NeckTarget n ≃L[ℝ] Cn n),
          (∀ v, Φ (J (u (0, 0)) v) = I • Φ v) →
          ‖(Φ : AN.NeckTarget n →L[ℝ] Cn n)‖ ≤ 3 →
          ‖(Φ.symm : Cn n →L[ℝ] AN.NeckTarget n)‖ ≤ 2 →
          ∃ W : ℂ → Cn n,
            (∀ z ∈ ball (0 : ℂ) R, W z = Φ (u (complexToProd z) - u (0, 0))) ∧
            HC (1 / 2) m W (A * M) := by
  intro m
  induction m with
  | zero => exact bubble_bootstrap_base n B
  | succ m ih =>
    obtain ⟨Rm, hRm0, hRm13, Am, hAm0, hIH⟩ := ih
    exact bubble_bootstrap_step n m B Rm Am hB hRm0 hRm13 hAm0 hIH

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg
end
