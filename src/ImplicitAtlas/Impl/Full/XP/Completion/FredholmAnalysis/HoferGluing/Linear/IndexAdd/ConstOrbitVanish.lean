import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.End
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Ends
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.Weak

/-!
# Vanishing theorem for translation-invariant Floer cylinder operators

Proves that any `1`-periodic locally `L²` weak solution `v` of `(Dinf L 0).WeakEquation univ v 0`
satisfying `e^{-δ |y 1|} v ∈ L²(strip01)` vanishes almost everywhere, whenever `L = endLimit d S`
is associated to a self-adjoint nondegenerate asymptotic operator `A` with spectral gap `gap > δ`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd

open Set Filter Topology MeasureTheory Metric Matrix
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op (weakEquation_of_weakDeriv)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation (endLimit Jm Jm_sq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_classical weak_congr)
open scoped ENNReal ContDiff RealInnerProductSpace

/-! ### 1. 1D ODE vanishing lemma for `E'' ≥ α² E` with subcritical exponential growth -/

private theorem deriv_plus_alpha_le_zero {E E' E'' : ℝ → ℝ} {α δ : ℝ}
    (hα : 0 < α) (hδα : 2 * δ < α)
    (hE0 : ∀ s, 0 ≤ E s)
    (hd1 : ∀ s, HasDerivAt E (E' s) s)
    (hd2 : ∀ s, HasDerivAt E' (E'' s) s)
    (hge : ∀ s, α ^ 2 * E s ≤ E'' s)
    (hint : IntegrableOn (fun s => Real.exp (-(2 * δ * s)) * E s) (Ici 0)) :
    ∀ s, E' s + α * E s ≤ 0 := by
  have hEc : Continuous E := continuous_iff_continuousAt.2 fun s => (hd1 s).continuousAt
  have hE'c : Continuous E' := continuous_iff_continuousAt.2 fun s => (hd2 s).continuousAt
  let G : ℝ → ℝ := fun s => Real.exp (-(α * s)) * (E' s + α * E s)
  have hGd : ∀ s, HasDerivAt G (Real.exp (-(α * s)) * (E'' s - α ^ 2 * E s)) s := by
    intro s
    have h1 : HasDerivAt (fun t => Real.exp (-(α * t))) (Real.exp (-(α * s)) * (-α)) s := by
      have ha : HasDerivAt (fun t => -(α * t)) (-α) s := by
        simpa using ((hasDerivAt_id s).const_mul α).neg
      exact ha.exp
    have h2 : HasDerivAt (fun t => E' t + α * E t) (E'' s + α * E' s) s :=
      (hd2 s).add ((hd1 s).const_mul α)
    convert h1.mul h2 using 1
    ring
  have hGmono : Monotone G := by
    refine monotone_of_deriv_nonneg (fun s => (hGd s).differentiableAt) fun s => ?_
    rw [(hGd s).deriv]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hge s))
  intro s₀
  by_contra hnot
  push_neg at hnot
  have hGs₀ : 0 < G s₀ := mul_pos (Real.exp_pos _) hnot
  set c := G s₀ with hc_def
  let H : ℝ → ℝ := fun s => Real.exp (α * s) * E s
  have hHd : ∀ s, HasDerivAt H (Real.exp (2 * α * s) * G s) s := by
    intro s
    have h1 : HasDerivAt (fun t => Real.exp (α * t)) (Real.exp (α * s) * α) s := by
      simpa using ((hasDerivAt_id s).const_mul α).exp
    convert h1.mul (hd1 s) using 1
    simp only [G]
    have hexp : Real.exp (2 * α * s) * Real.exp (-(α * s)) = Real.exp (α * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← mul_assoc, hexp]; ring
  have hGc : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      (hE'c.add (continuous_const.mul hEc))
  have hH_lb : ∀ s, s₀ ≤ s →
      (c / (2 * α)) * (Real.exp (2 * α * s) - Real.exp (2 * α * s₀)) ≤ H s := by
    intro s hs
    have hexp2 : Continuous (fun t : ℝ => Real.exp (2 * α * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hftc : ∫ t in s₀..s, Real.exp (2 * α * t) * G t = H s - H s₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hHd t)
        ((hexp2.mul hGc).intervalIntegrable _ _)
    have hprim : ∫ t in s₀..s, c * Real.exp (2 * α * t) =
        (c / (2 * α)) * (Real.exp (2 * α * s) - Real.exp (2 * α * s₀)) := by
      have hd : ∀ t, HasDerivAt (fun u => (c / (2 * α)) * Real.exp (2 * α * u))
          (c * Real.exp (2 * α * t)) t := by
        intro t
        have h1 : HasDerivAt (fun u => Real.exp (2 * α * u)) (Real.exp (2 * α * t) * (2 * α)) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * α)).exp
        convert h1.const_mul (c / (2 * α)) using 1
        have h2α : (2 : ℝ) * α ≠ 0 := by linarith
        field_simp
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((continuous_const.mul hexp2).intervalIntegrable _ _)]
      ring
    have hmono_int : ∫ t in s₀..s, c * Real.exp (2 * α * t) ≤
        ∫ t in s₀..s, Real.exp (2 * α * t) * G t := by
      refine intervalIntegral.integral_mono_on hs
        ((continuous_const.mul hexp2).intervalIntegrable _ _)
        ((hexp2.mul hGc).intervalIntegrable _ _)
        fun t ht => ?_
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hGmono ht.1) (Real.exp_pos _).le
    have hHs₀ : 0 ≤ H s₀ := mul_nonneg (Real.exp_pos _).le (hE0 s₀)
    linarith
  set M := max s₀ 0 + 1 with hM_def
  have hM0 : 0 ≤ M := by linarith [le_max_right s₀ 0]
  have hMs₀ : s₀ + 1 ≤ M := by linarith [le_max_left s₀ 0]
  set c₁ := (c / (2 * α)) * (1 - Real.exp (-(2 * α))) with hc₁_def
  have hc₁ : 0 < c₁ := by
    have h1 : Real.exp (-(2 * α)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h2 : 0 < c / (2 * α) := div_pos hGs₀ (by linarith)
    exact mul_pos h2 (by linarith)
  have hlb : ∀ s, M ≤ s → c₁ ≤ Real.exp (-(2 * δ * s)) * E s := by
    intro s hs
    have h1 := hH_lb s (by linarith)
    have h2 : Real.exp (2 * α * s₀) ≤ Real.exp (-(2 * α)) * Real.exp (2 * α * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h3 : c₁ * Real.exp (2 * α * s) ≤ H s := by
      have : c₁ * Real.exp (2 * α * s) =
          (c / (2 * α)) * (Real.exp (2 * α * s) - Real.exp (-(2 * α)) * Real.exp (2 * α * s)) := by
        rw [hc₁_def]; ring
      rw [this]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h2 _) (div_nonneg hGs₀.le (by linarith))).trans h1
    have hE_lb : c₁ * Real.exp (α * s) ≤ E s := by
      have hpos := Real.exp_pos (α * s)
      have hmul : Real.exp (α * s) * (c₁ * Real.exp (α * s)) ≤ Real.exp (α * s) * E s := by
        have : Real.exp (α * s) * (c₁ * Real.exp (α * s)) = c₁ * Real.exp (2 * α * s) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 1; ring
        rw [this]; exact h3
      exact le_of_mul_le_mul_left hmul hpos
    have h4 : 1 ≤ Real.exp ((α - 2 * δ) * s) :=
      Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
    calc c₁ = c₁ * 1 := (mul_one _).symm
      _ ≤ c₁ * Real.exp ((α - 2 * δ) * s) := mul_le_mul_of_nonneg_left h4 hc₁.le
      _ = Real.exp (-(2 * δ * s)) * (c₁ * Real.exp (α * s)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(2 * δ * s)) * E s := mul_le_mul_of_nonneg_left hE_lb (Real.exp_pos _).le
  set I := ∫ s in Ici (0 : ℝ), Real.exp (-(2 * δ * s)) * E s with hI_def
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ici fun s _ =>
    mul_nonneg (Real.exp_pos _).le (hE0 s)
  set K := I / c₁ + 1 with hK_def
  have hK0 : 0 < K := add_pos_of_nonneg_of_pos (div_nonneg hI0 hc₁.le) one_pos
  have hsub : Ioc M (M + K) ⊆ Ici (0 : ℝ) := fun s hs => le_trans hM0 hs.1.le
  have hle1 : c₁ * K ≤ ∫ s in Ioc M (M + K), Real.exp (-(2 * δ * s)) * E s := by
    have hc_int : ∫ _ in Ioc M (M + K), c₁ = c₁ * K := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), mul_comm]
      ring
    rw [← hc_int]
    refine setIntegral_mono_on (integrableOn_const.2 (Or.inr measure_Ioc_lt_top)) (hint.mono_set hsub)
      measurableSet_Ioc fun s hs => hlb s hs.1.le
  have hle2 : ∫ s in Ioc M (M + K), Real.exp (-(2 * δ * s)) * E s ≤ I :=
    setIntegral_mono_set hint
      (Eventually.of_forall fun s => mul_nonneg (Real.exp_pos _).le (hE0 s))
      (Eventually.of_forall hsub)
  have hgt : I < c₁ * K := by
    rw [hK_def, mul_add, mul_div_cancel₀ _ hc₁.ne', mul_one]
    linarith
  linarith

/-- If `E : ℝ → ℝ` is `C²`, nonnegative, satisfies `E'' ≥ α² E` with `α > 2 δ` and `α > 0`, and
`e^{-2 δ |s|} E(s)` is integrable on `ℝ`, then `E ≡ 0`. -/
theorem nonneg_eq_zero_of_second_deriv_ge {E E' E'' : ℝ → ℝ} {α δ : ℝ}
    (hα : 0 < α) (hδα : 2 * δ < α)
    (hE0 : ∀ s, 0 ≤ E s)
    (hd1 : ∀ s, HasDerivAt E (E' s) s)
    (hd2 : ∀ s, HasDerivAt E' (E'' s) s)
    (hge : ∀ s, α ^ 2 * E s ≤ E'' s)
    (hint : Integrable (fun s => Real.exp (-(2 * δ * |s|)) * E s)) :
    ∀ s, E s = 0 := by
  have hpos_int : IntegrableOn (fun s => Real.exp (-(2 * δ * s)) * E s) (Ici 0) := by
    refine hint.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Ici
    rw [abs_of_nonneg (show 0 ≤ s from hs)]
  have h1 := deriv_plus_alpha_le_zero hα hδα hE0 hd1 hd2 hge hpos_int
  let Er : ℝ → ℝ := fun s => E (-s)
  let Er' : ℝ → ℝ := fun s => -(E' (-s))
  let Er'' : ℝ → ℝ := fun s => E'' (-s)
  have hdr1 : ∀ s, HasDerivAt Er (Er' s) s := fun s => by
    have h := (hd1 (-s)).comp s (hasDerivAt_id s).neg
    simpa [Er, Er'] using h
  have hdr2 : ∀ s, HasDerivAt Er' (Er'' s) s := fun s => by
    have h := ((hd2 (-s)).comp s (hasDerivAt_id s).neg).neg
    simpa [Er', Er''] using h
  have hneg_int : IntegrableOn (fun s => Real.exp (-(2 * δ * s)) * Er s) (Ici 0) := by
    have hcomp : Integrable (fun s => Real.exp (-(2 * δ * |-s|)) * E (-s)) :=
      hint.comp_neg
    refine hcomp.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Ici
    rw [abs_neg, abs_of_nonneg (show 0 ≤ s from hs)]
  have h2 := deriv_plus_alpha_le_zero hα hδα (fun s => hE0 (-s)) hdr1 hdr2
    (fun s => hge (-s)) hneg_int
  intro s
  have ha := h1 s
  have hb : -(E' s) + α * E s ≤ 0 := by simpa [Er, Er'] using h2 (-s)
  have hle : 2 * α * E s ≤ 0 := by linarith
  have hge0 : 0 ≤ E s := hE0 s
  nlinarith

/-! ### 2. Smooth elliptic regularity for `(Dinf L 0).WeakEquation univ v 0` -/

theorem endLimit_det_a₁ {d : ℕ}
    {S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))}
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S 1) (t : ℝ) :
    ((endLimit d S hS hSp).a₁ t).det ≠ 0 := by
  have hu : IsUnit ((endLimit d S hS hSp).a₁ t) := by
    refine Matrix.isUnit_of_right_inverse (B := (2 : ℝ) • 1) ?_
    show ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) * ((2 : ℝ) • 1) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  exact (Matrix.isUnit_iff_isUnit_det _).1 hu |>.ne_zero

theorem endLimit_elliptic {d : ℕ}
    {S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))}
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S 1) (t : ℝ) (ξ : PlaneCoord) (hξ : ξ ≠ 0) :
    Function.Bijective (ξ 1 • (endLimit d S hS hSp).a₁ t + ξ 0 • (endLimit d S hS hSp).a₀ t).mulVec := by
  have hsq : ξ 0 ^ 2 + ξ 1 ^ 2 ≠ 0 := by
    intro h0
    apply hξ
    ext i
    fin_cases i
    · have : ξ 0 ^ 2 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      exact sq_eq_zero_iff.1 this
    · have : ξ 1 ^ 2 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      exact sq_eq_zero_iff.1 this
  let M := ξ 1 • (endLimit d S hS hSp).a₁ t + ξ 0 • (endLimit d S hS hSp).a₀ t
  let N : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
    (2 / (ξ 0 ^ 2 + ξ 1 ^ 2)) • (ξ 1 • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) - ξ 0 • Jm d)
  have hMN : M * N = 1 := by
    show (ξ 1 • ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)) +
        ξ 0 • ((1 / 2 : ℝ) • Jm d)) *
        ((2 / (ξ 0 ^ 2 + ξ 1 ^ 2)) • (ξ 1 • 1 - ξ 0 • Jm d)) = 1
    rw [Matrix.mul_smul, add_mul, mul_sub, mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Jm_sq,
      smul_smul, smul_neg, sub_neg_eq_add]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; field_simp [hsq]; ring
    · simp only [hij, ↓reduceIte]; ring
  have hNM : N * M = 1 := Matrix.mul_eq_one_comm.1 hMN
  exact Function.bijective_iff_has_inverse.2
    ⟨N.mulVec, fun x => by rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec],
     fun x => by rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]⟩

/-- Any `1`-periodic locally `L²` weak solution `v` of `(Dinf L 0).WeakEquation univ v 0` has a
global smooth `1`-periodic classical representative `V` solving `(Dinf L 0).applySmooth V = 0`. -/
theorem exists_smooth_rep_of_weak_Dinf_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : EndLimit ι) (h₁ : ∀ t, (L.a₁ t).det ≠ 0)
    (hell : ∀ t, ∀ ξ : PlaneCoord, ξ ≠ 0 → Function.Bijective (ξ 1 • L.a₁ t + ξ 0 • L.a₀ t).mulVec)
    {v : PlaneCoord → ι → ℝ}
    (hper : ∀ y, v (y + planeDir 0) = v y)
    (hloc : IsChartSobolevLocVec univ 0 2 v)
    (hweak : (Dinf L 0).WeakEquation univ v 0) :
    ∃ V : PlaneCoord → ι → ℝ,
      ContDiff ℝ ∞ V ∧ (∀ y, V (y + planeDir 0) = V y) ∧
      v =ᵐ[volume] V ∧ (∀ y, (Dinf L 0).applySmooth V y = 0) := by
  classical
  have hP : (Dinf L 0).SmoothEllipticOn univ := smoothElliptic_Dinf L 0 h₁ hell
  have h0_word : ∀ (V : Set PlaneCoord) (w : List PlaneCoord),
      chartWeakDerivWord V w (0 : PlaneCoord → ℝ) 0 := by
    intro V w
    induction w with
    | nil => exact EventuallyEq.rfl
    | cons v w ih =>
      exact ⟨0, ih, locallyIntegrableOn_zero, locallyIntegrableOn_zero, fun φ _ => by simp⟩
  have h0_sob : ∀ m : ℕ, IsChartSobolevLocVec univ m 2 (0 : PlaneCoord → ι → ℝ) := fun m i V _ _ =>
    ⟨fun _ _ => 0, fun ab _ => ⟨h0_word V (chartDirectionWord ab), Memℒp.zero⟩⟩
  have hreg : ∀ m : ℕ, IsChartSobolevLocVec univ (m + 2) 2 v := fun m =>
    chartInteriorRegularity (Dinf L 0) univ isOpen_univ hP (m + 2) (by omega) v 0 hweak
      (Or.inl hloc) (h0_sob (m + 1))
  have hball_rc : ∀ n : ℕ, IsChartRelCompact (ball (0 : PlaneCoord) (n + 1)) univ := fun n => by
    refine ⟨?_, subset_univ _⟩
    rw [closure_ball (0 : PlaneCoord) (by positivity)]
    exact isCompact_closedBall _ _
  have hrep : ∀ (n m : ℕ) (i : ι), ∃ F : PlaneCoord → ℝ,
      ContDiffOn ℝ m F (ball (0 : PlaneCoord) (n + 1)) ∧
      (fun y => v y i) =ᵐ[volume.restrict (ball (0 : PlaneCoord) (n + 1))] F := by
    intro n m i
    have hsob : IsChartSobolev (ball (0 : PlaneCoord) (n + 1)) (m + 2) 2 (fun y => v y i) :=
      hreg m i (ball 0 (n + 1)) isOpen_ball (hball_rc n)
    have hcond : ChartSobolevPointwiseCondition (m + 2) m 2 := by
      unfold ChartSobolevPointwiseCondition
      push_cast
      norm_num
    exact representativeEmbedding (ball 0 (n + 1)) isOpen_ball (m + 2) m 2
      ⟨by norm_num, by norm_num⟩ hcond (fun y => v y i) hsob
  choose F hFsm hFae using hrep
  have hF_agree : ∀ (n₁ n₂ m₁ m₂ : ℕ) (i : ι) (y : PlaneCoord),
      y ∈ ball (0 : PlaneCoord) (n₁ + 1) → y ∈ ball (0 : PlaneCoord) (n₂ + 1) →
      F n₁ m₁ i y = F n₂ m₂ i y := by
    intro n₁ n₂ m₁ m₂ i y hy₁ hy₂
    let U := ball (0 : PlaneCoord) (n₁ + 1) ∩ ball (0 : PlaneCoord) (n₂ + 1)
    have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
    have hae1 : (fun w => v w i) =ᵐ[volume.restrict U] F n₁ m₁ i :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hFae n₁ m₁ i)
    have hae2 : (fun w => v w i) =ᵐ[volume.restrict U] F n₂ m₂ i :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hFae n₂ m₂ i)
    have heq : EqOn (F n₁ m₁ i) (F n₂ m₂ i) U :=
      Measure.eqOn_open_of_ae_eq (hae1.symm.trans hae2) hUo
        ((hFsm n₁ m₁ i).continuousOn.mono inter_subset_left)
        ((hFsm n₂ m₂ i).continuousOn.mono inter_subset_right)
    exact heq ⟨hy₁, hy₂⟩
  let V : PlaneCoord → ι → ℝ := fun y i => F (Nat.ceil ‖y‖) 0 i y
  have hV_eq_F : ∀ (n m : ℕ) (i : ι) (y : PlaneCoord),
      y ∈ ball (0 : PlaneCoord) (n + 1) → V y i = F n m i y := by
    intro n m i y hy
    have hmem : y ∈ ball (0 : PlaneCoord) ((Nat.ceil ‖y‖ : ℕ) + 1) := by
      rw [mem_ball_zero_iff]
      have : ‖y‖ ≤ (Nat.ceil ‖y‖ : ℝ) := Nat.le_ceil ‖y‖
      linarith
    exact hF_agree (Nat.ceil ‖y‖) n 0 m i y hmem hy
  have hVsm : ContDiff ℝ ∞ V := by
    refine contDiff_pi.2 fun i => contDiff_infty.2 fun m => contDiff_iff_contDiffAt.2 fun y => ?_
    let n : ℕ := Nat.ceil ‖y‖
    have hy : y ∈ ball (0 : PlaneCoord) (n + 1) := by
      rw [mem_ball_zero_iff]
      have : ‖y‖ ≤ (n : ℝ) := Nat.le_ceil ‖y‖
      linarith
    refine ((hFsm n m i).contDiffAt (isOpen_ball.mem_nhds hy)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with w hw
    exact hV_eq_F n m i w hw
  have hVae : v =ᵐ[volume] V := by
    have hball : ∀ n : ℕ, ∀ᵐ y ∂volume, y ∈ ball (0 : PlaneCoord) (n + 1) → v y = V y := by
      intro n
      have hcoord : ∀ i : ι, ∀ᵐ y ∂volume, y ∈ ball (0 : PlaneCoord) (n + 1) → v y i = V y i := by
        intro i
        have h1 := (ae_restrict_iff' isOpen_ball.measurableSet).1 (hFae n 0 i)
        filter_upwards [h1] with y hy hmem
        rw [hV_eq_F n 0 i y hmem]
        exact hy hmem
      filter_upwards [ae_all_iff.2 hcoord] with y hy hmem
      exact funext fun i => hy i hmem
    filter_upwards [ae_all_iff.2 hball] with y hy
    refine hy (Nat.ceil ‖y‖) ?_
    rw [mem_ball_zero_iff]
    have : ‖y‖ ≤ (Nat.ceil ‖y‖ : ℝ) := Nat.le_ceil ‖y‖
    linarith
  have hVper : ∀ y, V (y + planeDir 0) = V y := by
    have hae_per : (fun y => V (y + planeDir 0)) =ᵐ[volume] V := by
      have hsh := (measurePreserving_add_right (volume : Measure PlaneCoord) (planeDir 0)).quasiMeasurePreserving.ae hVae
      filter_upwards [hsh, hVae] with y h1 h2
      rw [← h1, hper y, h2]
    have h1 : Continuous (fun y => V (y + planeDir 0)) :=
      hVsm.continuous.comp (continuous_id.add continuous_const)
    have heq := Measure.eqOn_open_of_ae_eq (by rwa [Measure.restrict_univ]) isOpen_univ
      h1.continuousOn hVsm.continuous.continuousOn
    exact fun y => heq (mem_univ y)
  have hVweak0 : (Dinf L 0).WeakEquation univ V 0 :=
    weakEquation_congr (Dinf L 0) isOpen_univ hweak (by rwa [Measure.restrict_univ]) EventuallyEq.rfl
  have hVweakApp : (Dinf L 0).WeakEquation univ V ((Dinf L 0).applySmooth V) := by
    refine weakEquation_of_weakDeriv (Dinf L 0) isOpen_univ hP V
      (fun d y => fderiv ℝ V y (planeDir d)) ((Dinf L 0).applySmooth V) (fun d i => ?_)
      (Eventually.of_forall fun _ => rfl)
    have hVi : ContDiff ℝ ∞ (fun y => V y i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contDiff.comp hVsm
    have hwc := weak_classical isOpen_univ (planeDir d)
      (fun m => (hVi.of_le (by exact_mod_cast le_top)).contDiffOn)
    refine weak_congr isOpen_univ hwc
      EventuallyEq.rfl (Eventually.of_forall fun y => ?_)
    have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp y
      (hVsm.differentiable (by simp) y).hasFDerivAt).fderiv
    exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir d)) hfd
  have hae_app : (Dinf L 0).applySmooth V =ᵐ[volume.restrict univ] 0 :=
    weakEquation_unique (Dinf L 0) isOpen_univ hVweakApp hVweak0
  have hcont_app : Continuous ((Dinf L 0).applySmooth V) := by
    rw [applySmooth_Dinf]
    have hD1 : Continuous (D1 V) := (contDiff_D V hVsm (planeDir 1)).continuous
    have hD0 : Continuous (D0 V) := (contDiff_D V hVsm (planeDir 0)).continuous
    have hM : ∀ a b, Continuous (fun y : PlaneCoord => M0 L (y 0) a b) := fun a b =>
      (contDiff_M0 L h₁ a b).continuous.comp (contDiff_coord 0).continuous
    have hN : ∀ a b, Continuous (fun y : PlaneCoord => N0 L 0 (y 0) a b) := fun a b =>
      (contDiff_N0 L 0 h₁ a b).continuous.comp (contDiff_coord 0).continuous
    have hB : Continuous (Bop L 0 V) := by
      have e : Bop L 0 V = fun y => M0 L (y 0) *ᵥ D0 V y + N0 L 0 (y 0) *ᵥ V y := by
        funext y; exact Bop_eq L 0 V y
      rw [e]
      exact (cont_mulVec hM hD0).add (cont_mulVec hN hVsm.continuous)
    exact hD1.add hB
  have hzero : ∀ y, (Dinf L 0).applySmooth V y = 0 := fun y =>
    Measure.eqOn_open_of_ae_eq hae_app isOpen_univ hcont_app.continuousOn continuous_const.continuousOn
      (mem_univ y)
  exact ⟨V, hVsm, hVper, hVae, hzero⟩

/-! ### 3. Energy convexity and global vanishing for `Dinf (endLimit d S) 0` -/

private theorem pt_self (y : PlaneCoord) : pt (y 0) (y 1) = y := by
  ext i; fin_cases i <;> simp [pt_zero, pt_one]

private theorem hasDerivAt_integral_slice {f f' : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (hf' : Continuous (fun p : ℝ × ℝ => f' p.1 p.2))
    (hd : ∀ t s, HasDerivAt (fun u => f t u) (f' t s) s) (s : ℝ) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..1, f t u) (∫ t in (0 : ℝ)..1, f' t s) s := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ closedBall s 1
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall s 1)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hf'.continuousOn
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun u t => f t u) (F' := fun u t => f' t u) (x₀ := s) (a := (0 : ℝ)) (b := 1)
    (bound := fun _ => max B 0) zero_lt_one
    (Eventually.of_forall fun u =>
      (hf.comp (continuous_id.prod_mk continuous_const)).aestronglyMeasurable)
    ((hf.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1)
    ((hf'.comp (continuous_id.prod_mk continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun t ht u hu => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
      exact (hB (t, u) ⟨ht', ball_subset_closedBall hu⟩).trans (le_max_left _ _))
    intervalIntegrable_const
    (ae_of_all _ fun t _ u _ => hd t u)
  exact hres.2

/-- **Global vanishing theorem** for the constant-orbit operator `Dinf (endLimit d S) 0`:
any `1`-periodic locally `L²` weak solution with `e^{-2 δ |y 1|} ‖v‖² ∈ L¹(strip01)` (where
`δ < gap`) vanishes almost everywhere. -/
theorem eq_zero_of_weak_Dinf_zero {d : ℕ}
    {S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))}
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S 1)
    {A : OrbitOperator (EuclideanSpace ℝ (Fin (2 * d)))}
    (hlim : IsLimitAsymptoticOperator (endLimit d S hS hSp) A)
    (hsa : OrbitSelfAdjoint A)
    {gap δ : ℝ} (hgap0 : 0 < gap) (hδgap : δ < gap)
    (hbound : ∀ u : ↥(orbitH1 (EuclideanSpace ℝ (Fin (2 * d)))), gap * ‖u.val‖ ≤ ‖A u‖)
    {v : PlaneCoord → (Fin (2 * d) → ℝ)}
    (hper : ∀ y, v (y + planeDir 0) = v y)
    (hloc : IsChartSobolevLocVec univ 0 2 v)
    (hweak : (Dinf (endLimit d S hS hSp) 0).WeakEquation univ v 0)
    (hdecay : IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (v y ⬝ᵥ v y)) strip01) :
    v =ᵐ[volume] 0 := by
  let L := endLimit d S hS hSp
  have h₁ : ∀ t, (L.a₁ t).det ≠ 0 := endLimit_det_a₁ hS hSp
  have hell := endLimit_elliptic hS hSp
  obtain ⟨V, hVsm, hVper, hVae, hVeq⟩ :=
    exists_smooth_rep_of_weak_Dinf_zero L h₁ hell hper hloc hweak
  have hD1V : ContDiff ℝ ∞ (D1 V) := contDiff_D V hVsm (planeDir 1)
  have hD0V : ContDiff ℝ ∞ (D0 V) := contDiff_D V hVsm (planeDir 0)
  have hD1D1V : ContDiff ℝ ∞ (D1 (D1 V)) := contDiff_D (D1 V) hD1V (planeDir 1)
  have hD1per : ∀ y, D1 V (y + planeDir 0) = D1 V y := fun y => by
    have hev : (fun w => V (w + planeDir 0)) = V := funext hVper
    show fderiv ℝ V (y + planeDir 0) (planeDir 1) = fderiv ℝ V y (planeDir 1)
    have hcomp := (hVsm.differentiable (by simp) (y + planeDir 0)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (planeDir 0))
    have hcomp' : HasFDerivAt V (fderiv ℝ V (y + planeDir 0)) y := by
      have h1 : (V ∘ fun x => id x + planeDir 0) = V := funext fun w => hVper w
      rw [h1, ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    exact congrArg (fun L : PlaneCoord →L[ℝ] (Fin (2 * d) → ℝ) => L (planeDir 1)) hcomp'.fderiv.symm
  -- Pointwise equation `D1 V y = - Bop L 0 V y`
  have hD1_eq : ∀ y, D1 V y = -(Bop L 0 V y) := by
    intro y
    have h := hVeq y
    rw [applySmooth_Dinf] at h
    unfold Pop at h
    exact eq_neg_of_add_eq_zero_left h
  -- Differentiating `D1 V = - Bop L 0 V` in `s` gives `D1 (D1 V) = - Bop L 0 (D1 V)`
  have hD1D0_eq : ∀ y, D1 (D0 V) y = D0 (D1 V) y := by
    intro y
    have hsymm := (hVsm.contDiffAt (x := y)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    have hfd_sm : ContDiff ℝ ∞ (fderiv ℝ V) :=
      hVsm.fderiv_right (m := ∞) (by simp)
    have h1 : D1 (D0 V) y = fderiv ℝ (fderiv ℝ V) y (planeDir 1) (planeDir 0) := by
      have hd := hfd_sm.differentiable (by simp) y
      have hfd := ((ContinuousLinearMap.apply ℝ (Fin (2 * d) → ℝ) (planeDir 0)).hasFDerivAt.comp y
        hd.hasFDerivAt).fderiv
      exact congrArg (fun L : PlaneCoord →L[ℝ] (Fin (2 * d) → ℝ) => L (planeDir 1)) hfd
    have h2 : D0 (D1 V) y = fderiv ℝ (fderiv ℝ V) y (planeDir 0) (planeDir 1) := by
      have hd := hfd_sm.differentiable (by simp) y
      have hfd := ((ContinuousLinearMap.apply ℝ (Fin (2 * d) → ℝ) (planeDir 1)).hasFDerivAt.comp y
        hd.hasFDerivAt).fderiv
      exact congrArg (fun L : PlaneCoord →L[ℝ] (Fin (2 * d) → ℝ) => L (planeDir 0)) hfd
    rw [h1, h2]
    exact hsymm (planeDir 1) (planeDir 0)
  have hD1D1_eq : ∀ y, D1 (D1 V) y = -(Bop L 0 (D1 V) y) := by
    intro y
    have h1 : HasDerivAt (fun s => D1 V (pt (y 0) s)) (D1 (D1 V) y) (y 1) := by
      have h := (hD1V.differentiable (by simp) (pt (y 0) (y 1))).hasFDerivAt.comp_hasDerivAt (y 1)
        (hasDerivAt_pt_right (y 0) (y 1))
      simpa [D1, pt_self] using h
    have h2 : HasDerivAt (fun s => -(Bop L 0 V (pt (y 0) s))) (-(Bop L 0 (D1 V) y)) (y 1) := by
      have hM : HasDerivAt (fun s => M0 L (y 0) *ᵥ D0 V (pt (y 0) s))
          (M0 L (y 0) *ᵥ D1 (D0 V) y) (y 1) := by
        have hD0s : HasDerivAt (fun s => D0 V (pt (y 0) s)) (D1 (D0 V) y) (y 1) := by
          have h := (hD0V.differentiable (by simp) (pt (y 0) (y 1))).hasFDerivAt.comp_hasDerivAt (y 1)
            (hasDerivAt_pt_right (y 0) (y 1))
          simpa [D1, pt_self] using h
        exact (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (M0 L (y 0)))).hasFDerivAt.comp_hasDerivAt
          (y 1) hD0s
      have hN : HasDerivAt (fun s => N0 L 0 (y 0) *ᵥ V (pt (y 0) s))
          (N0 L 0 (y 0) *ᵥ D1 V y) (y 1) := by
        have hVs : HasDerivAt (fun s => V (pt (y 0) s)) (D1 V y) (y 1) := by
          have h := (hVsm.differentiable (by simp) (pt (y 0) (y 1))).hasFDerivAt.comp_hasDerivAt (y 1)
            (hasDerivAt_pt_right (y 0) (y 1))
          simpa [D1, pt_self] using h
        exact (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (N0 L 0 (y 0)))).hasFDerivAt.comp_hasDerivAt
          (y 1) hVs
      have hsum := (hM.add hN).neg
      have heq_fn : (fun s => -(Bop L 0 V (pt (y 0) s))) =
          fun s => -(M0 L (y 0) *ᵥ D0 V (pt (y 0) s) + N0 L 0 (y 0) *ᵥ V (pt (y 0) s)) := by
        funext s; rw [Bop_eq, pt_zero]
      rw [heq_fn, Bop_eq, ← hD1D0_eq y]
      exact hsum
    have heq_fn : (fun s => D1 V (pt (y 0) s)) = fun s => -(Bop L 0 V (pt (y 0) s)) :=
      funext fun s => hD1_eq (pt (y 0) s)
    rw [heq_fn] at h1
    exact h1.unique h2
  -- Energy functional `E(s) = ∫_0^1 V(t,s) ⬝ᵥ V(t,s) dt`
  let E : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, V (pt t s) ⬝ᵥ V (pt t s)
  let E' : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..1, (2 * (V (pt t s) ⬝ᵥ D1 V (pt t s)))
  let E'' : ℝ → ℝ := fun s =>
    ∫ t in (0 : ℝ)..1, (2 * (D1 V (pt t s) ⬝ᵥ D1 V (pt t s) + V (pt t s) ⬝ᵥ D1 (D1 V) (pt t s)))
  have hE0 : ∀ s, 0 ≤ E s := fun s =>
    intervalIntegral.integral_nonneg zero_le_one fun t _ =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hd_dot : ∀ {F₁ F₂ : PlaneCoord → (Fin (2 * d) → ℝ)},
      ContDiff ℝ ∞ F₁ → ContDiff ℝ ∞ F₂ → ∀ t s,
      HasDerivAt (fun u => F₁ (pt t u) ⬝ᵥ F₂ (pt t u))
        (D1 F₁ (pt t s) ⬝ᵥ F₂ (pt t s) + F₁ (pt t s) ⬝ᵥ D1 F₂ (pt t s)) s := by
    intro F₁ F₂ hF₁ hF₂ t s
    have h1 : HasDerivAt (fun u => F₁ (pt t u)) (D1 F₁ (pt t s)) s :=
      (hF₁.differentiable (by simp) (pt t s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pt_right t s)
    have h2 : HasDerivAt (fun u => F₂ (pt t u)) (D1 F₂ (pt t s)) s :=
      (hF₂.differentiable (by simp) (pt t s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pt_right t s)
    have hsum := HasDerivAt.sum (u := Finset.univ) (x := s)
      (A := fun i u => F₁ (pt t u) i * F₂ (pt t u) i) fun i _ =>
        (hasDerivAt_pi.1 h1 i).mul (hasDerivAt_pi.1 h2 i)
    convert hsum using 1
    simp only [dotProduct, Finset.sum_add_distrib]
  have hd1 : ∀ s, HasDerivAt E (E' s) s := fun s => by
    refine hasDerivAt_integral_slice
      (f := fun t u => V (pt t u) ⬝ᵥ V (pt t u))
      (f' := fun t u => 2 * (V (pt t u) ⬝ᵥ D1 V (pt t u)))
      (cont_dot (hVsm.continuous.comp continuous_pt) (hVsm.continuous.comp continuous_pt))
      (continuous_const.mul (cont_dot (hVsm.continuous.comp continuous_pt) (hD1V.continuous.comp continuous_pt)))
      (fun t u => ?_) s
    convert hd_dot hVsm hVsm t u using 1
    rw [dotProduct_comm (D1 V (pt t u))]; ring
  have hd2 : ∀ s, HasDerivAt E' (E'' s) s := fun s => by
    refine hasDerivAt_integral_slice
      (f := fun t u => 2 * (V (pt t u) ⬝ᵥ D1 V (pt t u)))
      (f' := fun t u => 2 * (D1 V (pt t u) ⬝ᵥ D1 V (pt t u) + V (pt t u) ⬝ᵥ D1 (D1 V) (pt t u)))
      (continuous_const.mul (cont_dot (hVsm.continuous.comp continuous_pt) (hD1V.continuous.comp continuous_pt)))
      (continuous_const.mul ((cont_dot (hD1V.continuous.comp continuous_pt) (hD1V.continuous.comp continuous_pt)).add
        (cont_dot (hVsm.continuous.comp continuous_pt) (hD1D1V.continuous.comp continuous_pt))))
      (fun t u => (hd_dot hVsm hD1V t u).const_mul 2) s
  -- Energy convexity `E''(s) ≥ (2 * gap)^2 * E(s)` via `OrbitSelfAdjoint A` and `hbound`
  have hge : ∀ s, (2 * gap) ^ 2 * E s ≤ E'' s := by
    intro s
    let Vs : ℝ → (Fin (2 * d) → ℝ) := fun t => V (pt t s)
    let Ws : ℝ → (Fin (2 * d) → ℝ) := fun t => D1 V (pt t s)
    have hpt_sm : ContDiff ℝ ∞ (fun t : ℝ => pt t s) :=
      (contDiff_id.smul contDiff_const).add contDiff_const
    have hVs_sm : ContDiff ℝ ∞ Vs := hVsm.comp hpt_sm
    have hWs_sm : ContDiff ℝ ∞ Ws := hD1V.comp hpt_sm
    have hVs_per : Function.Periodic Vs 1 := fun t => by simp [Vs, pt_period, hVper]
    have hWs_per : Function.Periodic Ws 1 := fun t => by simp [Ws, pt_period, hD1per]
    let uV : ↥(orbitH1 (EuclideanSpace ℝ (Fin (2 * d)))) :=
      ⟨cls Vs hVs_sm.continuous, mem_orbitH1_smooth hVs_sm hVs_per⟩
    let uW : ↥(orbitH1 (EuclideanSpace ℝ (Fin (2 * d)))) :=
      ⟨cls Ws hWs_sm.continuous, mem_orbitH1_smooth hWs_sm hWs_per⟩
    have hAV : A uV = cls (opVal L Vs (deriv Vs))
        (cont_opVal L h₁ hVs_sm.continuous (contDiff_deriv_top hVs_sm)) :=
      asymptotic_cls L h₁ hlim hVs_sm.continuous (contDiff_deriv_top hVs_sm)
        (isOrbitDerivative_smooth hVs_sm hVs_per)
    have hAW : A uW = cls (opVal L Ws (deriv Ws))
        (cont_opVal L h₁ hWs_sm.continuous (contDiff_deriv_top hWs_sm)) :=
      asymptotic_cls L h₁ hlim hWs_sm.continuous (contDiff_deriv_top hWs_sm)
        (isOrbitDerivative_smooth hWs_sm hWs_per)
    have hopV : opVal L Vs (deriv Vs) = fun t => -(Ws t) := by
      funext t
      have hs := slice_Bop L 0 hVsm s t
      simp only [zero_smul, sub_zero] at hs
      rw [hs, ← neg_eq_iff_eq_neg.2 (hD1_eq (pt t s))]
    have hopW : opVal L Ws (deriv Ws) = fun t => -(D1 (D1 V) (pt t s)) := by
      funext t
      have hs := slice_Bop L 0 hD1V s t
      simp only [zero_smul, sub_zero] at hs
      rw [hs, ← neg_eq_iff_eq_neg.2 (hD1D1_eq (pt t s))]
    have hinner_eq : ∀ (f g : ℝ → Fin (2 * d) → ℝ) (hf : Continuous f) (hg : Continuous g),
        ⟪cls f hf, cls g hg⟫ = ∫ t in (0 : ℝ)..1, f t ⬝ᵥ g t := by
      intro f g hf hg
      rw [L2.inner_def, ← integral_orbit]
      refine integral_congr_ae ?_
      filter_upwards [coe_cls f hf, coe_cls g hg] with t a b
      rw [a, b, inner_ev]
    have hsym : orbitInner (A uV) uW.val = orbitInner uV.val (A uW) :=
      ((hsa.2 uW.val (A uW)).2 ⟨uW.2, rfl⟩) uV
    change ⟪A uV, uW.val⟫ = ⟪uV.val, A uW⟫ at hsym
    rw [hAV, hAW, hinner_eq, hinner_eq] at hsym
    have hsym' : (∫ t in (0 : ℝ)..1, -(Ws t ⬝ᵥ Ws t)) =
        ∫ t in (0 : ℝ)..1, -(Vs t ⬝ᵥ D1 (D1 V) (pt t s)) := by
      simpa [hopV, hopW, neg_dotProduct, dotProduct_neg] using hsym
    have hcross : ∫ t in (0 : ℝ)..1, Vs t ⬝ᵥ D1 (D1 V) (pt t s) =
        ∫ t in (0 : ℝ)..1, Ws t ⬝ᵥ Ws t := by
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_neg] at hsym'
      linarith
    have hE''_eq : E'' s = 4 * ∫ t in (0 : ℝ)..1, Ws t ⬝ᵥ Ws t := by
      show (∫ t in (0 : ℝ)..1, (2 * (Ws t ⬝ᵥ Ws t + Vs t ⬝ᵥ D1 (D1 V) (pt t s)))) =
        4 * ∫ t in (0 : ℝ)..1, Ws t ⬝ᵥ Ws t
      have hi1 : IntervalIntegrable (fun t => Ws t ⬝ᵥ Ws t) volume 0 1 :=
        (cont_dot hWs_sm.continuous hWs_sm.continuous).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => Vs t ⬝ᵥ D1 (D1 V) (pt t s)) volume 0 1 :=
        (cont_dot hVs_sm.continuous (hD1D1V.continuous.comp hpt_sm.continuous)).intervalIntegrable _ _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2, hcross]
      ring
    have hnormV : ‖uV.val‖ ^ 2 = E s := by
      rw [← real_inner_self_eq_norm_sq, hinner_eq]
    have hnormAV : ‖A uV‖ ^ 2 = ∫ t in (0 : ℝ)..1, Ws t ⬝ᵥ Ws t := by
      rw [← real_inner_self_eq_norm_sq, hAV, hinner_eq]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [hopV]
    have hbd := hbound uV
    have hsq : (gap * ‖uV.val‖) ^ 2 ≤ ‖A uV‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hgap0.le (norm_nonneg _)) hbd 2
    rw [mul_pow, hnormV, hnormAV] at hsq
    rw [hE''_eq]
    linarith
  -- Integrability of `e^{-2 δ |s|} E(s)` on `ℝ` from `hdecay`
  have hint_E : Integrable (fun s => Real.exp (-(2 * δ * |s|)) * E s) := by
    have hdecV : IntegrableOn (fun y => Real.exp (-(2 * δ * |y 1|)) * (V y ⬝ᵥ V y)) strip01 := by
      refine hdecay.congr (ae_restrict_of_ae ?_)
      filter_upwards [hVae] with y hy
      rw [hy]
    have hprod := (integrable_strip_prod hdecV).integral_prod_right
    refine hprod.congr (Eventually.of_forall fun s => ?_)
    simp only [E, pt_one]
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← integral_mul_left]
  have hE_zero := nonneg_eq_zero_of_second_deriv_ge (α := 2 * gap) (by linarith) (by linarith)
    hE0 hd1 hd2 hge hint_E
  -- `E s = 0` for all `s` implies `V y = 0` everywhere, hence `v =ᵐ 0`
  have hV_zero : ∀ y : PlaneCoord, V y = 0 := by
    intro y
    have hEs := hE_zero (y 1)
    have hpt_sm : Continuous (fun t : ℝ => V (pt t (y 1))) :=
      hVsm.continuous.comp (continuous_pt.comp (continuous_id.prod_mk continuous_const))
    have hc : Continuous (fun t : ℝ => V (pt t (y 1)) ⬝ᵥ V (pt t (y 1))) := cont_dot hpt_sm hpt_sm
    have hnn : ∀ t, 0 ≤ V (pt t (y 1)) ⬝ᵥ V (pt t (y 1)) := fun t =>
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hIoc : ∀ t ∈ Ioc (0 : ℝ) 1, V (pt t (y 1)) = 0 := by
      intro t ht
      by_contra hne
      have hpos : 0 < V (pt t (y 1)) ⬝ᵥ V (pt t (y 1)) :=
        lt_of_lt_of_le (by positivity : 0 < ‖V (pt t (y 1))‖ ^ 2) (sq_norm_le_dot _)
      have hint_pos : 0 < ∫ u in (0 : ℝ)..1, V (pt u (y 1)) ⬝ᵥ V (pt u (y 1)) :=
        intervalIntegral.integral_pos zero_lt_one hc.continuousOn (fun u _ => hnn u)
          ⟨t, Ioc_subset_Icc_self ht, hpos⟩
      exact hint_pos.ne' hEs
    have hper_s : Function.Periodic (fun t => V (pt t (y 1))) 1 := fun t => by
      simp [pt_period, hVper]
    obtain ⟨t, ht, hteq⟩ := hper_s.exists_mem_Ioc zero_lt_one (y 0) 0
    have hy_pt : y = pt (y 0) (y 1) := (pt_self y).symm
    rw [hy_pt, hteq]
    exact hIoc t (by simpa using ht)
  filter_upwards [hVae] with y hy
  rw [hy, hV_zero y]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd
end
