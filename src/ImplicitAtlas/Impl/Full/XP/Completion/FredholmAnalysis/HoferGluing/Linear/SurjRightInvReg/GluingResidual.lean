import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.GluingBoxEst
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.GluingCut
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.GluingSource
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local.TrigComm

/-!
# Residual representation for `GluingApprox`

Provides three self-contained lemmas for the approximate right inverse error:
1. `mixedPiece_weakEquation`: every `w₀ : P.W₀` in a `MixedWeightPiece` satisfies
   `FloerWeakEquation Conn .trajectory ξ ζ` for `P.srcRel w₀ ξ`, `P.tgtRel (P.D w₀) ζ`.
2. `glued_residual_ae_vanish_outer`: the glued residual `r_rep = μ₁ + μ₂ + ℓ₃ - η` vanishes a.e.
   outside the half-neck `|y 1| > L / 2`.
3. `glued_residual_neck_formula`: on the open neck strip `|y 1| < L / 2 + 1`, the tube expression
   `gluingNeckTubeExpr d A r_rep` equals a.e. the sum of the two commutator + coefficient-difference
   terms in the exact form consumed by `exists_neckBox_error_bound`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (four_le_order four_le_pred_order alongSet_change)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
  (axisMulJet axisMulJet_weak isFloerTail_of_zero_far floerWeakEquation_shiftCutoff commForm)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Local
  (floerWeakEquation_unique_ae')
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

/-! ### 1. `FloerWeakEquation` for any `MixedWeightPiece` -/

section MixedWeakEq

private theorem mem_multiIndices_res {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem iteratedDeriv_smooth_shift_bound (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (c : ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ r ≤ m, ∀ s : ℝ,
        |iteratedDeriv r (fun x => Real.smoothTransition (σ * x + c)) s| ≤ B ∧
        |iteratedDeriv r (fun x => 1 - Real.smoothTransition (σ * x + c)) s| ≤ B := by
  have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hiter_cd : ∀ r : ℕ, ContDiff ℝ ∞ (iteratedDeriv r Real.smoothTransition) := by
    intro r; induction r with
    | zero => simpa [iteratedDeriv_zero] using hst_cd
    | succ r ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  have hbd_r : ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ M := by
    intro r
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hiter_cd r).continuous.continuousOn
    refine ⟨max M 1, le_trans zero_le_one (le_max_right M 1), fun x => ?_⟩
    cases r with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg x],
        Real.smoothTransition.le_one x⟩).trans (le_max_right M 1)
    | succ r =>
      have hconst0 : ∀ (k : ℕ) (a : ℝ) (y : ℝ), iteratedDeriv (k + 1) (fun _ : ℝ => a) y = 0 := by
        intro k a; induction k with
        | zero => intro y; simp [iteratedDeriv_succ]
        | succ k ih =>
          intro y
          have hfn : iteratedDeriv (k + 1) (fun _ : ℝ => a) = fun _ => 0 := funext ih
          rw [iteratedDeriv_succ, hfn, deriv_const]
      by_cases h0 : x < 0
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds h0) fun y hy =>
            Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.iteratedDeriv_eq (r + 1), hconst0 r 0 x, abs_zero]
        exact le_trans zero_le_one (le_max_right M 1)
      · by_cases h1 : 1 < x
        · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h1) fun y hy =>
              Real.smoothTransition.one_of_one_le hy.le
          rw [hev.iteratedDeriv_eq (r + 1), hconst0 r 1 x, abs_zero]
          exact le_trans zero_le_one (le_max_right M 1)
        · exact (hM x ⟨not_lt.1 h0, not_lt.1 h1⟩).trans (le_max_left M 1)
  choose Mr hMr_nn hMr using hbd_r
  let B : ℝ := (∑ r ∈ Finset.range (m + 1), Mr r) + 2
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ r ∈ Finset.range (m + 1), Mr r := Finset.sum_nonneg fun r _ => hMr_nn r
    dsimp only [B]; linarith
  have hB1 : 1 ≤ B := by
    have : 0 ≤ ∑ r ∈ Finset.range (m + 1), Mr r := Finset.sum_nonneg fun r _ => hMr_nn r
    dsimp only [B]; linarith
  have hMr_le : ∀ r ≤ m, ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ B - 1 := fun r hr x =>
    (hMr r x).trans ((Finset.single_le_sum (s := Finset.range (m + 1)) (f := Mr)
      (fun j _ => hMr_nn j) (Finset.mem_range.mpr (by omega))).trans (by dsimp only [B]; linarith))
  have hcomp : ∀ (a b : ℝ) (r : ℕ) (s : ℝ),
      iteratedDeriv r (fun x => Real.smoothTransition (a * x + b)) s =
        a ^ r * iteratedDeriv r Real.smoothTransition (a * s + b) := by
    intro a b r; induction r with
    | zero => intro s; simp
    | succ r ih =>
      intro s
      have hfn : iteratedDeriv r (fun x => Real.smoothTransition (a * x + b)) =
          fun x => a ^ r * iteratedDeriv r Real.smoothTransition (a * x + b) := funext ih
      rw [iteratedDeriv_succ, hfn]
      have h1 : HasDerivAt (fun x : ℝ => a * x + b) a s := by
        simpa using ((hasDerivAt_id s).const_mul a).add_const b
      have h2 : HasDerivAt (iteratedDeriv r Real.smoothTransition)
          (deriv (iteratedDeriv r Real.smoothTransition) (a * s + b)) (a * s + b) :=
        ((hiter_cd r).differentiable (by simp) _).hasDerivAt
      have h3 : HasDerivAt (fun x => a ^ r * iteratedDeriv r Real.smoothTransition (a * x + b))
          (a ^ r * (deriv (iteratedDeriv r Real.smoothTransition) (a * s + b) * a)) s :=
        (h2.comp s h1).const_mul (a ^ r)
      rw [h3.deriv, iteratedDeriv_succ, pow_succ]; ring
  refine ⟨B, hB_pos, fun c σ hσ r hr s => ?_⟩
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : |iteratedDeriv r (fun x => Real.smoothTransition (σ * x + c)) s| ≤ B - 1 := by
    rw [hcomp σ c r s, abs_mul, abs_pow, hσ_abs, one_pow, one_mul]
    exact hMr_le r hr _
  refine ⟨by linarith, ?_⟩
  cases r with
  | zero =>
    rw [iteratedDeriv_zero]
    exact abs_le.mpr ⟨by linarith [Real.smoothTransition.le_one (σ * s + c)],
      by linarith [Real.smoothTransition.nonneg (σ * s + c)]⟩
  | succ r =>
    have hsub : ∀ (n_r : ℕ) (x : ℝ),
        iteratedDeriv (n_r + 1) (fun t => 1 - Real.smoothTransition (σ * t + c)) x =
        -iteratedDeriv (n_r + 1) (fun t => Real.smoothTransition (σ * t + c)) x := by
      intro n_r; induction n_r with
      | zero =>
        intro x; rw [Nat.zero_add, iteratedDeriv_one, iteratedDeriv_one]
        exact deriv_const_sub (1 : ℝ)
      | succ n_r ih =>
        intro x
        have hfn : iteratedDeriv (n_r + 1) (fun t => 1 - Real.smoothTransition (σ * t + c)) =
            fun t => -iteratedDeriv (n_r + 1) (fun t => Real.smoothTransition (σ * t + c)) t :=
          funext ih
        rw [iteratedDeriv_succ, hfn]
        have hd : DifferentiableAt ℝ (iteratedDeriv (n_r + 1) (fun t => Real.smoothTransition (σ * t + c))) x := by
          have hcd : ContDiff ℝ ∞ (fun t => Real.smoothTransition (σ * t + c)) :=
            hst_cd.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
          have hall : ∀ r, ContDiff ℝ ∞ (iteratedDeriv r (fun t => Real.smoothTransition (σ * t + c))) := fun r => by
            induction r with
            | zero => simpa [iteratedDeriv_zero] using hcd
            | succ r ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
          exact (hall (n_r + 1)).differentiable (by simp) x
        rw [hd.hasDerivAt.neg.deriv, ← iteratedDeriv_succ]
    rw [hsub r s, abs_neg]; linarith

private theorem floerTailNorm_zero_cutoff_term_tendsto {n k : ℕ} {c_cut B : ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG_meas : ∀ i : Fin n, ∀ ab ∈ chartMultiIndices k,
      AEStronglyMeasurable (G i ab) (volume.restrict (endStrip c_cut)))
    (hfin : (∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1))) < ⊤)
    {ψ : ℕ → ℝ → ℝ} (hB_pos : 0 < B)
    (hψ_bd : ∀ N, ∀ r ≤ k, ∀ s : ℝ, |iteratedDeriv r (ψ N) s| ≤ B)
    (hψ_zero : ∀ N : ℕ, ∀ s : ℝ, s < (N : ℝ) → ψ N s = 0)
    (hGN_meas : ∀ N : ℕ, ∀ i : Fin n, ∀ ab ∈ chartMultiIndices k,
      AEStronglyMeasurable (axisMulJet (ψ N) (G i) ab) (volume.restrict (endStrip c_cut)))
    (i : Fin n) (ab : ℕ × ℕ) (hab : ab ∈ chartMultiIndices k) :
    Tendsto (fun N : ℕ =>
      ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((axisMulJet (ψ N) (G i) ab y) ^ 2))
      atTop (𝓝 0) := by
  have hmem : ab.1 + ab.2 ≤ k := mem_multiIndices_res.1 hab
  let C_ab : ℝ := ((ab.2 + 1 : ℕ) : ℝ) * (((2 ^ ab.2 : ℕ) : ℝ) * B) ^ 2
  let dom : PlaneCoord → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (C_ab * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2)
  have hdom_le : ∀ N : ℕ, ∀ y : PlaneCoord,
      ENNReal.ofReal ((axisMulJet (ψ N) (G i) ab y) ^ 2) ≤ dom y := fun N y => by
    simp only [dom]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [axisMulJet]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (ab.2 + 1))
      (fun _ => (1 : ℝ))
      (fun j => (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (ψ N) (y 1) * G i (ab.1, j) y)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans ?_
    have hsum_le : (∑ j ∈ Finset.range (ab.2 + 1),
        ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (ψ N) (y 1) * G i (ab.1, j) y) ^ 2) ≤
        (((2 ^ ab.2 : ℕ) : ℝ) * B) ^ 2 *
          ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hch : (Nat.choose ab.2 j : ℝ) ≤ ((2 ^ ab.2 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.choose ab.2 j ≤ 2 ^ ab.2 by
          by_cases h0 : ab.2 = 0
          · rw [h0]; cases j <;> simp
          · exact (Nat.choose_le_two_pow ab.2 j (Nat.pos_of_ne_zero h0)).le)
      have hder : |iteratedDeriv (ab.2 - j) (ψ N) (y 1)| ≤ B := hψ_bd N (ab.2 - j) (by omega) (y 1)
      have hcoef : ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (ψ N) (y 1)) ^ 2 ≤
          (((2 ^ ab.2 : ℕ) : ℝ) * B) ^ 2 := by
        have habs : |(Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (ψ N) (y 1)| ≤
            ((2 ^ ab.2 : ℕ) : ℝ) * B := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul hch hder (abs_nonneg _) (Nat.cast_nonneg _)
        nlinarith [sq_abs ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (ψ N) (y 1)),
          abs_nonneg ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (ψ N) (y 1))]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    calc ((ab.2 + 1 : ℕ) : ℝ) * _ ≤ ((ab.2 + 1 : ℕ) : ℝ) *
          ((((2 ^ ab.2 : ℕ) : ℝ) * B) ^ 2 * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ = C_ab * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 := by dsimp only [C_ab]; ring
  have hdom_fin : (∫⁻ y in endPeriod c_cut, dom y) ≠ ⊤ := by
    have heq : (∫⁻ y in endPeriod c_cut, dom y) =
        ENNReal.ofReal C_ab * ∑ j ∈ Finset.range (ab.2 + 1),
          ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2) := by
      have hpt : ∀ y, dom y = ENNReal.ofReal C_ab *
          ∑ j ∈ Finset.range (ab.2 + 1), ENNReal.ofReal ((G i (ab.1, j) y) ^ 2) := fun y => by
        simp only [dom, ENNReal.ofReal_mul (by positivity : 0 ≤ C_ab),
          ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      exact lintegral_finset_sum' _ fun j hj => by
        have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact (((hG_meas i (ab.1, j) (mem_multiIndices_res.2 (by omega))).mono_measure
          (Seminorm.restrict_endPeriod_le c_cut)).aemeasurable.pow_const 2).ennreal_ofReal
    rw [heq]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun j hj => ?_)
    have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlt : (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2)) < ⊤ := by
      have h0 : (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2)) =
          ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * 0 * y 1)) := by
        simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
      rw [h0]
      exact lt_of_le_of_lt
        ((Finset.single_le_sum (fun _ _ => zero_le _) (mem_multiIndices_res.2 (by omega))).trans
          (Finset.single_le_sum
            (f := fun p : Fin n => ∑ cd ∈ chartMultiIndices k,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G p cd y) ^ 2 * Real.exp (2 * 0 * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i))) hfin
    exact hlt.ne
  have hpt_zero : ∀ y : PlaneCoord,
      Tendsto (fun N : ℕ =>
        ENNReal.ofReal ((axisMulJet (ψ N) (G i) ab y) ^ 2)) atTop (𝓝 0) := fun y => by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (y 1)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hyN : y 1 < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
    have hG0 : axisMulJet (ψ N) (G i) ab y = 0 := by
      dsimp only [axisMulJet]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hev : ψ N =ᶠ[𝓝 (y 1)] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hyN) fun s hs => hψ_zero N s hs
      have hd0 : iteratedDeriv (ab.2 - j) (ψ N) (y 1) = 0 := by
        rw [hev.iteratedDeriv_eq (ab.2 - j)]
        have hzero_id : ∀ (m_r : ℕ) (x : ℝ), iteratedDeriv m_r (fun _ : ℝ => (0 : ℝ)) x = 0 := by
          intro m_r; induction m_r with
          | zero => intro x; simp [iteratedDeriv_zero]
          | succ m_r ih =>
            intro x
            have hfn : iteratedDeriv m_r (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext ih
            rw [iteratedDeriv_succ, hfn, deriv_const]
        exact hzero_id (ab.2 - j) (y 1)
      rw [hd0, mul_zero, zero_mul]
    simp [hG0]
  have hmeas : ∀ N, AEMeasurable
      (fun y => ENNReal.ofReal ((axisMulJet (ψ N) (G i) ab y) ^ 2))
      (volume.restrict (endPeriod c_cut)) := fun N =>
    (((hGN_meas N i ab hab).mono_measure
      (Seminorm.restrict_endPeriod_le c_cut)).aemeasurable.pow_const 2).ennreal_ofReal
  let g_N : ℕ → PlaneCoord → ℝ≥0∞ := fun N => (hmeas N).mk _
  have hg_meas : ∀ N, Measurable (g_N N) := fun N => (hmeas N).measurable_mk
  have hg_ae : ∀ N, (fun y => ENNReal.ofReal ((axisMulJet (ψ N) (G i) ab y) ^ 2))
      =ᵐ[volume.restrict (endPeriod c_cut)] g_N N := fun N => (hmeas N).ae_eq_mk
  have hlim_g := tendsto_lintegral_of_dominated_convergence dom hg_meas
    (fun N => (hg_ae N).mono fun y hy => hy ▸ hdom_le N y)
    hdom_fin
    (by
      filter_upwards [ae_all_iff.mpr hg_ae] with y hy
      exact (hpt_zero y).congr fun N => hy N)
  simp only [lintegral_zero] at hlim_g
  exact hlim_g.congr fun N => (lintegral_congr_ae (hg_ae N)).symm

private def cutoffTailPsi (N : ℕ) (s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((N : ℝ) + 1 - s)

private theorem cutoffTailPsi_jet {n k : ℕ} {c_cut : ℝ}
    {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet k c_cut f G) (N : ℕ) :
    FloerTailJet k c_cut (fun y => cutoffTailPsi N (y 1) • f y)
      (fun i => axisMulJet (cutoffTailPsi N) (G i)) := by
  have hψ_cd : ContDiff ℝ ∞ (cutoffTailPsi N) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  intro i ab hab
  have hmem : ab.1 + ab.2 ≤ k := mem_multiIndices_res.1 hab
  refine ⟨axisMulJet_weak (Seminorm.isOpen_endStrip' c_cut) hψ_cd
    (fun cd hcd => (hG i cd hcd).1) hmem, ?_, ?_⟩
  · intro y
    dsimp only [axisMulJet]
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
    rw [h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [(hG i (ab.1, j) (mem_multiIndices_res.2 (by omega))).2.1 y]
  · dsimp only [axisMulJet]
    refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
    have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcd_m : Continuous (fun y : PlaneCoord =>
        (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (cutoffTailPsi N) (y 1)) := by
      have hiter : ContDiff ℝ ∞ (iteratedDeriv (ab.2 - j) (cutoffTailPsi N)) := by
        have : ∀ r, ContDiff ℝ ∞ (iteratedDeriv r (cutoffTailPsi N)) := fun r => by
          induction r with
          | zero => simpa [iteratedDeriv_zero] using hψ_cd
          | succ r ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
        exact this _
      exact continuous_const.mul (hiter.continuous.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
    exact (hcd_m.aestronglyMeasurable.mul
      (hG i (ab.1, j) (mem_multiIndices_res.2 (by omega))).2.2)

private theorem floerTailNorm_zero_eq_rpow_toReal {n k : ℕ} {c_cut : ℝ}
    {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet k c_cut f G) :
    floerTailNorm k 0 c_cut f =
      ((∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2)) ^ (1 / 2 : ℝ)).toReal := by
  rw [Seminorm.floerTailNorm_eq hG]
  congr 1
  have hpow := Seminorm.floerTailJetPow_eq (δ := 0) hG
  unfold floerTailJetPow at hpow
  have hsum_eq :
      (∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1))) =
      ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ab _ =>
      lintegral_congr fun y => by simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  rw [hsum_eq] at hpow
  have hr := congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) hpow.symm
  dsimp only at hr
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hr
  exact hr

private theorem tendsto_finset_sum_ennreal_zero {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℕ → ℝ≥0∞)
    (hg : ∀ a ∈ s, Tendsto (g a) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ a ∈ s, g a N) atTop (𝓝 0) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    simpa only [zero_add] using h1.add h2

private theorem floerTailNorm_zero_cutoff_tendsto_zero {n k : ℕ} {c_cut : ℝ}
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k 0 c_cut f) :
    Tendsto (fun N : ℕ =>
      floerTailNorm k 0 c_cut (fun y => (1 - Real.smoothTransition ((N : ℝ) + 1 - y 1)) • f y))
      atTop (𝓝 0) := by
  change Tendsto (fun N : ℕ =>
    floerTailNorm k 0 c_cut (fun y => cutoffTailPsi N (y 1) • f y)) atTop (𝓝 0)
  obtain ⟨G, hG, hfin⟩ := hf
  obtain ⟨B, hB_pos, hB⟩ := iteratedDeriv_smooth_shift_bound k
  have hψ_bd : ∀ N, ∀ r ≤ k, ∀ s : ℝ, |iteratedDeriv r (cutoffTailPsi N) s| ≤ B := fun N r hr s => by
    have heq : cutoffTailPsi N = fun x => 1 - Real.smoothTransition ((-1 : ℝ) * x + ((N : ℝ) + 1)) := by
      funext x; unfold cutoffTailPsi; congr 2; ring
    rw [heq]; exact (hB ((N : ℝ) + 1) (-1) (Or.inr rfl) r hr s).2
  have hψ_zero : ∀ N : ℕ, ∀ s : ℝ, s < (N : ℝ) → cutoffTailPsi N s = 0 := fun N s hs => by
    unfold cutoffTailPsi
    rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  have hG_N : ∀ N : ℕ, FloerTailJet k c_cut (fun y => cutoffTailPsi N (y 1) • f y)
      (fun i => axisMulJet (cutoffTailPsi N) (G i)) := cutoffTailPsi_jet hG
  have hsum_tendsto : Tendsto (fun N : ℕ =>
      ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((axisMulJet (cutoffTailPsi N) (G i) ab y) ^ 2))
      atTop (𝓝 0) :=
    tendsto_finset_sum_ennreal_zero Finset.univ
      (fun i N => ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((axisMulJet (cutoffTailPsi N) (G i) ab y) ^ 2))
      fun i _ => tendsto_finset_sum_ennreal_zero (chartMultiIndices k)
        (fun ab N => ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((axisMulJet (cutoffTailPsi N) (G i) ab y) ^ 2))
        fun ab hab => floerTailNorm_zero_cutoff_term_tendsto
          (fun j cd hcd => (hG j cd hcd).2.2) hfin hB_pos hψ_bd hψ_zero
          (fun N j cd hcd => (hG_N N j cd hcd).2.2) i ab hab
  have hrpow : Tendsto (fun N : ℕ =>
      (∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((axisMulJet (cutoffTailPsi N) (G i) ab y) ^ 2)) ^
        (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hc : Continuous (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) := ENNReal.continuous_rpow_const
    have h0 : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
    simpa only [Function.comp_def, h0] using (hc.tendsto 0).comp hsum_tendsto
  have hreal : Tendsto (fun N : ℕ =>
      ((∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((axisMulJet (cutoffTailPsi N) (G i) ab y) ^ 2)) ^
        (1 / 2 : ℝ)).toReal) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞).toReal = 0 := ENNReal.zero_toReal
    simpa only [Function.comp_def, h0] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hrpow
  exact hreal.congr fun N => (floerTailNorm_zero_eq_rpow_toReal (hG_N N)).symm

private theorem weakDeriv_congr_both' {U : Set PlaneCoord} {v : PlaneCoord}
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ}
    (hf : f₁ =ᵐ[volume.restrict U] f₂) (hg : g₁ =ᵐ[volume.restrict U] g₂)
    (h : chartWeakDeriv U v f₁ g₁) : chartWeakDeriv U v f₂ g₂ :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_congr
    h hf hg

private def chiCut (b₀ : Bool) (N : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition (if b₀ then (N : ℝ) + 1 - s else s + (N : ℝ) + 1)

private def negIf (b₀ : Bool) (s : ℝ) : ℝ := if b₀ then -s else s

/-- Every `w₀ : P.W₀` in a `MixedWeightPiece` satisfies `FloerWeakEquation Conn .trajectory ξ ζ`
for `P.srcRel w₀ ξ`, `P.tgtRel (P.D w₀) ζ`. -/
theorem mixedPiece_weakEquation
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} {b₀ : Bool}
    {A : FloerTube (floerOrbitAt p q b₀)} {C : FloerCompactStabilization m}
    (P : MixedWeightPiece m b₀ A C)
    (Conn : FloerConnectionData m.stage.includeData.1.raw)
    {w₀ : P.W₀} {ξ : FloerAlong m.stage.includeData.1.raw}
    {ζ : FloerForms m.stage.includeData.1.raw}
    (hξ : P.srcRel w₀ ξ) (hζ : P.tgtRel (P.D w₀) ζ) :
    FloerWeakEquation Conn .trajectory ξ ζ := by
  letI := T.σ.manifold
  let x := m.stage.includeData.1
  let X := x.raw
  letI : ChartedSpace T.B X.target.M := T.charts
  letI : IsManifold T.I ∞ X.target.M := T.σ.manifold
  have hk : 6 ≤ k := X.small.1
  have h4 : 4 ≤ k := by omega
  have hδ : 0 ≤ δ := X.small.2.1.le
  have reflectAt_invol_local : ∀ b (y : PlaneCoord), reflectAt b (reflectAt b y) = y := fun b y => by
    cases b <;> ext i <;> fin_cases i <;> simp [reflectAt, planeDir] <;> ring
  have hξ_mem : ξ ∈ mixedSourceCarrier P.choice b₀ := P.srcReal.rep_mem w₀ ξ hξ
  have hζ_mem : ζ ∈ mixedTargetCarrier P.choice b₀ := P.tgtReal.rep_mem (P.D w₀) ζ hζ
  -- Cutoff `χ N s`: `1` on `(reflectAt b₀ (0, s)) 1 ≤ N`, `0` on `N + 1 ≤ (reflectAt b₀ (0, s)) 1`
  let χ : ℕ → ℝ → ℝ := chiCut b₀
  have hχ_cd : ∀ N, ContDiff ℝ ∞ (χ N) := fun N => by
    cases b₀ <;> simp only [χ, chiCut, Bool.false_eq_true, ↓reduceIte]
    · exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const)
    · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hχ_one : ∀ N : ℕ, ∀ z : PlaneCoord, (reflectAt b₀ z) 1 ≤ (N : ℝ) → χ N (z 1) = 1 := by
    intro N z hz
    cases b₀ <;> simp only [χ, chiCut, Bool.false_eq_true, ↓reduceIte]
    · have h1 : (reflectAt false z) 1 = -(z 1) := by simp [reflectAt, planeDir]; ring
      rw [h1] at hz; exact Real.smoothTransition.one_of_one_le (by linarith)
    · have h1 : (reflectAt true z) 1 = z 1 := by simp [reflectAt]
      rw [h1] at hz; exact Real.smoothTransition.one_of_one_le (by linarith)
  have hχ_zero : ∀ N : ℕ, ∀ z : PlaneCoord, (N : ℝ) + 1 ≤ (reflectAt b₀ z) 1 → χ N (z 1) = 0 := by
    intro N z hz
    cases b₀ <;> simp only [χ, chiCut, Bool.false_eq_true, ↓reduceIte]
    · have h1 : (reflectAt false z) 1 = -(z 1) := by simp [reflectAt, planeDir]; ring
      rw [h1] at hz; exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · have h1 : (reflectAt true z) 1 = z 1 := by simp [reflectAt]
      rw [h1] at hz; exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ_out_eq : ∀ N : ℕ, ∀ y : PlaneCoord,
      χ N ((reflectAt b₀ y) 1) = Real.smoothTransition ((N : ℝ) + 1 - y 1) := fun N y => by
    cases b₀ <;> simp only [χ, chiCut, Bool.false_eq_true, ↓reduceIte]
    · have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
      rw [h1]; congr 1; ring
    · have h1 : (reflectAt true y) 1 = y 1 := by simp [reflectAt]
      rw [h1]
  -- Bound on `P.choice.patch` regions
  have hpatch_bd : ∀ j : Fin P.choice.m, ∃ M : ℝ, ∀ z ∈ (P.choice.patch j).region, |z 1| ≤ M := fun j => by
    obtain ⟨R, hR⟩ := (P.choice.patch j).isCompact_closure.isBounded.subset_closedBall (0 : PlaneCoord)
    refine ⟨max R 0, fun z hz => ?_⟩
    have h1 := mem_closedBall_zero_iff.mp (hR (subset_closure hz))
    exact (FloerOperatorBound.RegularityTail.abs_coord_le z 1).trans (h1.trans (le_max_left _ _))
  choose Mj hMj using hpatch_bd
  let M_p : ℝ := (∑ j : Fin P.choice.m, max (Mj j) 0) + 1
  have hM_p : ∀ j : Fin P.choice.m, ∀ z ∈ (P.choice.patch j).region, |z 1| ≤ M_p := fun j z hz =>
    (hMj j z hz).trans ((le_max_left _ _).trans
      ((Finset.single_le_sum (f := fun i => max (Mj i) 0) (fun _ _ => le_max_right _ _)
        (Finset.mem_univ j)).trans (by dsimp only [M_p]; linarith)))
  -- Cutoff sections `ξ_N N = χ N (y 1) • ξ y`
  let ξ_N : ℕ → FloerAlong X := fun N y => χ N (y 1) • ξ y
  obtain ⟨B_χ, hB_χ_pos, hB_χ⟩ := iteratedDeriv_smooth_shift_bound k
  have hξ_N_mem : ∀ N : ℕ, ξ_N N ∈ P.choice.sourceCarrier ∧ ξ_N N ∈ mixedSourceCarrier P.choice b₀ := by
    intro N
    have hper : IsPeriodicAE (ξ_N N) := by
      filter_upwards [hξ_mem.1] with y hy
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      simp only [ξ_N, h1, hy]
    have hloc : X.IsLocalSobolev X.k (ξ_N N) := fun Q => by
      have hsm : ContDiff ℝ ∞ (fun y : PlaneCoord => χ N (y 1)) :=
        (hχ_cd N).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
      have heq : Q.expr (ξ_N N) = fun y => χ N (y 1) • Q.expr ξ y := by
        funext y; simp [FloerPatch.expr, ξ_N, _root_.map_smul]
      rw [heq]
      exact HoferGluing.Preglue.isChartSobolevVec_smul_smooth Q.isOpen_region Q.isCompact_closure
        hsm (hξ_mem.2.1 Q)
    have htail_b0_δ : IsFloerTail X.k X.δ P.choice.cut
        (X.tubeExpr b₀ (P.choice.tube b₀) (ξ_N N)) :=
      HoferGluing.Associativity.TripleLinear.isFloerTail_of_zero_far (x := x) (m := X.k)
        h4 le_rfl P.choice b₀ (ξ_N N) hper hloc ((N : ℝ) + 1) fun y hy => by
          have hy1 : (N : ℝ) + 1 ≤ (reflectAt b₀ (reflectAt b₀ y)) 1 := by
            rw [reflectAt_invol_local]; exact hy
          simp [ξ_N, hχ_zero N _ hy1]
    have htail_b0_0 : IsFloerTail X.k 0 P.choice.cut
        (X.tubeExpr b₀ (P.choice.tube b₀) (ξ_N N)) := by
      obtain ⟨G, hG, hfin⟩ := htail_b0_δ
      have hmeas_ep : MeasurableSet (endPeriod P.choice.cut) :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
      refine ⟨G, hG, lt_of_le_of_lt ?_ hfin⟩
      unfold floerTailJetPow
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hmeas_ep] with y hy
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      exact Real.exp_le_exp.mpr (by nlinarith [X.small.2.1.le, P.choice.zero_le_cut, hy.2.2])
    have htail_nb0 : IsFloerTail X.k X.δ P.choice.cut
        (X.tubeExpr (!b₀) (P.choice.tube (!b₀)) (ξ_N N)) := by
      have horig := hξ_mem.2.2 (!b₀)
      have hmix : mixedEndWeight X.δ b₀ (!b₀) = X.δ := by
        simp [mixedEndWeight]
      rw [hmix] at horig
      obtain ⟨G, hG, hfin⟩ := horig
      let a_nb : ℝ → ℝ := fun s => χ N (negIf b₀ s)
      have ha_cd : ContDiff ℝ ∞ a_nb := by
        cases b₀ <;> simp only [a_nb, χ, chiCut, negIf, Bool.false_eq_true, ↓reduceIte]
        · exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const)
        · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_neg)
      have ha_bd : ∀ r ≤ X.k, ∀ s : ℝ, |iteratedDeriv r a_nb s| ≤ B_χ := fun r hr s => by
        cases b₀ <;> simp only [a_nb, χ, chiCut, negIf, Bool.false_eq_true, ↓reduceIte]
        · have heq : (fun x => Real.smoothTransition (x + (N : ℝ) + 1)) =
              fun x => Real.smoothTransition ((1 : ℝ) * x + ((N : ℝ) + 1)) := by
            funext x; congr 1; ring
          rw [heq]; exact (hB_χ ((N : ℝ) + 1) 1 (Or.inl rfl) r hr s).1
        · have heq : (fun x => Real.smoothTransition ((N : ℝ) + 1 - -x)) =
              fun x => Real.smoothTransition ((1 : ℝ) * x + ((N : ℝ) + 1)) := by
            funext x; congr 1; ring
          rw [heq]; exact (hB_χ ((N : ℝ) + 1) 1 (Or.inl rfl) r hr s).1
      have hax := HoferGluing.Associativity.TripleLinear.axisMulJet_tail
        (δ := X.δ) (N := P.choice.cut) hB_χ_pos.le ha_cd (fun r hr s _ => ha_bd r hr s) hG
      have hteq : X.tubeExpr (!b₀) (P.choice.tube (!b₀)) (ξ_N N) =
          fun y => a_nb (y 1) • X.tubeExpr (!b₀) (P.choice.tube (!b₀)) ξ y := by
        funext y
        have href : (reflectAt (!b₀) y) 1 = negIf b₀ (y 1) := by
          cases b₀ <;> simp [reflectAt, planeDir, negIf] <;> ring
        simp [FloerCylinderInput.tubeExpr, ξ_N, a_nb, href, _root_.map_smul]
      rw [hteq]
      exact ⟨_, hax.1, lt_of_le_of_lt hax.2 (ENNReal.mul_lt_top ENNReal.ofReal_ne_top.lt_top hfin)⟩
    refine ⟨⟨hper, hloc, fun b => ?_⟩, ⟨hper, hloc, fun b => ?_⟩⟩
    · by_cases hb : b = b₀
      · subst hb; exact htail_b0_δ
      · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
        subst hbn; exact htail_nb0
    · by_cases hb : b = b₀
      · subst hb; simp only [mixedEndWeight, ↓reduceIte]; exact htail_b0_0
      · have hbn : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
        subst hbn; simp only [mixedEndWeight, Bool.not_eq_self, ↓reduceIte]; exact htail_nb0
  -- Classes `w_N : m.W`, `w₀_N : P.W₀`, and outputs `ζ_N`
  have hex_N : ∀ N : ℕ, ∃ (w_N : m.W) (w₀_N : P.W₀) (ζ_N : FloerForms X),
      m.src.rel w_N (ξ_N N) ∧ P.srcRel w₀_N (ξ_N N) ∧
      m.tgt.rel (m.op w_N) ζ_N ∧ P.tgtRel (P.D w₀_N) ζ_N ∧
      FloerWeakEquation Conn .trajectory (ξ_N N) ζ_N := fun N => by
    have hmc : ξ_N N ∈ m.src.choice.sourceCarrier :=
      alongSet_change P.choice m.src.choice X.k h4 le_rfl (hξ_N_mem N).1
    obtain ⟨w_N, hw_N⟩ := m.src.isRealization.surj (ξ_N N) hmc
    obtain ⟨w₀_N, hw₀_N⟩ := P.srcReal.surj (ξ_N N) (hξ_N_mem N).2
    obtain ⟨ζ_N, hζ_N⟩ := m.tgt.isRealization.exists_rep (m.op w_N)
    refine ⟨w_N, w₀_N, ζ_N, hw_N, hw₀_N, hζ_N,
      P.D_compat w_N w₀_N (ξ_N N) ζ_N hw_N hw₀_N hζ_N,
      RealizesFloerDerivativeOn.weak m.models Conn hw_N hζ_N⟩
  choose w_N w₀_N ζ_N hw_N hw₀_N hζ_N_m hζ_N_P hweq_N using hex_N
  -- `‖w₀_N N - w₀‖ → 0` as `N → ∞`
  have hw0_tendsto : Tendsto (fun N : ℕ => ‖w₀_N N - w₀‖) atTop (𝓝 0) := by
    have htail_lim : Tendsto (fun N : ℕ =>
        floerTailNorm X.k 0 P.choice.cut
          (fun y => (1 - Real.smoothTransition ((N : ℝ) + 1 - y 1)) •
            X.tubeExpr b₀ (P.choice.tube b₀) ξ y)) atTop (𝓝 0) := by
      have h0 := hξ_mem.2.2 b₀
      simp only [mixedEndWeight, ↓reduceIte] at h0
      exact floerTailNorm_zero_cutoff_tendsto_zero h0
    obtain ⟨N_big, hN_big⟩ := exists_nat_gt (max M_p (P.choice.cut + 2))
    refine htail_lim.congr' ?_
    filter_upwards [eventually_ge_atTop N_big] with N hN
    have hN_gt : max M_p (P.choice.cut + 2) < (N : ℝ) := lt_of_lt_of_le hN_big (Nat.cast_le.mpr hN)
    have hdiff_rel : P.srcRel (w₀ - w₀_N N) (fun y => (1 - χ N (y 1)) • ξ y) := by
      have h1 := P.srcReal.rel_add _ _ _ _ hξ (P.srcReal.rel_smul (-1) _ _ (hw₀_N N))
      have heq : ξ + (-1 : ℝ) • ξ_N N = fun y => (1 - χ N (y 1)) • ξ y := by
        funext y; simp only [Pi.add_apply, Pi.smul_apply, ξ_N]; module
      rw [heq] at h1
      simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
    rw [norm_sub_rev, P.srcReal.norm_rep _ _ hdiff_rel]
    unfold mixedSourceNorm mixedAlongNorm
    have hpatches_zero : ∑ j : Fin P.choice.m,
        chartSobolevNormVec (P.choice.patch j).region X.k 2
          ((P.choice.patch j).expr (fun y => (1 - χ N (y 1)) • ξ y)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have heq : (P.choice.patch j).expr (fun y => (1 - χ N (y 1)) • ξ y) =ᵐ[volume.restrict (P.choice.patch j).region]
          fun _ => 0 := by
        filter_upwards [ae_restrict_mem (P.choice.patch j).isOpen_region.measurableSet] with y hy
        have hy1 : (reflectAt b₀ y) 1 ≤ (N : ℝ) := by
          have habs : |y 1| ≤ M_p := hM_p j y hy
          have href : |(reflectAt b₀ y) 1| = |y 1| := by
            cases b₀
            · simp only [reflectAt, Bool.false_eq_true, ↓reduceIte, planeDir, PiLp.sub_apply,
                PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul, mul_one]
              rw [show y 1 - 2 * y 1 = -(y 1) by ring, abs_neg]
            · simp [reflectAt]
          have := (abs_le.mp (href.symm ▸ habs)).2
          linarith [le_max_left M_p (P.choice.cut + 2)]
        simp [FloerPatch.expr, hχ_one N y hy1]
      unfold chartSobolevNormVec
      refine Finset.sum_eq_zero fun i _ => ?_
      change (chartSobolevENorm (P.choice.patch j).region X.k 2 _).toReal = 0
      rw [chartSobolevENorm_congr_ae (heq.mono fun y hy => congrFun hy i)]
      simp only [Pi.zero_apply]
      rw [chartSobolevENorm_zero_box (P.choice.patch j).isOpen_region, ENNReal.zero_toReal]
    have hnb0_zero : floerTailNorm X.k (mixedEndWeight X.δ b₀ (!b₀)) P.choice.cut
        (X.tubeExpr (!b₀) (P.choice.tube (!b₀)) (fun y => (1 - χ N (y 1)) • ξ y)) = 0 := by
      have hae : X.tubeExpr (!b₀) (P.choice.tube (!b₀)) (fun y => (1 - χ N (y 1)) • ξ y) =ᵐ[volume.restrict (endStrip P.choice.cut)]
          fun _ => 0 := by
        filter_upwards [ae_restrict_mem (Seminorm.isOpen_endStrip' P.choice.cut).measurableSet] with y hy
        have hy1 : (reflectAt b₀ (reflectAt (!b₀) y)) 1 ≤ (N : ℝ) := by
          have h1 : (reflectAt b₀ (reflectAt (!b₀) y)) 1 = -(y 1) := by
            cases b₀ <;> simp [reflectAt, planeDir] <;> ring
          rw [h1]; linarith [P.choice.zero_le_cut, le_max_right M_p (P.choice.cut + 2), show P.choice.cut < y 1 from hy]
        simp [FloerCylinderInput.tubeExpr, hχ_one N _ hy1]
      have hG0 : FloerTailJet X.k P.choice.cut
          (X.tubeExpr (!b₀) (P.choice.tube (!b₀)) (fun y => (1 - χ N (y 1)) • ξ y))
          (fun _ _ _ => 0) := fun i ab _ => by
        refine ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩
        unfold chartWeakDerivMulti
        generalize chartDirectionWord ab = w
        induction w with
        | nil => exact hae.mono fun y hy => congrFun hy i
        | cons v w ih => exact ⟨fun _ => 0, ih, Seminorm.weakDeriv_zero _ v⟩
      rw [Seminorm.floerTailNorm_eq hG0]
      have hjv0 : Seminorm.jetVec X.k (mixedEndWeight X.δ b₀ (!b₀))
          (fun (_ : Fin (P.choice.tube (!b₀)).n) (_ : ℕ × ℕ) (_ : PlaneCoord) => (0 : ℝ)) = 0 := by
        funext y; ext idx; simp [Seminorm.jetVec]
      simp only [Seminorm.jetQ, hjv0, eLpNorm_zero, ENNReal.zero_toReal]
    have hsum_bool : (∑ b : Bool, floerTailNorm X.k (mixedEndWeight X.δ b₀ b) P.choice.cut
        (X.tubeExpr b (P.choice.tube b) (fun y => (1 - χ N (y 1)) • ξ y))) =
        floerTailNorm X.k 0 P.choice.cut
          (X.tubeExpr b₀ (P.choice.tube b₀) (fun y => (1 - χ N (y 1)) • ξ y)) := by
      cases b₀
      · rw [Fintype.sum_bool]
        have hnb : (!false) = true := rfl
        rw [← hnb, hnb0_zero, zero_add]; simp [mixedEndWeight]
      · rw [Fintype.sum_bool]
        have hnb : (!true) = false := rfl
        rw [← hnb, hnb0_zero, add_zero]; simp [mixedEndWeight]
    rw [hpatches_zero, zero_add, hsum_bool]
    congr 1; funext y
    simp only [FloerCylinderInput.tubeExpr, _root_.map_smul, hχ_out_eq]
  -- By continuity of `P.D`, `‖P.D (w₀_N N) - P.D w₀‖ → 0`
  have hD_tendsto : Tendsto (fun N : ℕ => ‖P.D (w₀_N N) - P.D w₀‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g := fun N => ‖P.D‖ * ‖w₀_N N - w₀‖)
      (fun N => by rw [← map_sub]; exact P.D.le_opNorm (w₀_N N - w₀)) ?_
    simpa only [mul_zero] using hw0_tendsto.const_mul ‖P.D‖
  -- Extract a fast-converging strictly increasing subsequence `φ` with `‖P.D (w₀_N (φ j)) - P.D w₀‖ ≤ (1 / 2) ^ j`
  have hex_step : ∀ (j : ℕ) (n_prev : ℕ), ∃ N > n_prev, ‖P.D (w₀_N N) - P.D w₀‖ ≤ (1 / 2 : ℝ) ^ j := by
    intro j n_prev
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hD_tendsto ((1 / 2 : ℝ) ^ j) (by positivity)
    refine ⟨max N₁ (n_prev + 1), by omega, ?_⟩
    have h := hN₁ (max N₁ (n_prev + 1)) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h.le
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex_step 0 0))
    (fun j prev => Classical.choose (hex_step (j + 1) prev))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    (Classical.choose_spec (hex_step (j + 1) (φ j))).1
  have hφ_bd : ∀ j : ℕ, ‖P.D (w₀_N (φ j)) - P.D w₀‖ ≤ (1 / 2 : ℝ) ^ j := fun j => by
    cases j with
    | zero => exact (Classical.choose_spec (hex_step 0 0)).2
    | succ j => exact (Classical.choose_spec (hex_step (j + 1) (φ j))).2
  -- Helper: summable L² norms on an open/measurable set imply a.e. convergence to `0`
  have hae_of_l2_sum : ∀ {S : Set PlaneCoord} {f_seq : ℕ → PlaneCoord → ℝ},
      (∀ j, AEMeasurable (fun y => ENNReal.ofReal ((f_seq j y) ^ 2)) (volume.restrict S)) →
      (∀ j, ∫⁻ y in S, ENNReal.ofReal ((f_seq j y) ^ 2) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j)) →
      ∀ᵐ y ∂(volume.restrict S), Tendsto (fun j => f_seq j y) atTop (𝓝 0) := by
    intro S f_seq hm hbd
    have htsum_lt : (∫⁻ y in S, ∑' j : ℕ, ENNReal.ofReal ((f_seq j y) ^ 2)) < ⊤ := by
      rw [lintegral_tsum hm]
      have h1 : (∑' j : ℕ, ∫⁻ y in S, ENNReal.ofReal ((f_seq j y) ^ 2)) ≤
          ∑' j : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := ENNReal.tsum_le_tsum hbd
      refine lt_of_le_of_lt h1 ?_
      have hgeo : Summable (fun j : ℕ => (1 / 4 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hgeo]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) htsum_lt.ne] with y hy
    have hsumm : Summable (fun j : ℕ => (f_seq j y) ^ 2) := by
      refine summable_of_sum_le (c := (∑' j : ℕ, ENNReal.ofReal ((f_seq j y) ^ 2)).toReal)
        (fun j => sq_nonneg _) fun s => ?_
      have h1 : ENNReal.ofReal (∑ j ∈ s, (f_seq j y) ^ 2) ≤ ∑' j : ℕ, ENNReal.ofReal ((f_seq j y) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        exact ENNReal.sum_le_tsum s
      have h2 := ENNReal.toReal_mono hy.ne h1
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
    have hsq0 : Tendsto (fun j => (f_seq j y) ^ 2) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
    have habs0 : Tendsto (fun j => |f_seq j y|) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq0
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr habs0
  -- A.e. convergence `ζ_N (φ j) y (planeDir d) → ζ y (planeDir d)` on all of `PlaneCoord`
  have hζ_conv_dir : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord,
      Tendsto (fun j => ζ_N (φ j) y (planeDir d)) atTop (𝓝 (ζ y (planeDir d))) := by
    intro d
    have hnorm_j : ∀ j : ℕ, mixedTargetNorm P.choice b₀ (ζ_N (φ j) - ζ) ≤ (1 / 2 : ℝ) ^ j := fun j => by
      have hrel : P.tgtRel (P.D (w₀_N (φ j)) - P.D w₀) (ζ_N (φ j) - ζ) := by
        have h1 := P.tgtReal.rel_add _ _ _ _ (hζ_N_P (φ j)) (P.tgtReal.rel_smul (-1) _ _ hζ)
        simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
      rw [← P.tgtReal.norm_rep _ _ hrel]
      exact hφ_bd j
    -- 1. On each patch `p_idx`
    have hpatch_ae : ∀ p_idx : Fin P.choice.m, ∀ᵐ y ∂(volume.restrict (P.choice.patch p_idx).region),
        Tendsto (fun j => ζ_N (φ j) y (planeDir d)) atTop (𝓝 (ζ y (planeDir d))) := by
      intro p_idx
      have hcoord : ∀ i : Fin (P.choice.patch p_idx).dim,
          ∀ᵐ y ∂(volume.restrict (P.choice.patch p_idx).region),
            Tendsto (fun j => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i)
              atTop (𝓝 0) := by
        intro i
        have hsob_j : ∀ j : ℕ, IsChartSobolev (P.choice.patch p_idx).region (X.k - 1) 2
            (fun y => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) := fun j => by
          have hmem : ζ_N (φ j) - ζ ∈ mixedTargetCarrier P.choice b₀ := by
            have h1 := P.tgtReal.rel_add _ _ _ _ (hζ_N_P (φ j)) (P.tgtReal.rel_smul (-1) _ _ hζ)
            exact P.tgtReal.rep_mem _ _ (by simpa only [neg_one_smul, ← sub_eq_add_neg] using h1)
          exact (hmem.2.2 d).1 (P.choice.patch p_idx) i
        have hbd_j : ∀ j : ℕ,
            ∫⁻ y in (P.choice.patch p_idx).region,
              ENNReal.ofReal (((P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) ^ 2) ≤
            ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
          intro j
          have hle_half : (chartSobolevENorm (P.choice.patch p_idx).region (X.k - 1) 2
              (fun y => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i)).toReal ≤
              (1 / 2 : ℝ) ^ j := by
            have h1 : (chartSobolevENorm (P.choice.patch p_idx).region (X.k - 1) 2
                (fun y => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i)).toReal ≤
                chartSobolevNormVec (P.choice.patch p_idx).region (X.k - 1) 2
                  ((P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) := by
              unfold chartSobolevNormVec chartSobolevNorm
              exact Finset.single_le_sum
                (f := fun i' => (chartSobolevENorm (P.choice.patch p_idx).region (X.k - 1) 2
                  (fun y => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i')).toReal)
                (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
            have h2 : chartSobolevNormVec (P.choice.patch p_idx).region (X.k - 1) 2
                ((P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) ≤
                mixedAlongNorm P.choice (X.k - 1) X.δ b₀ (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) := by
              unfold mixedAlongNorm
              have hnn : 0 ≤ ∑ b : Bool, floerTailNorm (X.k - 1) (mixedEndWeight X.δ b₀ b) P.choice.cut
                  (X.tubeExpr b (P.choice.tube b) (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) :=
                Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
              have hp : chartSobolevNormVec (P.choice.patch p_idx).region (X.k - 1) 2
                  ((P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) ≤
                  ∑ q_idx, chartSobolevNormVec (P.choice.patch q_idx).region (X.k - 1) 2
                    ((P.choice.patch q_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) :=
                Finset.single_le_sum
                  (f := fun q_idx => chartSobolevNormVec (P.choice.patch q_idx).region (X.k - 1) 2
                    ((P.choice.patch q_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d))))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
                  (Finset.mem_univ p_idx)
              linarith
            have h3 : mixedAlongNorm P.choice (X.k - 1) X.δ b₀ (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) ≤
                mixedTargetNorm P.choice b₀ (ζ_N (φ j) - ζ) := by
              unfold mixedTargetNorm
              exact Finset.single_le_sum
                (f := fun d' => mixedAlongNorm P.choice (X.k - 1) X.δ b₀
                  (fun z => (ζ_N (φ j) - ζ) z (planeDir d')))
                (fun d' _ => add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
                  (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
                (Finset.mem_univ d)
            exact h1.trans (h2.trans (h3.trans (hnorm_j j)))
          have hfin_e := chartSobolevENorm_ne_top_of_isChartSobolev (hsob_j j)
          have hpow_le : chartSobolevNormPow (P.choice.patch p_idx).region (X.k - 1) 2
              (fun y => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) ≤
              ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
            have he : chartSobolevENorm (P.choice.patch p_idx).region (X.k - 1) 2
                (fun y => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) ≤
                ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
              rw [← ENNReal.ofReal_toReal hfin_e]; exact ENNReal.ofReal_le_ofReal hle_half
            have hsq := pow_le_pow_left' he 2
            unfold chartSobolevENorm at hsq
            have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
            rw [h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hsq
            norm_num at hsq
            rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm j 2, pow_mul] at hsq
            norm_num at hsq
            exact hsq
          refine le_trans ?_ hpow_le
          unfold chartSobolevNormPow
          refine le_iInf fun G_p => le_iInf fun hG_p => ?_
          have h00 : (0, 0) ∈ chartMultiIndices (X.k - 1) := mem_multiIndices_res.2 (by omega)
          have h00_ae : G_p (0, 0) =ᵐ[volume.restrict (P.choice.patch p_idx).region]
              (fun y => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) :=
            (hG_p (0, 0) h00).1.symm
          have hterm : (∫⁻ y in (P.choice.patch p_idx).region,
              ENNReal.ofReal (((P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) ^ 2)) =
              ∫⁻ y in (P.choice.patch p_idx).region,
                ((‖G_p (0, 0) y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) := by
            have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
            rw [h2]
            refine lintegral_congr_ae (h00_ae.mono fun y hy => ?_)
            dsimp only at hy ⊢
            rw [← hy]; change _ = ‖G_p (0, 0) y‖ₑ ^ (2 : ℝ)
            rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_two, sq_abs]
          rw [hterm]
          exact Finset.single_le_sum
            (f := fun cd => ∫⁻ y in (P.choice.patch p_idx).region,
              ((‖G_p cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal))
            (fun _ _ => zero_le _) h00
        have hm_j : ∀ j : ℕ, AEMeasurable
            (fun y => ENNReal.ofReal (((P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) ^ 2))
            (volume.restrict (P.choice.patch p_idx).region) := fun j => by
          obtain ⟨G_p, hG_p⟩ := hsob_j j
          have h00 : (0, 0) ∈ chartMultiIndices (X.k - 1) := mem_multiIndices_res.2 (by omega)
          have h00_ae : G_p (0, 0) =ᵐ[volume.restrict (P.choice.patch p_idx).region]
              (fun y => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) :=
            (hG_p (0, 0) h00).1.symm
          exact (((hG_p (0, 0) h00).2.1.congr h00_ae).aemeasurable.pow_const 2).ennreal_ofReal
        exact hae_of_l2_sum hm_j hbd_j
      have hall : ∀ᵐ y ∂(volume.restrict (P.choice.patch p_idx).region),
          ∀ i : Fin (P.choice.patch p_idx).dim,
            Tendsto (fun j => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i)
              atTop (𝓝 0) := ae_all_iff.mpr hcoord
      filter_upwards [hall, ae_restrict_mem (P.choice.patch p_idx).isOpen_region.measurableSet] with y hy hyreg
      have hvec : Tendsto (fun j => (P.choice.patch p_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y)
          atTop (𝓝 0) := tendsto_pi_nhds.mpr hy
      have hto : Tendsto (fun j => X.toCoords (P.choice.patch p_idx).base (X.liftMap y)
          ((ζ_N (φ j) - ζ) y (planeDir d))) atTop (𝓝 0) := by
        have := ((P.choice.patch p_idx).frame.symm.continuous.tendsto 0).comp hvec
        simpa only [Function.comp_def, map_zero, FloerPatch.expr, ContinuousLinearEquiv.symm_apply_apply] using this
      -- Apply `fromCoords` to invert `toCoords`
      have hinv : ∀ v : T.E, mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I (P.choice.patch p_idx).base).symm
          (extChartAt T.I (P.choice.patch p_idx).base (X.liftMap y))
          (X.toCoords (P.choice.patch p_idx).base (X.liftMap y) v) = v := fun v => by
        exact fromCoords_toCoords X (P.choice.patch p_idx).base
          (by simpa [extChartAt, FloerCylinderInput.liftMap] using
            (P.choice.patch p_idx).inPatch (subset_closure hyreg)) v
      have hsub0 : Tendsto (fun j => (ζ_N (φ j) - ζ) y (planeDir d)) atTop (𝓝 0) := by
        have hc := (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I (P.choice.patch p_idx).base).symm
          (extChartAt T.I (P.choice.patch p_idx).base (X.liftMap y))).continuous
        have := (hc.tendsto 0).comp hto
        simpa only [Function.comp_def, map_zero, hinv] using this
      have := hsub0.add_const (ζ y (planeDir d))
      simpa only [zero_add] using this.congr fun j => by
        show (ζ_N (φ j) y (planeDir d) - ζ y (planeDir d)) + ζ y (planeDir d) = ζ_N (φ j) y (planeDir d)
        abel
    -- 2. On each end `b : Bool`
    have hend_ae : ∀ b : Bool, ∀ᵐ y ∂(volume.restrict (endPeriod P.choice.cut)),
        Tendsto (fun j => ζ_N (φ j) (reflectAt b y) (planeDir d)) atTop
          (𝓝 (ζ (reflectAt b y) (planeDir d))) := by
      intro b
      have hcoord : ∀ i : Fin (P.choice.tube b).n,
          ∀ᵐ y ∂(volume.restrict (endPeriod P.choice.cut)),
            Tendsto (fun j => X.tubeExpr b (P.choice.tube b)
              (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) atTop (𝓝 0) := by
        intro i
        have htail_j : ∀ j : ℕ, IsFloerTail (X.k - 1) (mixedEndWeight X.δ b₀ b) P.choice.cut
            (X.tubeExpr b (P.choice.tube b) (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) := fun j => by
          have hmem : ζ_N (φ j) - ζ ∈ mixedTargetCarrier P.choice b₀ := by
            have h1 := P.tgtReal.rel_add _ _ _ _ (hζ_N_P (φ j)) (P.tgtReal.rel_smul (-1) _ _ hζ)
            exact P.tgtReal.rep_mem _ _ (by simpa only [neg_one_smul, ← sub_eq_add_neg] using h1)
          exact (hmem.2.2 d).2 b
        have hbd_j : ∀ j : ℕ,
            ∫⁻ y in endPeriod P.choice.cut,
              ENNReal.ofReal ((X.tubeExpr b (P.choice.tube b)
                (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) ^ 2) ≤
            ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
          intro j
          obtain ⟨G_t, hG_t, hfin_t⟩ := htail_j j
          have hle_half : floerTailNorm (X.k - 1) (mixedEndWeight X.δ b₀ b) P.choice.cut
              (X.tubeExpr b (P.choice.tube b) (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) ≤
              (1 / 2 : ℝ) ^ j := by
            have h1 : floerTailNorm (X.k - 1) (mixedEndWeight X.δ b₀ b) P.choice.cut
                (X.tubeExpr b (P.choice.tube b) (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) ≤
                mixedAlongNorm P.choice (X.k - 1) X.δ b₀ (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) := by
              unfold mixedAlongNorm
              have hnn : 0 ≤ ∑ q_idx, chartSobolevNormVec (P.choice.patch q_idx).region (X.k - 1) 2
                  ((P.choice.patch q_idx).expr (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
              have hb' : floerTailNorm (X.k - 1) (mixedEndWeight X.δ b₀ b) P.choice.cut
                  (X.tubeExpr b (P.choice.tube b) (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) ≤
                  ∑ b' : Bool, floerTailNorm (X.k - 1) (mixedEndWeight X.δ b₀ b') P.choice.cut
                    (X.tubeExpr b' (P.choice.tube b') (fun z => (ζ_N (φ j) - ζ) z (planeDir d))) :=
                Finset.single_le_sum
                  (f := fun b' : Bool => floerTailNorm (X.k - 1) (mixedEndWeight X.δ b₀ b') P.choice.cut
                    (X.tubeExpr b' (P.choice.tube b') (fun z => (ζ_N (φ j) - ζ) z (planeDir d))))
                  (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
              linarith
            have h2 : mixedAlongNorm P.choice (X.k - 1) X.δ b₀ (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) ≤
                mixedTargetNorm P.choice b₀ (ζ_N (φ j) - ζ) := by
              unfold mixedTargetNorm
              exact Finset.single_le_sum
                (f := fun d' : Fin 2 => mixedAlongNorm P.choice (X.k - 1) X.δ b₀
                  (fun z => (ζ_N (φ j) - ζ) z (planeDir d')))
                (fun d' _ => add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
                  (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))
                (Finset.mem_univ d)
            exact h1.trans (h2.trans (hnorm_j j))
          rw [Seminorm.floerTailNorm_eq hG_t] at hle_half
          have hQ_ne : Seminorm.jetQ (X.k - 1) (mixedEndWeight X.δ b₀ b) P.choice.cut G_t ≠ ⊤ := by
            rw [Seminorm.floerTailJetPow_eq hG_t] at hfin_t
            exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hfin_t; exact lt_irrefl ⊤ hfin_t
          have hpow : (Seminorm.jetQ (X.k - 1) (mixedEndWeight X.δ b₀ b) P.choice.cut G_t) ^ 2 ≤
              ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := by
            have he : Seminorm.jetQ (X.k - 1) (mixedEndWeight X.δ b₀ b) P.choice.cut G_t ≤
                ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
              rw [← ENNReal.ofReal_toReal hQ_ne]; exact ENNReal.ofReal_le_ofReal hle_half
            have hsq := pow_le_pow_left' he 2
            rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm j 2, pow_mul] at hsq
            norm_num at hsq; exact hsq
          have h00 : (0, 0) ∈ chartMultiIndices (X.k - 1) := mem_multiIndices_res.2 (by omega)
          have h00_ae : G_t i (0, 0) =ᵐ[volume.restrict (endPeriod P.choice.cut)]
              (fun y => X.tubeExpr b (P.choice.tube b) (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) :=
            ae_mono (Seminorm.restrict_endPeriod_le P.choice.cut) (hG_t i (0, 0) h00).1.symm
          have hw_nn : 0 ≤ mixedEndWeight X.δ b₀ b := by
            unfold mixedEndWeight; split_ifs <;> linarith [X.small.2.1.le]
          calc (∫⁻ y in endPeriod P.choice.cut,
                  ENNReal.ofReal ((X.tubeExpr b (P.choice.tube b)
                    (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) ^ 2))
              = ∫⁻ y in endPeriod P.choice.cut, ENNReal.ofReal ((G_t i (0, 0) y) ^ 2) :=
                lintegral_congr_ae (h00_ae.mono fun y hy => by dsimp only; rw [hy])
            _ ≤ ∫⁻ y in endPeriod P.choice.cut,
                  ENNReal.ofReal ((G_t i (0, 0) y) ^ 2 * Real.exp (2 * mixedEndWeight X.δ b₀ b * y 1)) := by
                refine setLIntegral_mono_ae
                  ((((hG_t i (0, 0) h00).2.2.mono_measure (Seminorm.restrict_endPeriod_le P.choice.cut)).aemeasurable.pow_const 2 |>.mul
                    (Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).aemeasurable).ennreal_ofReal)
                  (Eventually.of_forall fun y hy => ENNReal.ofReal_le_ofReal ?_)
                have hexp : 1 ≤ Real.exp (2 * mixedEndWeight X.δ b₀ b * y 1) :=
                  Real.one_le_exp (by nlinarith [P.choice.zero_le_cut, hy.2.2])
                nlinarith [sq_nonneg (G_t i (0, 0) y)]
            _ ≤ (Seminorm.jetQ (X.k - 1) (mixedEndWeight X.δ b₀ b) P.choice.cut G_t) ^ 2 := by
                rw [← Seminorm.floerTailJetPow_eq hG_t]
                exact (Finset.single_le_sum (fun _ _ => zero_le _) h00).trans
                  (Finset.single_le_sum
                    (f := fun p : Fin (P.choice.tube b).n => ∑ cd ∈ chartMultiIndices (X.k - 1),
                      ∫⁻ y in endPeriod P.choice.cut, ENNReal.ofReal ((G_t p cd y) ^ 2 *
                        Real.exp (2 * mixedEndWeight X.δ b₀ b * y 1)))
                    (fun _ _ => zero_le _) (Finset.mem_univ i))
            _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j) := hpow
        have hm_j : ∀ j : ℕ, AEMeasurable
            (fun y => ENNReal.ofReal ((X.tubeExpr b (P.choice.tube b)
              (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) ^ 2))
            (volume.restrict (endPeriod P.choice.cut)) := fun j => by
          obtain ⟨G_t, hG_t, _⟩ := htail_j j
          have h00 : (0, 0) ∈ chartMultiIndices (X.k - 1) := mem_multiIndices_res.2 (by omega)
          have h00_ae : G_t i (0, 0) =ᵐ[volume.restrict (endPeriod P.choice.cut)]
              (fun y => X.tubeExpr b (P.choice.tube b) (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) :=
            ae_mono (Seminorm.restrict_endPeriod_le P.choice.cut) (hG_t i (0, 0) h00).1.symm
          exact ((((hG_t i (0, 0) h00).2.2.mono_measure
            (Seminorm.restrict_endPeriod_le P.choice.cut)).congr h00_ae).aemeasurable.pow_const 2).ennreal_ofReal
        exact hae_of_l2_sum hm_j hbd_j
      have hall : ∀ᵐ y ∂(volume.restrict (endPeriod P.choice.cut)),
          ∀ i : Fin (P.choice.tube b).n,
            Tendsto (fun j => X.tubeExpr b (P.choice.tube b)
              (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y i) atTop (𝓝 0) := ae_all_iff.mpr hcoord
      have hmeas_ep : MeasurableSet (endPeriod P.choice.cut) :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
      filter_upwards [hall, ae_restrict_mem hmeas_ep] with y hy hyep
      have hvec : Tendsto (fun j => X.tubeExpr b (P.choice.tube b)
          (fun z => (ζ_N (φ j) - ζ) z (planeDir d)) y) atTop (𝓝 0) := tendsto_pi_nhds.mpr hy
      have hin : X.map.outward b y ∈ (P.choice.tube b).image (y 0 : FloerTime) :=
        P.choice.inTube b y hyep.2.2
      have hinv : ∀ v : T.E,
          mfderiv 𝓘(ℝ, Fin (P.choice.tube b).n → ℝ) X.target.I ((P.choice.tube b).exp (y 0 : FloerTime))
            ((P.choice.tube b).log (y 0 : FloerTime) (X.map.outward b y))
            (mfderiv X.target.I 𝓘(ℝ, Fin (P.choice.tube b).n → ℝ) ((P.choice.tube b).log (y 0 : FloerTime))
              (X.map.outward b y) v) = v := fun v =>
        mfderiv_tube_exp_log (P.choice.tube b) (y 0 : FloerTime) hin v
      have hsub0 : Tendsto (fun j => (ζ_N (φ j) - ζ) (reflectAt b y) (planeDir d)) atTop (𝓝 0) := by
        have hc := (mfderiv 𝓘(ℝ, Fin (P.choice.tube b).n → ℝ) X.target.I ((P.choice.tube b).exp (y 0 : FloerTime))
          ((P.choice.tube b).log (y 0 : FloerTime) (X.map.outward b y))).continuous
        have := (hc.tendsto 0).comp hvec
        simpa only [Function.comp_def, map_zero, FloerCylinderInput.tubeExpr, hinv] using this
      have := hsub0.add_const (ζ (reflectAt b y) (planeDir d))
      simpa only [zero_add] using this.congr fun j => by
        show (ζ_N (φ j) (reflectAt b y) (planeDir d) - ζ (reflectAt b y) (planeDir d)) +
          ζ (reflectAt b y) (planeDir d) = ζ_N (φ j) (reflectAt b y) (planeDir d)
        abel
    -- 3. Combine patches + ends on fundamental strip `0 ≤ y 0 < 1`, then extend by `planeDir 0`-periodicity
    have hstrip_ae : ∀ᵐ y ∂(volume.restrict {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1}),
        Tendsto (fun j => ζ_N (φ j) y (planeDir d)) atTop (𝓝 (ζ y (planeDir d))) := by
      have hp_all : ∀ᵐ y : PlaneCoord, ∀ p_idx : Fin P.choice.m,
          y ∈ (P.choice.patch p_idx).region →
            Tendsto (fun j => ζ_N (φ j) y (planeDir d)) atTop (𝓝 (ζ y (planeDir d))) :=
        ae_all_iff.mpr fun p_idx =>
          (ae_restrict_iff' (P.choice.patch p_idx).isOpen_region.measurableSet).mp (hpatch_ae p_idx)
      have hmeas_ep : MeasurableSet (endPeriod P.choice.cut) :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet)
      have he_true : ∀ᵐ y : PlaneCoord, y ∈ endPeriod P.choice.cut →
          Tendsto (fun j => ζ_N (φ j) y (planeDir d)) atTop (𝓝 (ζ y (planeDir d))) := by
        have h := (ae_restrict_iff' hmeas_ep).mp (hend_ae true)
        exact h.mono fun y hy hmem => hy hmem
      have he_false : ∀ᵐ y : PlaneCoord, reflectAt false y ∈ endPeriod P.choice.cut →
          Tendsto (fun j => ζ_N (φ j) y (planeDir d)) atTop (𝓝 (ζ y (planeDir d))) := by
        have h := (ae_restrict_iff' hmeas_ep).mp (hend_ae false)
        have hmp : MeasurePreserving (reflectAt false) volume volume := by
          let L_ref : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord :=
            { toFun := reflectAt false
              invFun := reflectAt false
              left_inv := reflectAt_invol_local false
              right_inv := reflectAt_invol_local false
              map_add' := fun x y => by ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
              map_smul' := fun c x => by ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
              norm_map' := fun y => by
                rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
                simp [reflectAt, planeDir]; ring_nf }
          exact L_ref.measurePreserving
        have h' := hmp.quasiMeasurePreserving.ae h
        exact h'.mono fun y hy hmem => by
          have h1 := hy hmem
          rw [reflectAt_invol_local] at h1
          exact h1
      have hmeas_st : MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1} :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet
      filter_upwards [ae_restrict_of_ae hp_all, ae_restrict_of_ae he_true,
        ae_restrict_of_ae he_false, ae_restrict_mem hmeas_st] with y hp ht hf hy
      by_cases hcut : |y 1| ≤ P.choice.cut
      · obtain ⟨p_idx, hp_mem⟩ := mem_iUnion.mp (P.choice.covers ⟨hy.1, hy.2.le, hcut⟩)
        exact hp p_idx hp_mem
      · rcases le_total 0 (y 1) with hy1 | hy1
        · exact ht ⟨hy.1, hy.2, by rw [abs_of_nonneg hy1] at hcut; linarith⟩
        · refine hf ⟨?_, ?_, ?_⟩
          · simpa [reflectAt, planeDir] using hy.1
          · simpa [reflectAt, planeDir] using hy.2
          · have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            rw [h1]; rw [abs_of_nonpos hy1] at hcut; linarith
    -- Extend from `0 ≤ y 0 < 1` to all of `PlaneCoord` using `planeDir 0`-periodicity
    have hper_ζ : ∀ n_z : ℤ, ∀ᵐ y : PlaneCoord, ζ (y + (n_z : ℝ) • planeDir 0) = ζ y := fun n_z => by
      have hnat : ∀ m_n : ℕ, ∀ᵐ y : PlaneCoord, ζ (y + (m_n : ℝ) • planeDir 0) = ζ y := by
        intro m_n; induction m_n with
        | zero => exact Eventually.of_forall fun y => by simp
        | succ m_n ih =>
          have hs := (measurePreserving_add_right volume ((m_n : ℝ) • planeDir 0)).quasiMeasurePreserving.ae hζ_mem.1
          filter_upwards [ih, hs] with y h1 h2
          rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, h2, h1]
      cases n_z with
      | ofNat m_n => simpa using hnat m_n
      | negSucc m_n =>
        have h := (measurePreserving_add_right volume ((Int.negSucc m_n : ℝ) • planeDir 0)).quasiMeasurePreserving.ae
          (hnat (m_n + 1))
        filter_upwards [h] with y hy
        have he : y + (Int.negSucc m_n : ℝ) • planeDir 0 + ((m_n + 1 : ℕ) : ℝ) • planeDir 0 = y := by
          rw [add_assoc, ← add_smul]
          have h0 : (Int.negSucc m_n : ℝ) + ((m_n + 1 : ℕ) : ℝ) = 0 := by
            simp [Int.cast_negSucc]; ring
          rw [h0, zero_smul, add_zero]
        rw [he] at hy; exact hy.symm
    have hper_ζN : ∀ j : ℕ, ∀ n_z : ℤ, ∀ᵐ y : PlaneCoord,
        ζ_N (φ j) (y + (n_z : ℝ) • planeDir 0) = ζ_N (φ j) y := fun j n_z => by
      have hmem := P.tgtReal.rep_mem _ _ (hζ_N_P (φ j))
      have hnat : ∀ m_n : ℕ, ∀ᵐ y : PlaneCoord, ζ_N (φ j) (y + (m_n : ℝ) • planeDir 0) = ζ_N (φ j) y := by
        intro m_n; induction m_n with
        | zero => exact Eventually.of_forall fun y => by simp
        | succ m_n ih =>
          have hs := (measurePreserving_add_right volume ((m_n : ℝ) • planeDir 0)).quasiMeasurePreserving.ae hmem.1
          filter_upwards [ih, hs] with y h1 h2
          rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, h2, h1]
      cases n_z with
      | ofNat m_n => simpa using hnat m_n
      | negSucc m_n =>
        have h := (measurePreserving_add_right volume ((Int.negSucc m_n : ℝ) • planeDir 0)).quasiMeasurePreserving.ae
          (hnat (m_n + 1))
        filter_upwards [h] with y hy
        have he : y + (Int.negSucc m_n : ℝ) • planeDir 0 + ((m_n + 1 : ℕ) : ℝ) • planeDir 0 = y := by
          rw [add_assoc, ← add_smul]
          have h0 : (Int.negSucc m_n : ℝ) + ((m_n + 1 : ℕ) : ℝ) = 0 := by
            simp [Int.cast_negSucc]; ring
          rw [h0, zero_smul, add_zero]
        rw [he] at hy; exact hy.symm
    have hmeas_st : MeasurableSet {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1} :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet
    have hst_all : ∀ n_z : ℤ, ∀ᵐ y : PlaneCoord,
        y + (n_z : ℝ) • planeDir 0 ∈ {z : PlaneCoord | 0 ≤ z 0 ∧ z 0 < 1} →
        Tendsto (fun j => ζ_N (φ j) (y + (n_z : ℝ) • planeDir 0) (planeDir d)) atTop
          (𝓝 (ζ (y + (n_z : ℝ) • planeDir 0) (planeDir d))) := fun n_z =>
      (measurePreserving_add_right volume ((n_z : ℝ) • planeDir 0)).quasiMeasurePreserving.ae
        ((ae_restrict_iff' hmeas_st).mp hstrip_ae)
    filter_upwards [ae_all_iff.mpr hst_all, ae_all_iff.mpr hper_ζ,
      ae_all_iff.mpr fun n_z => ae_all_iff.mpr fun j => hper_ζN j n_z] with y hy1 hy2 hy3
    let n_z : ℤ := -⌊y 0⌋
    have hmem : y + (n_z : ℝ) • planeDir 0 ∈ {z : PlaneCoord | 0 ≤ z 0 ∧ z 0 < 1} := by
      refine ⟨?_, ?_⟩
      · simp [planeDir, n_z]; linarith [Int.floor_le (y 0)]
      · simp [planeDir, n_z]; linarith [Int.lt_floor_add_one (y 0)]
    have hconv := hy1 n_z hmem
    rw [hy2 n_z] at hconv
    exact hconv.congr fun j => by rw [hy3 n_z j]
  -- Conclude `FloerWeakEquation Conn .trajectory ξ ζ` on every patch `Q`
  intro Q
  obtain ⟨R_Q, hR_Q⟩ := Q.isCompact_closure.isBounded.subset_closedBall (0 : PlaneCoord)
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (max R_Q 0)
  have hχ_Q : ∀ j ≥ J₀, ∀ y ∈ Q.region, ξ_N (φ j) y = ξ y := fun j hj y hy => by
    have h1 : |y 1| ≤ max R_Q 0 :=
      (FloerOperatorBound.RegularityTail.abs_coord_le y 1).trans
        ((mem_closedBall_zero_iff.mp (hR_Q (subset_closure hy))).trans (le_max_left _ _))
    have h2 : |(reflectAt b₀ y) 1| = |y 1| := by
      cases b₀
      · simp only [reflectAt, Bool.false_eq_true, ↓reduceIte, planeDir, PiLp.sub_apply,
          PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul, mul_one]
        rw [show y 1 - 2 * y 1 = -(y 1) by ring, abs_neg]
      · simp [reflectAt]
    have h3 : (reflectAt b₀ y) 1 ≤ (φ j : ℝ) := by
      have hj_le : (J₀ : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast (hj.trans (hφ_strict.id_le j))
      linarith [(abs_le.mp (h2.symm ▸ h1)).2]
    simp only [ξ_N, hχ_one (φ j) y h3, one_smul]
  have hjet_iff : ∀ j ≥ J₀, ∀ U V, Q.IsFirstJet ξ U V ↔ Q.IsFirstJet (ξ_N (φ j)) U V := by
    intro j hj U V
    have hv_eq : ∀ y ∈ Q.region, Q.vCoord (ξ_N (φ j)) y = Q.vCoord ξ y := fun y hy => by
      simp [FloerPatch.vCoord, hχ_Q j hj y hy]
    have hwc_iff : Q.WeakColumns (Q.vCoord ξ) V ↔ Q.WeakColumns (Q.vCoord (ξ_N (φ j))) V := by
      constructor <;> intro h d_dir i
      · exact weakDeriv_congr_both'
          (Eventually.mono (ae_restrict_mem Q.isOpen_region.measurableSet) fun y hy =>
            congrArg (fun v => Q.frame v i) (hv_eq y hy).symm)
          EventuallyEq.rfl (h d_dir i)
      · exact weakDeriv_congr_both'
          (Eventually.mono (ae_restrict_mem Q.isOpen_region.measurableSet) fun y hy =>
            congrArg (fun v => Q.frame v i) (hv_eq y hy))
          EventuallyEq.rfl (h d_dir i)
    exact and_congr Iff.rfl hwc_iff
  refine ⟨?_, fun U V hUV => ?_⟩
  · obtain ⟨U, V, hUV⟩ := (hweq_N (φ J₀) Q).1
    exact ⟨U, V, (hjet_iff J₀ le_rfl U V).mpr hUV⟩
  · have hform_j : ∀ j ≥ J₀, Q.DerivativeFormula Conn .trajectory (ξ_N (φ j)) (ζ_N (φ j)) U V :=
      fun j hj => (hweq_N (φ j) Q).2 U V ((hjet_iff j hj U V).mp hUV)
    have hall_j : ∀ᵐ y ∂(volume.restrict Q.region), ∀ j : ℕ, J₀ ≤ j → ∀ v : PlaneCoord,
        X.toCoords Q.base (X.liftMap y) (ζ_N (φ j) y v) =
          floerPrincipalValue Conn .trajectory Q.base (floerTS y) (Q.vCoord (ξ_N (φ j)) y)
            (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) V y) (floerTS v) :=
      ae_all_iff.mpr fun j =>
        if hj : J₀ ≤ j then (hform_j j hj).mono fun y hy _ => hy
        else Eventually.of_forall fun _ h => absurd h hj
    filter_upwards [hall_j, ae_restrict_of_ae (hζ_conv_dir 0), ae_restrict_of_ae (hζ_conv_dir 1),
      ae_restrict_mem Q.isOpen_region.measurableSet] with y hy h0 h1 hyreg v
    have hv_decomp : v = v 0 • planeDir 0 + v 1 • planeDir 1 := by
      ext i; fin_cases i <;> simp [planeDir]
    have hlim_v : Tendsto (fun j => ζ_N (φ j) y v) atTop (𝓝 (ζ y v)) := by
      have heq : ∀ j, ζ_N (φ j) y v =
          v 0 • ζ_N (φ j) y (planeDir 0) + v 1 • ζ_N (φ j) y (planeDir 1) := fun j => by
        conv_lhs => rw [hv_decomp]
        rw [map_add, _root_.map_smul, _root_.map_smul]
      have heq_lim : ζ y v = v 0 • ζ y (planeDir 0) + v 1 • ζ y (planeDir 1) := by
        conv_lhs => rw [hv_decomp]
        rw [map_add, _root_.map_smul, _root_.map_smul]
      simp_rw [heq, heq_lim]
      exact (h0.const_smul (v 0)).add (h1.const_smul (v 1))
    have hlim_to : Tendsto (fun j => X.toCoords Q.base (X.liftMap y) (ζ_N (φ j) y v))
        atTop (𝓝 (X.toCoords Q.base (X.liftMap y) (ζ y v))) :=
      ((mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I Q.base) (X.liftMap y)).continuous.tendsto _).comp hlim_v
    have hconst_lim : Tendsto (fun j => X.toCoords Q.base (X.liftMap y) (ζ_N (φ j) y v))
        atTop (𝓝 (floerPrincipalValue Conn .trajectory Q.base (floerTS y) (Q.vCoord ξ y)
          (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) V y) (floerTS v))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop J₀] with j hj
      rw [hy j hj v]
      simp [FloerPatch.vCoord, hχ_Q j hj y hyreg]
    refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) dist_nonneg)
    rw [zero_add]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_to (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hconst_lim (ε / 2) (half_pos hε)
    have h1 := hN₁ (max N₁ N₂) (le_max_left _ _)
    have h2 := hN₂ (max N₁ N₂) (le_max_right _ _)
    have htri := dist_triangle_left (X.toCoords Q.base (X.liftMap y) (ζ y v))
      (floerPrincipalValue Conn .trajectory Q.base (floerTS y) (Q.vCoord ξ y)
        (FloerColumns.atPoint (F := X) U y) (FloerColumns.atPoint (F := X) V y) (floerTS v))
      (X.toCoords Q.base (X.liftMap y) (ζ_N (φ (max N₁ N₂)) y v))
    linarith

end MixedWeakEq

/-! ### 2. Outer vanishing of the glued residual on `|y 1| > L / 2` -/

section OuterVanish

private theorem floerWeakEquation_zero_res {X : FloerCylinderInput} (C : FloerConnectionData X)
    (hU_all : ∀ P : FloerPatch X, ∃ U : FloerColumns X, P.WeakColumns P.uCoord U) :
    FloerWeakEquation C .trajectory (fun _ => (0 : X.target.E)) (fun _ => 0) := by
  intro P
  have hU_ex := hU_all P
  have hV0 : P.WeakColumns (P.vCoord (fun _ => 0)) (fun _ _ => 0) := fun d_dir i => by
    have heq : (fun y => P.frame (P.vCoord (fun _ => 0) y) i) = fun _ => 0 := by
      funext y; simp [FloerPatch.vCoord]
    rw [heq]
    simpa only [map_zero] using Seminorm.weakDeriv_zero P.region (planeDir d_dir)
  refine ⟨let ⟨U, hU⟩ := hU_ex; ⟨U, fun _ _ => 0, hU, hV0⟩, fun U V hUV => ?_⟩
  have hV_ae : ∀ d_dir : Fin 2, ∀ᵐ y ∂(volume.restrict P.region), V d_dir y = 0 := fun d_dir => by
    have hcoord : ∀ i : Fin P.dim, ∀ᵐ y ∂(volume.restrict P.region), P.frame (V d_dir y) i = 0 := fun i => by
      have h1 := hUV.2 d_dir i
      have h2 := hV0 d_dir i
      have heq : (fun y => P.frame (V d_dir y) i) =ᵐ[volume.restrict P.region] fun _ => 0 :=
        chartWeakDeriv.ae_unique P.isOpen_region h1 (by simpa only [map_zero] using h2)
      exact heq
    filter_upwards [ae_all_iff.mpr hcoord] with y hy
    exact P.frame.injective (funext fun i => by simpa only [map_zero] using hy i)
  filter_upwards [hV_ae 0, hV_ae 1] with y h0 h1 v
  have hVat : FloerColumns.atPoint (F := X) V y = 0 :=
    ContinuousLinearMap.ext fun w => by simp [FloerColumns.atPoint, h0, h1]
  have hsm : (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0 : X.target.E) = 0 :=
    ContinuousLinearMap.ext fun _ => by simp
  simp [FloerPatch.vCoord, hVat, floerPrincipalValue, floerPrincipalTensor, hsm, smul_zero, map_zero,
    cylinderProject]

/-- On the outer regions `|y 1| > L / 2`, the glued residual `μ₁ + μ₂ + ℓ₃ - η` vanishes a.e. -/
theorem glued_residual_ae_vanish_outer
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (hd : d.IsPregluing A L) (hL8 : 8 ≤ L)
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {R_L1 R_L2 : ℝ} (hL_stab : max (2 * R_L1 + 4) (2 * R_L2 + 4) ≤ L)
    {P₁ : MixedWeightPiece m₁ false A C₁} {P₂ : MixedWeightPiece m₂ true A C₂}
    {L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y}
    {e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)}
    (hStab : IsGluedStab d C₁ C₂ L₃ e)
    (Conn₁ : FloerConnectionData m₁.stage.includeData.1.raw)
    (Conn₂ : FloerConnectionData m₂.stage.includeData.1.raw)
    (Conn₃ : FloerConnectionData d.glued.stage.includeData.1.raw)
    {w₁ : P₁.W₀} {ξ₁ : FloerAlong m₁.stage.includeData.1.raw} {ζ₁ : FloerForms m₁.stage.includeData.1.raw}
    (hξ₁ : P₁.srcRel w₁ ξ₁) (hζ₁ : P₁.tgtRel (P₁.D w₁) ζ₁)
    {w₂ : P₂.W₀} {ξ₂ : FloerAlong m₂.stage.includeData.1.raw} {ζ₂ : FloerForms m₂.stage.includeData.1.raw}
    (hξ₂ : P₂.srcRel w₂ ξ₂) (hζ₂ : P₂.tgtRel (P₂.D w₂) ζ₂)
    {a₁ : Aux C₁.n} {ℓ₁ : FloerForms m₁.stage.includeData.1.raw}
    (hℓ₁ : m₁.tgt.rel (C₁.L a₁) ℓ₁) (hℓ₁_supp : ∀ y : PlaneCoord, R_L1 ≤ |y 1| → ℓ₁ y = 0)
    {a₂ : Aux C₂.n} {ℓ₂ : FloerForms m₂.stage.includeData.1.raw}
    (hℓ₂ : m₂.tgt.rel (C₂.L a₂) ℓ₂) (hℓ₂_supp : ∀ y : PlaneCoord, R_L2 ≤ |y 1| → ℓ₂ y = 0)
    {μ₁ μ₂ ℓ₃ η : FloerForms d.glued.stage.includeData.1.raw}
    (hμ₁ : FloerWeakEquation Conn₃ .trajectory (glueW1Rep d A L ξ₁) μ₁)
    (hμ₂ : FloerWeakEquation Conn₃ .trajectory (glueW2Rep d A L ξ₂) μ₂)
    (hgw₁_loc : d.glued.stage.includeData.1.raw.IsLocalSobolev k (glueW1Rep d A L ξ₁))
    (hgw₂_loc : d.glued.stage.includeData.1.raw.IsLocalSobolev k (glueW2Rep d A L ξ₂))
    (hℓ₃_ae : AEEqOnPlane ℓ₃
      (fun y => HAdd.hAdd (α := PlaneCoord →L[ℝ] T.E) (β := PlaneCoord →L[ℝ] T.E) (γ := PlaneCoord →L[ℝ] T.E)
        (floerCut (y 1) • ℓ₁ (y + d.shift))
        (floerCut (-(y 1)) • ℓ₂ (y - d.shift))))
    {η₁ : FloerForms m₁.stage.includeData.1.raw} {η₂ : FloerForms m₂.stage.includeData.1.raw}
    (hη₁_ae : AEEqOnPlane (ζ₁ + ℓ₁) η₁) (hη₂_ae : AEEqOnPlane (ζ₂ + ℓ₂) η₂)
    (hη₁_hi : ∀ᵐ z : PlaneCoord, 1 ≤ z 1 + L → η₁ z = η (z + !₂[0, L]))
    (hη₂_lo : ∀ᵐ z : PlaneCoord, z 1 - L ≤ -1 → η₂ z = η (z - !₂[0, L])) :
    ∀ᵐ y : PlaneCoord, L / 2 < |y 1| → μ₁ y + μ₂ y + ℓ₃ y - η y = 0 := by
  have hweq₁ : FloerWeakEquation Conn₁ .trajectory ξ₁ ζ₁ :=
    mixedPiece_weakEquation P₁ Conn₁ hξ₁ hζ₁
  have hweq₂ : FloerWeakEquation Conn₂ .trajectory ξ₂ ζ₂ :=
    mixedPiece_weakEquation P₂ Conn₂ hξ₂ hζ₂
  have hξ₁_loc := (P₁.srcReal.rep_mem w₁ ξ₁ hξ₁).2.1
  have hξ₂_loc := (P₂.srcReal.rep_mem w₂ ξ₂ hξ₂).2.1
  -- Right outer end: `y 1 > L / 2`
  have hpos_step : ∀ n : ℕ, ∀ᵐ y : PlaneCoord, L / 2 + 1 / ((n : ℝ) + 1) < y 1 →
      μ₁ y = ζ₁ (y - !₂[0, L]) ∧ μ₂ y = 0 := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let ψ : ℝ → ℝ := fun s => Real.smoothTransition ((s - (L / 2 + ε / 2)) / (ε / 2))
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (ε / 2))
    have hψ_zero : ∀ s : ℝ, s ≤ L / 2 + ε / 2 → ψ s = 0 := fun s hs =>
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hψ_one : ∀ s : ℝ, L / 2 + ε ≤ s → ψ s = 1 := fun s hs =>
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
    have hψ_supp : tsupport ψ ⊆ {s : ℝ | 1 < s} := by
      have hsub : Function.support ψ ⊆ Set.Ici (L / 2 + ε / 2) := fun s hs => by
        by_contra h; exact hs (hψ_zero s (le_of_not_ge h))
      exact (closure_minimal hsub isClosed_Ici).trans fun s hs => by
        change 1 < s; have : L / 2 + ε / 2 ≤ s := hs; linarith
    have hψ_deriv0 : ∀ s : ℝ, L / 2 + ε < s → deriv ψ s = 0 := fun s hs => by
      have hev : ψ =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun x hx => hψ_one x hx.le
      rw [hev.deriv_eq, deriv_const]
    have hgw1_eq : (fun y => ψ (y 1) • glueW1Rep d A L ξ₁ y) =
        fun y => ψ (y 1) • ξ₁ (y - !₂[0, L]) := by
      funext y
      by_cases h1 : 1 ≤ y 1
      · simp [glueW1Rep, h1]
      · rw [hψ_zero (y 1) (by linarith), zero_smul, zero_smul]
    have hgw2_eq : (fun y => ψ (y 1) • glueW2Rep d A L ξ₂ y) = fun _ => 0 := by
      funext y
      by_cases h1 : L / 2 ≤ y 1
      · by_cases h2 : y 1 ≤ -1
        · linarith
        · simp [glueW2Rep, h2, h1]
      · rw [hψ_zero (y 1) (by linarith), zero_smul]
    -- Apply `floerWeakEquation_shiftCutoff` to `(d.glued, glueW1Rep, μ₁)` and `(m₁, ξ₁, ζ₁)`
    have h3_1 := floerWeakEquation_shiftCutoff (x_a := d.glued.stage.includeData.1)
      (x_b := d.glued.stage.includeData.1) rfl Conn₃ Conn₃ 0 hψ_cd isOpen_univ (subset_univ _)
      (fun s _ => ⟨by simp, by simp, fun t => by simp⟩) hgw₁_loc le_rfl hμ₁
    have h1_3 := floerWeakEquation_shiftCutoff (x_a := m₁.stage.includeData.1)
      (x_b := d.glued.stage.includeData.1) rfl Conn₁ Conn₃ L hψ_cd
      (isOpen_lt continuous_const continuous_id) hψ_supp
      (fun s hs => by
        have hs0 : 0 ≤ s := by change 1 < s at hs; linarith
        have hs1 : 1 ≤ s := le_of_lt hs
        exact ⟨heq_of_eq (hd.2.2.2.1 s hs0).1, heq_of_eq (hd.2.2.2.1 s hs0).2,
          fun t => heq_of_eq (hd.2.2.2.2.2.1 t s hs1)⟩)
      hξ₁_loc le_rfl hweq₁
    have hae1 : AEEqOnPlane
        (fun y => ψ (y 1) • μ₁ (y - !₂[0, 0]) + commForm d.glued.stage.includeData.1.raw ψ
          (fun y => glueW1Rep d A L ξ₁ (y - !₂[0, 0])) y)
        (fun y => HAdd.hAdd (α := PlaneCoord →L[ℝ] T.E) (β := PlaneCoord →L[ℝ] T.E) (γ := PlaneCoord →L[ℝ] T.E)
          (ψ (y 1) • ζ₁ (y - !₂[0, L]))
          (commForm d.glued.stage.includeData.1.raw ψ
            (fun y => (ξ₁ (y - !₂[0, L]) : T.E)) y)) := by
      refine floerWeakEquation_unique_ae' Conn₃ ?_ h3_1 h1_3
      exact Eventually.of_forall fun y => by
        have h0 : y - !₂[0, (0 : ℝ)] = y := by ext i; fin_cases i <;> simp
        dsimp only; rw [h0]; exact congrFun hgw1_eq y
    -- Same for `μ₂ = 0`
    have h3_2 := floerWeakEquation_shiftCutoff (x_a := d.glued.stage.includeData.1)
      (x_b := d.glued.stage.includeData.1) rfl Conn₃ Conn₃ 0 hψ_cd isOpen_univ (subset_univ _)
      (fun s _ => ⟨by simp, by simp, fun t => by simp⟩) hgw₂_loc le_rfl hμ₂
    have hae2 : AEEqOnPlane
        (fun y => ψ (y 1) • μ₂ (y - !₂[0, 0]) + commForm d.glued.stage.includeData.1.raw ψ
          (fun y => glueW2Rep d A L ξ₂ (y - !₂[0, 0])) y)
        (fun _ => 0) := by
      refine floerWeakEquation_unique_ae' Conn₃ ?_ h3_2
        (floerWeakEquation_zero_res Conn₃ fun P => let ⟨U, _, hU, _⟩ := (hμ₁ P).1; ⟨U, hU⟩)
      exact Eventually.of_forall fun y => by
        have h0 : y - !₂[0, (0 : ℝ)] = y := by ext i; fin_cases i <;> simp
        dsimp only; rw [h0]; exact congrFun hgw2_eq y
    filter_upwards [hae1, hae2] with y h1 h2 hy
    have h0 : y - !₂[0, (0 : ℝ)] = y := by ext i; fin_cases i <;> simp
    have hψ1 : ψ (y 1) = 1 := hψ_one (y 1) hy.le
    have hd0 : deriv ψ (y 1) = 0 := hψ_deriv0 (y 1) hy
    have hcomm0 : ∀ ξs : FloerAlong d.glued.stage.includeData.1.raw,
        commForm d.glued.stage.includeData.1.raw ψ ξs y = 0 := fun ξs => by
      ext v; simp [commForm, hd0]
    rw [h0, hψ1, one_smul, one_smul, hcomm0, hcomm0, add_zero, add_zero] at h1
    rw [h0, hψ1, one_smul, hcomm0, add_zero] at h2
    exact ⟨h1, h2⟩
  -- Left outer end: `y 1 < -L / 2`
  have hneg_step : ∀ n : ℕ, ∀ᵐ y : PlaneCoord, y 1 < -L / 2 - 1 / ((n : ℝ) + 1) →
      μ₁ y = 0 ∧ μ₂ y = ζ₂ (y + !₂[0, L]) := by
    intro n
    let ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let ψ : ℝ → ℝ := fun s => Real.smoothTransition (((-L / 2 - ε / 2) - s) / (ε / 2))
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (ε / 2))
    have hψ_zero : ∀ s : ℝ, -L / 2 - ε / 2 ≤ s → ψ s = 0 := fun s hs =>
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hψ_one : ∀ s : ℝ, s ≤ -L / 2 - ε → ψ s = 1 := fun s hs =>
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
    have hψ_supp : tsupport ψ ⊆ {s : ℝ | s < -1} := by
      have hsub : Function.support ψ ⊆ Set.Iic (-L / 2 - ε / 2) := fun s hs => by
        by_contra h; exact hs (hψ_zero s (le_of_not_ge h))
      exact (closure_minimal hsub isClosed_Iic).trans fun s hs => by
        change s < -1; have : s ≤ -L / 2 - ε / 2 := hs; linarith
    have hψ_deriv0 : ∀ s : ℝ, s < -L / 2 - ε → deriv ψ s = 0 := fun s hs => by
      have hev : ψ =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs) fun x hx => hψ_one x hx.le
      rw [hev.deriv_eq, deriv_const]
    have hgw1_eq : (fun y => ψ (y 1) • glueW1Rep d A L ξ₁ y) = fun _ => 0 := by
      funext y
      by_cases h1 : y 1 ≤ -L / 2
      · by_cases h2 : 1 ≤ y 1
        · linarith
        · simp [glueW1Rep, h2, h1]
      · rw [hψ_zero (y 1) (by linarith), zero_smul]
    have hgw2_eq : (fun y => ψ (y 1) • glueW2Rep d A L ξ₂ y) =
        fun y => ψ (y 1) • ξ₂ (y - !₂[0, -L]) := by
      funext y
      have hsub : y - !₂[0, -L] = y + !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      rw [hsub]
      by_cases h1 : y 1 ≤ -1
      · simp [glueW2Rep, h1]
      · rw [hψ_zero (y 1) (by linarith), zero_smul, zero_smul]
    have h3_1 := floerWeakEquation_shiftCutoff (x_a := d.glued.stage.includeData.1)
      (x_b := d.glued.stage.includeData.1) rfl Conn₃ Conn₃ 0 hψ_cd isOpen_univ (subset_univ _)
      (fun s _ => ⟨by simp, by simp, fun t => by simp⟩) hgw₁_loc le_rfl hμ₁
    have hae1 : AEEqOnPlane
        (fun y => ψ (y 1) • μ₁ (y - !₂[0, 0]) + commForm d.glued.stage.includeData.1.raw ψ
          (fun y => glueW1Rep d A L ξ₁ (y - !₂[0, 0])) y)
        (fun _ => 0) := by
      refine floerWeakEquation_unique_ae' Conn₃ ?_ h3_1
        (floerWeakEquation_zero_res Conn₃ fun P => let ⟨U, _, hU, _⟩ := (hμ₁ P).1; ⟨U, hU⟩)
      exact Eventually.of_forall fun y => by
        have h0 : y - !₂[0, (0 : ℝ)] = y := by ext i; fin_cases i <;> simp
        dsimp only; rw [h0]; exact congrFun hgw1_eq y
    have h3_2 := floerWeakEquation_shiftCutoff (x_a := d.glued.stage.includeData.1)
      (x_b := d.glued.stage.includeData.1) rfl Conn₃ Conn₃ 0 hψ_cd isOpen_univ (subset_univ _)
      (fun s _ => ⟨by simp, by simp, fun t => by simp⟩) hgw₂_loc le_rfl hμ₂
    have h2_3 := floerWeakEquation_shiftCutoff (x_a := m₂.stage.includeData.1)
      (x_b := d.glued.stage.includeData.1) rfl Conn₂ Conn₃ (-L) hψ_cd
      (isOpen_lt continuous_id continuous_const) hψ_supp
      (fun s hs => by
        have hs0 : s ≤ 0 := by change s < -1 at hs; linarith
        have hs1 : s ≤ -1 := le_of_lt hs
        simpa [sub_neg_eq_add] using
          (⟨heq_of_eq (hd.2.2.2.2.1 s hs0).1, heq_of_eq (hd.2.2.2.2.1 s hs0).2,
            fun t => heq_of_eq (hd.2.2.2.2.2.2.1 t s hs1)⟩ :
            HEq (d.glued.stage.path.H s) (m₂.stage.path.H (s + L)) ∧
            HEq (d.glued.stage.path.J s) (m₂.stage.path.J (s + L)) ∧
            ∀ t, HEq (d.glued.stage.map.u (t, s)) (m₂.stage.map.u (t, s + L))))
      hξ₂_loc le_rfl hweq₂
    have hae2 : AEEqOnPlane
        (fun y => ψ (y 1) • μ₂ (y - !₂[0, 0]) + commForm d.glued.stage.includeData.1.raw ψ
          (fun y => glueW2Rep d A L ξ₂ (y - !₂[0, 0])) y)
        (fun y => HAdd.hAdd (α := PlaneCoord →L[ℝ] T.E) (β := PlaneCoord →L[ℝ] T.E) (γ := PlaneCoord →L[ℝ] T.E)
          (ψ (y 1) • ζ₂ (y - !₂[0, -L]))
          (commForm d.glued.stage.includeData.1.raw ψ
            (fun y => (ξ₂ (y - !₂[0, -L]) : T.E)) y)) := by
      refine floerWeakEquation_unique_ae' Conn₃ ?_ h3_2 h2_3
      exact Eventually.of_forall fun y => by
        have h0 : y - !₂[0, (0 : ℝ)] = y := by ext i; fin_cases i <;> simp
        dsimp only; rw [h0]; exact congrFun hgw2_eq y
    filter_upwards [hae1, hae2] with y h1 h2 hy
    have h0 : y - !₂[0, (0 : ℝ)] = y := by ext i; fin_cases i <;> simp
    have hsub : y - !₂[0, -L] = y + !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
    have hψ1 : ψ (y 1) = 1 := hψ_one (y 1) hy.le
    have hd0 : deriv ψ (y 1) = 0 := hψ_deriv0 (y 1) hy
    have hcomm0 : ∀ ξs : FloerAlong d.glued.stage.includeData.1.raw,
        commForm d.glued.stage.includeData.1.raw ψ ξs y = 0 := fun ξs => by
      ext v; simp [commForm, hd0]
    rw [h0, hψ1, one_smul, hcomm0, add_zero] at h1
    rw [h0, hsub, hψ1, one_smul, one_smul, hcomm0, hcomm0, add_zero, add_zero] at h2
    exact ⟨h1, h2⟩
  -- Shift `hη₁_ae`, `hη₂_ae`, `hη₁_hi`, `hη₂_lo` to glued coordinates
  have hη₁_ae_s : ∀ᵐ y : PlaneCoord, ζ₁ (y - !₂[0, L]) + ℓ₁ (y - !₂[0, L]) = η₁ (y - !₂[0, L]) :=
    (measurePreserving_add_right volume (!₂[0, -L])).quasiMeasurePreserving.ae hη₁_ae |>.mono fun y hy => by
      have h : y + !₂[0, -L] = y - !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      simpa [h] using hy
  have hη₂_ae_s : ∀ᵐ y : PlaneCoord, ζ₂ (y + !₂[0, L]) + ℓ₂ (y + !₂[0, L]) = η₂ (y + !₂[0, L]) :=
    (measurePreserving_add_right volume (!₂[0, L])).quasiMeasurePreserving.ae hη₂_ae
  have hη₁_hi_s : ∀ᵐ y : PlaneCoord, 1 ≤ y 1 → η₁ (y - !₂[0, L]) = η y :=
    (measurePreserving_add_right volume (!₂[0, -L])).quasiMeasurePreserving.ae hη₁_hi |>.mono fun y hy hy1 => by
      have h : y + !₂[0, -L] = y - !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      have h1 : (y + !₂[0, -L]) 1 + L = y 1 := by simp [sub_eq_add_neg]
      have h2 : y + !₂[0, -L] + !₂[0, L] = y := by ext i; fin_cases i <;> simp
      rw [h1, h2] at hy; rw [← h]; exact hy hy1
  have hη₂_lo_s : ∀ᵐ y : PlaneCoord, y 1 ≤ -1 → η₂ (y + !₂[0, L]) = η y :=
    (measurePreserving_add_right volume (!₂[0, L])).quasiMeasurePreserving.ae hη₂_lo |>.mono fun y hy hy1 => by
      have h1 : (y + !₂[0, L]) 1 - L = y 1 := by simp
      have h2 : y + !₂[0, L] - !₂[0, L] = y := by ext i; fin_cases i <;> simp
      rw [h1, h2] at hy; exact hy hy1
  filter_upwards [ae_all_iff.mpr hpos_step, ae_all_iff.mpr hneg_step, hℓ₃_ae,
    hη₁_ae_s, hη₂_ae_s, hη₁_hi_s, hη₂_lo_s] with y hpos hneg hℓ₃ h1ae h2ae h1hi h2lo hy
  have hshift1 : y + d.shift = y - !₂[0, L] := by rw [hd.1]; ext i; fin_cases i <;> simp [sub_eq_add_neg]
  have hshift2 : y - d.shift = y + !₂[0, L] := by rw [hd.1]; ext i; fin_cases i <;> simp [sub_eq_add_neg]
  rw [hshift1, hshift2] at hℓ₃
  rcases lt_abs.mp hy with hy_pos | hy_neg
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy_pos)
    obtain ⟨hμ1, hμ2⟩ := hpos n (by linarith)
    have hfc1 : floerCut (y 1) = 1 := by
      unfold floerCut; exact Real.smoothTransition.one_of_one_le (by linarith)
    have hℓ2_0 : ℓ₂ (y + !₂[0, L]) = 0 := hℓ₂_supp _ (by
      have h1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
      rw [h1, abs_of_nonneg (by linarith)]; linarith [le_max_right (2 * R_L1 + 4) (2 * R_L2 + 4)])
    rw [hμ1, hμ2, hℓ₃, hfc1, one_smul, hℓ2_0, smul_zero, add_zero, add_zero,
      h1ae, h1hi (by linarith), sub_self]
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -L / 2 - y 1 by linarith)
    obtain ⟨hμ1, hμ2⟩ := hneg n (by linarith)
    have hfc2 : floerCut (-(y 1)) = 1 := by
      unfold floerCut; exact Real.smoothTransition.one_of_one_le (by linarith)
    have hℓ1_0 : ℓ₁ (y - !₂[0, L]) = 0 := hℓ₁_supp _ (by
      have h1 : (y - !₂[0, L]) 1 = y 1 - L := rfl
      rw [h1, abs_of_nonpos (by linarith)]; linarith [le_max_left (2 * R_L1 + 4) (2 * R_L2 + 4)])
    rw [hμ1, hμ2, hℓ₃, hfc2, one_smul, hℓ1_0, smul_zero, zero_add, zero_add,
      h2ae, h2lo (by linarith), sub_self]

end OuterVanish

/-! ### 3. Neck-strip residual representation in `Φ_neck` form -/

section NeckFormula

/-- On the open neck strip `S_neck = {y | |y 1| < L / 2 + 1}`, the glued residual tube expression
`gluingNeckTubeExpr d A r_rep` equals a.e. the sum of the two commutator + coefficient-difference
terms matching `exists_neckBox_error_bound`. -/
theorem glued_residual_neck_formula
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (A : FloerTube q) (L : ℝ)
    (hd : d.IsPregluing A L) (hL8 : 8 ≤ L)
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {R_L1 R_L2 : ℝ} (hL_stab : max (2 * R_L1 + 4) (2 * R_L2 + 4) ≤ L)
    {P₁ : MixedWeightPiece m₁ false A C₁} {P₂ : MixedWeightPiece m₂ true A C₂}
    {ρ : ℝ}
    {Φ_neck : ℝ × (Fin (A.n + (A.n + A.n)) → ℝ) →
      (Fin (A.n + (A.n + A.n)) → ℝ) →L[ℝ] (Fin A.n → ℝ)}
    (s0 : ℝ)
    (hΦ_spec : ∀ {p_x q_x : FloerEnd T} {k_x : ℕ} {δ_x : ℝ}
      (m_x : FloerModelledDatum T p_x q_x k_x δ_x)
      (C : FloerConnectionData m_x.stage.includeData.1.raw)
      (ξ : FloerAlong m_x.stage.includeData.1.raw)
      (η : FloerForms m_x.stage.includeData.1.raw),
      FloerWeakEquation C .trajectory ξ η →
      ∀ (S : Set PlaneCoord), IsOpen S →
      (∀ y ∈ S, m_x.stage.includeData.1.raw.map.u ((y 0 : FloerTime), y 1) ∈
        A.image (y 0 : FloerTime)) →
      (∀ y ∈ S, ‖A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y)‖ ≤ ρ) →
      (∀ y ∈ S, m_x.stage.includeData.1.raw.path.J (y 1) = m₁.stage.includeData.1.raw.path.J s0) →
      (∀ y ∈ S, m_x.stage.includeData.1.raw.path.H (y 1) = m₁.stage.includeData.1.raw.path.H s0) →
      ∀ (ξ' : FloerAlong m_x.stage.includeData.1.raw),
        (∀ᵐ y ∂(volume.restrict S), ξ' y = ξ y) →
        m_x.stage.includeData.1.raw.IsLocalSobolev m_x.stage.includeData.1.raw.k ξ' →
      ∀ (G : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ),
        (∀ i, ∀ ab ∈ chartMultiIndices m_x.stage.includeData.1.raw.k,
          chartWeakDerivMulti S ab
            (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
              (A.log (y 0 : FloerTime))
              (m_x.stage.includeData.1.raw.liftMap y) (ξ' y) i) (G i ab)) →
        ContDiffOn ℝ 2 (fun y : PlaneCoord =>
          A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y)) S →
        ∀ᵐ y ∂(volume.restrict S),
          (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ)
            (A.log (y 0 : FloerTime))
            (m_x.stage.includeData.1.raw.liftMap y) (η y (planeDir 1)) : Fin A.n → ℝ) =
          Φ_neck
            (y 0, Fin.append
              (A.log (y 0 : FloerTime) (m_x.stage.includeData.1.raw.liftMap y))
              (Fin.append
                (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
                  (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 0))
                (fderiv ℝ (fun z => A.log (z 0 : FloerTime)
                  (m_x.stage.includeData.1.raw.liftMap z)) y (planeDir 1))))
            (Fin.append (fun i => G i (0, 0) y)
              (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y))))
    (Conn₁ : FloerConnectionData m₁.stage.includeData.1.raw)
    (Conn₂ : FloerConnectionData m₂.stage.includeData.1.raw)
    (Conn₃ : FloerConnectionData d.glued.stage.includeData.1.raw)
    -- Tube containment, `≤ ρ`, constant `(J, H)`, and `C²` on `S_neck = {|y 1| < L / 2 + 1}`
    (hIn1 : ∀ y : PlaneCoord, |y 1| < L / 2 + 1 →
      m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
      ‖A.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1 - L))‖ ≤ ρ)
    (hIn2 : ∀ y : PlaneCoord, |y 1| < L / 2 + 1 →
      m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
      ‖A.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ ≤ ρ)
    (hIn3 : ∀ y : PlaneCoord, |y 1| < L / 2 + 1 →
      d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime) ∧
      ‖A.log (y 0 : FloerTime) (d.glued.stage.map.u ((y 0 : FloerTime), y 1))‖ ≤ ρ)
    (hJH1 : ∀ s : ℝ, s < -L / 2 + 1 →
      m₁.stage.path.J s = m₁.stage.path.J s0 ∧ m₁.stage.path.H s = m₁.stage.path.H s0)
    (hJH2 : ∀ s : ℝ, L / 2 - 1 < s →
      m₂.stage.path.J s = m₁.stage.path.J s0 ∧ m₂.stage.path.H s = m₁.stage.path.H s0)
    (hJH3 : ∀ s : ℝ, |s| < L / 2 + 1 →
      d.glued.stage.path.J s = m₁.stage.path.J s0 ∧ d.glued.stage.path.H s = m₁.stage.path.H s0)
    (hCD1 : ContDiffOn ℝ 2 (fun y : PlaneCoord =>
      A.log (y 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap y))
      {y : PlaneCoord | |y 1 + L| < L / 2 + 1})
    (hCD2 : ContDiffOn ℝ 2 (fun y : PlaneCoord =>
      A.log (y 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap y))
      {y : PlaneCoord | |y 1 - L| < L / 2 + 1})
    (hCD3 : ContDiffOn ℝ 2 (fun y : PlaneCoord =>
      A.log (y 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap y))
      {y : PlaneCoord | |y 1| < L / 2 + 1})
    {w₁ : P₁.W₀} {ξ₁ : FloerAlong m₁.stage.includeData.1.raw} {ζ₁ : FloerForms m₁.stage.includeData.1.raw}
    (hξ₁ : P₁.srcRel w₁ ξ₁) (hζ₁ : P₁.tgtRel (P₁.D w₁) ζ₁)
    {w₂ : P₂.W₀} {ξ₂ : FloerAlong m₂.stage.includeData.1.raw} {ζ₂ : FloerForms m₂.stage.includeData.1.raw}
    (hξ₂ : P₂.srcRel w₂ ξ₂) (hζ₂ : P₂.tgtRel (P₂.D w₂) ζ₂)
    {a₁ : Aux C₁.n} {ℓ₁ : FloerForms m₁.stage.includeData.1.raw}
    (hℓ₁_supp : ∀ y : PlaneCoord, R_L1 ≤ |y 1| → ℓ₁ y = 0)
    {a₂ : Aux C₂.n} {ℓ₂ : FloerForms m₂.stage.includeData.1.raw}
    (hℓ₂_supp : ∀ y : PlaneCoord, R_L2 ≤ |y 1| → ℓ₂ y = 0)
    {μ₁ μ₂ ℓ₃ η : FloerForms d.glued.stage.includeData.1.raw}
    (hμ₁ : FloerWeakEquation Conn₃ .trajectory (glueW1Rep d A L ξ₁) μ₁)
    (hμ₂ : FloerWeakEquation Conn₃ .trajectory (glueW2Rep d A L ξ₂) μ₂)
    (hgw₁_loc : d.glued.stage.includeData.1.raw.IsLocalSobolev k (glueW1Rep d A L ξ₁))
    (hgw₂_loc : d.glued.stage.includeData.1.raw.IsLocalSobolev k (glueW2Rep d A L ξ₂))
    (hℓ₃_ae : AEEqOnPlane ℓ₃
      (fun y => HAdd.hAdd (α := PlaneCoord →L[ℝ] T.E) (β := PlaneCoord →L[ℝ] T.E) (γ := PlaneCoord →L[ℝ] T.E)
        (floerCut (y 1) • ℓ₁ (y + d.shift))
        (floerCut (-(y 1)) • ℓ₂ (y - d.shift))))
    {η₁ : FloerForms m₁.stage.includeData.1.raw} {η₂ : FloerForms m₂.stage.includeData.1.raw}
    (hη₁_ae : AEEqOnPlane (ζ₁ + ℓ₁) η₁) (hη₂_ae : AEEqOnPlane (ζ₂ + ℓ₂) η₂)
    (hη₁_lo : ∀ᵐ z : PlaneCoord, z 1 + L ≤ -1 → η₁ z = 0)
    (hη₁_hi : ∀ᵐ z : PlaneCoord, 1 ≤ z 1 + L → η₁ z = η (z + !₂[0, L]))
    (hη₁_mid : ∀ᵐ z : PlaneCoord, |z 1 + L| ≤ 1 →
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (floerPoint m₁.stage.map z)
        (η₁ z (planeDir 1)) =
      floerStep (z 1 + L) • gluingNeckTubeExpr d A η (z + !₂[0, L]))
    (hη₂_hi : ∀ᵐ z : PlaneCoord, 1 ≤ z 1 - L → η₂ z = 0)
    (hη₂_lo : ∀ᵐ z : PlaneCoord, z 1 - L ≤ -1 → η₂ z = η (z - !₂[0, L]))
    (hη₂_mid : ∀ᵐ z : PlaneCoord, |z 1 - L| ≤ 1 →
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (floerPoint m₂.stage.map z)
        (η₂ z (planeDir 1)) =
      (1 - floerStep (z 1 - L)) • gluingNeckTubeExpr d A η (z - !₂[0, L]))
    -- Weak jets of `f₁(y) = A.log-deriv (ξ₁ (y - L))` and `f₂(y) = A.log-deriv (ξ₂ (y + L))` on `S_neck`
    {G₁ G₂ : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG₁ : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti {y : PlaneCoord | |y 1| < L / 2 + 1} ab
        (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) i)
        (G₁ i ab))
    (hG₂ : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti {y : PlaneCoord | |y 1| < L / 2 + 1} ab
        (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) i)
        (G₂ i ab)) :
    let S_neck : Set PlaneCoord := {y : PlaneCoord | |y 1| < L / 2 + 1}
    let u_g : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
      Fin.append (A.log (y 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap y))
        (Fin.append
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) y (planeDir 0))
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (d.glued.stage.includeData.1.raw.liftMap z)) y (planeDir 1)))
    let u_1 : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
      Fin.append (A.log (y 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])))
        (Fin.append
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) (y - !₂[0, L]) (planeDir 0))
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₁.stage.includeData.1.raw.liftMap z)) (y - !₂[0, L]) (planeDir 1)))
    let u_2 : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
      Fin.append (A.log (y 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])))
        (Fin.append
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) (y + !₂[0, L]) (planeDir 0))
          (fderiv ℝ (fun z => A.log (z 0 : FloerTime) (m₂.stage.includeData.1.raw.liftMap z)) (y + !₂[0, L]) (planeDir 1)))
    let J₁ : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
      Fin.append (fun i => G₁ i (0, 0) y)
        (Fin.append (fun i => G₁ i (1, 0) y) (fun i => G₁ i (0, 1) y))
    let J₂ : PlaneCoord → Fin (A.n + (A.n + A.n)) → ℝ := fun y =>
      Fin.append (fun i => G₂ i (0, 0) y)
        (Fin.append (fun i => G₂ i (1, 0) y) (fun i => G₂ i (0, 1) y))
    ∀ᵐ y ∂(volume.restrict S_neck),
      gluingNeckTubeExpr d A (fun z => μ₁ z + μ₂ z + ℓ₃ z - η z) y =
        (Φ_neck (y 0, u_g y)
          (Fin.append (fun _ => 0) (Fin.append (fun _ => 0) (fun i => deriv (gam1 L) (y 1) * G₁ i (0, 0) y))) +
        (Φ_neck (y 0, u_g y) - Φ_neck (y 0, 0)) (fun p => gam1 L (y 1) * J₁ y p) -
        (Φ_neck (y 0, u_1 y) - Φ_neck (y 0, 0)) (fun p => gam1 L (y 1) * J₁ y p)) +
        (Φ_neck (y 0, u_g y)
          (Fin.append (fun _ => 0) (Fin.append (fun _ => 0) (fun i => deriv (gam2 L) (y 1) * G₂ i (0, 0) y))) +
        (Φ_neck (y 0, u_g y) - Φ_neck (y 0, 0)) (fun p => gam2 L (y 1) * J₂ y p) -
        (Φ_neck (y 0, u_2 y) - Φ_neck (y 0, 0)) (fun p => gam2 L (y 1) * J₂ y p)) := by
  intro S_neck u_g u_1 u_2 J₁ J₂
  have hSo : IsOpen S_neck :=
    isOpen_lt ((EuclideanSpace.proj (1 : Fin 2)).continuous.abs) continuous_const
  have hS1_o : IsOpen {y : PlaneCoord | |y 1 + L| < L / 2 + 1} :=
    isOpen_lt (((EuclideanSpace.proj (1 : Fin 2)).continuous.add continuous_const).abs) continuous_const
  have hS2_o : IsOpen {y : PlaneCoord | |y 1 - L| < L / 2 + 1} :=
    isOpen_lt (((EuclideanSpace.proj (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const
  have hLpos : 0 < L := by linarith
  -- 1. Tube expression of `glueW1Rep` and `glueW2Rep` on `S_neck`
  have hgw1_tube : ∀ y ∈ S_neck,
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (d.glued.stage.includeData.1.raw.liftMap y) (glueW1Rep d A L ξ₁ y) =
      gam1 L (y 1) • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) := by
    intro y hy
    have h0 : ((y - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
    have hsub : y + !₂[0, -L] = y - !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
    unfold glueW1Rep
    by_cases h1 : 1 ≤ y 1
    · rw [if_pos h1, gam1_one_of_le hLpos (by linarith), one_smul]
      have hu : d.glued.stage.includeData.1.raw.liftMap y =
          m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L]) := by
        show d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₁.stage.map.u (((y - !₂[0, L]) 0 : FloerTime), (y - !₂[0, L]) 1)
        rw [h0]; exact hd.2.2.2.2.2.1 _ _ h1
      rw [hu]
    · by_cases h2 : y 1 ≤ -L / 2
      · rw [if_neg h1, if_pos h2, map_zero, gam1_zero_of_le hLpos h2, zero_smul]
      · rw [if_neg h1, if_neg h2]
        unfold tubeTransport
        rw [_root_.map_smul]
        congr 1
        have hstep := mfderiv_tube_log_exp A (y 0 : FloerTime) (hIn3 y hy).1
          (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
            (m₁.stage.includeData.1.raw.liftMap (y + !₂[0, -L])) (ξ₁ (y + !₂[0, -L])))
        rw [hsub] at hstep ⊢
        exact hstep
  have hgw2_tube : ∀ y ∈ S_neck,
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (d.glued.stage.includeData.1.raw.liftMap y) (glueW2Rep d A L ξ₂ y) =
      gam2 L (y 1) • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) := by
    intro y hy
    have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
    unfold glueW2Rep
    by_cases h1 : y 1 ≤ -1
    · rw [if_pos h1, gam2_one_of_le hLpos (by linarith), one_smul]
      have hu : d.glued.stage.includeData.1.raw.liftMap y =
          m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L]) := by
        show d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1)
        rw [h0]; exact hd.2.2.2.2.2.2.1 _ _ h1
      rw [hu]
    · by_cases h2 : L / 2 ≤ y 1
      · rw [if_neg h1, if_pos h2, map_zero, gam2_zero_of_le hLpos h2, zero_smul]
      · rw [if_neg h1, if_neg h2]
        unfold tubeTransport
        rw [_root_.map_smul]
        congr 1
        exact mfderiv_tube_log_exp A (y 0 : FloerTime) (hIn3 y hy).1
          (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
            (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])))
  -- 2. Apply `hΦ_spec` to `(d.glued, glueW1Rep, μ₁)` and `(d.glued, glueW2Rep, μ₂)` on `S_neck`
  have hG1_mul : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti S_neck ab
        (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (d.glued.stage.includeData.1.raw.liftMap y) (glueW1Rep d A L ξ₁ y) i)
        (axisMulJet (gam1 L) (G₁ i) ab) := fun i ab hab => by
    have h1 := axisMulJet_weak hSo (gam1_contDiff L) (fun cd hcd => hG₁ i cd hcd)
      (mem_multiIndices_res.1 hab)
    have hae : (fun y => gam1 L (y 1) * mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) i) =ᵐ[volume.restrict S_neck]
        fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (d.glued.stage.includeData.1.raw.liftMap y) (glueW1Rep d A L ξ₁ y) i := by
      filter_upwards [ae_restrict_mem hSo.measurableSet] with y hy
      exact (congrFun (hgw1_tube y hy) i).symm
    have hwc : ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ),
        chartWeakDerivWord S_neck w
          (fun y => gam1 L (y 1) * mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
            (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])) (ξ₁ (y - !₂[0, L])) i) g →
        chartWeakDerivWord S_neck w
          (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
            (d.glued.stage.includeData.1.raw.liftMap y) (glueW1Rep d A L ξ₁ y) i) g := fun w => by
      induction w with
      | nil => intro g hg; exact hae.symm.trans hg
      | cons v w ih => intro g ⟨m, hm, hd'⟩; exact ⟨m, ih m hm, hd'⟩
    exact hwc _ _ h1
  have hG2_mul : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti S_neck ab
        (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (d.glued.stage.includeData.1.raw.liftMap y) (glueW2Rep d A L ξ₂ y) i)
        (axisMulJet (gam2 L) (G₂ i) ab) := fun i ab hab => by
    have h1 := axisMulJet_weak hSo (gam2_contDiff L) (fun cd hcd => hG₂ i cd hcd)
      (mem_multiIndices_res.1 hab)
    have hae : (fun y => gam2 L (y 1) * mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) i) =ᵐ[volume.restrict S_neck]
        fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (d.glued.stage.includeData.1.raw.liftMap y) (glueW2Rep d A L ξ₂ y) i := by
      filter_upwards [ae_restrict_mem hSo.measurableSet] with y hy
      exact (congrFun (hgw2_tube y hy) i).symm
    have hwc : ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ),
        chartWeakDerivWord S_neck w
          (fun y => gam2 L (y 1) * mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
            (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])) (ξ₂ (y + !₂[0, L])) i) g →
        chartWeakDerivWord S_neck w
          (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
            (d.glued.stage.includeData.1.raw.liftMap y) (glueW2Rep d A L ξ₂ y) i) g := fun w => by
      induction w with
      | nil => intro g hg; exact hae.symm.trans hg
      | cons v w ih => intro g ⟨m, hm, hd'⟩; exact ⟨m, ih m hm, hd'⟩
    exact hwc _ _ h1
  have hμ1_ae := hΦ_spec d.glued Conn₃ (glueW1Rep d A L ξ₁) μ₁ hμ₁ S_neck hSo
    (fun y hy => (hIn3 y hy).1) (fun y hy => (hIn3 y hy).2)
    (fun y hy => (hJH3 (y 1) hy).1) (fun y hy => (hJH3 (y 1) hy).2)
    (glueW1Rep d A L ξ₁) (Eventually.of_forall fun _ => rfl) hgw₁_loc
    (fun i => axisMulJet (gam1 L) (G₁ i)) hG1_mul hCD3
  have hμ2_ae := hΦ_spec d.glued Conn₃ (glueW2Rep d A L ξ₂) μ₂ hμ₂ S_neck hSo
    (fun y hy => (hIn3 y hy).1) (fun y hy => (hIn3 y hy).2)
    (fun y hy => (hJH3 (y 1) hy).1) (fun y hy => (hJH3 (y 1) hy).2)
    (glueW2Rep d A L ξ₂) (Eventually.of_forall fun _ => rfl) hgw₂_loc
    (fun i => axisMulJet (gam2 L) (G₂ i)) hG2_mul hCD3
  -- 3. Apply `hΦ_spec` to `(m₁, ξ₁, ζ₁)` on `{y | |y 1 + L| < L / 2 + 1}` and translate by `!₂[0, -L]`
  have hweq₁ : FloerWeakEquation Conn₁ .trajectory ξ₁ ζ₁ :=
    mixedPiece_weakEquation P₁ Conn₁ hξ₁ hζ₁
  have hweq₂ : FloerWeakEquation Conn₂ .trajectory ξ₂ ζ₂ :=
    mixedPiece_weakEquation P₂ Conn₂ hξ₂ hζ₂
  have hG1_tr : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti {y : PlaneCoord | |y 1 + L| < L / 2 + 1} ab
        (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (m₁.stage.includeData.1.raw.liftMap y) (ξ₁ y) i)
        (fun y => G₁ i ab (y + !₂[0, L])) := fun i ab hab => by
    have htr := chartWeakDerivMulti_translate hS1_o !₂[0, L] ab (by
      have hsub : (fun y => y + !₂[0, L]) '' {y : PlaneCoord | |y 1 + L| < L / 2 + 1} = S_neck := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; simpa [S_neck] using hz
        · intro hy; refine ⟨y - !₂[0, L], ?_, sub_add_cancel _ _⟩
          change |(y - !₂[0, L]) 1 + L| < L / 2 + 1; simpa [S_neck] using hy
      rw [hsub]; exact hG₁ i ab hab)
    have heq : (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log ((y + !₂[0, L]) 0 : FloerTime))
        (m₁.stage.includeData.1.raw.liftMap (y + !₂[0, L] - !₂[0, L])) (ξ₁ (y + !₂[0, L] - !₂[0, L])) i) =
        fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (m₁.stage.includeData.1.raw.liftMap y) (ξ₁ y) i := by
      funext y
      have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
      rw [h0, add_sub_cancel_right]
    rwa [heq] at htr
  have hζ1_raw := hΦ_spec m₁ Conn₁ ξ₁ ζ₁ hweq₁ {y : PlaneCoord | |y 1 + L| < L / 2 + 1} hS1_o
    (fun y hy => by
      have hy' : y + !₂[0, L] ∈ S_neck := by simpa [S_neck] using hy
      have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
      have h1 : (y + !₂[0, L]) 1 - L = y 1 := by simp
      simpa [h0, h1] using (hIn1 (y + !₂[0, L]) hy').1)
    (fun y hy => by
      have hy' : y + !₂[0, L] ∈ S_neck := by simpa [S_neck] using hy
      have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
      have h1 : (y + !₂[0, L]) 1 - L = y 1 := by simp
      simpa [FloerCylinderInput.liftMap, h0, h1] using (hIn1 (y + !₂[0, L]) hy').2)
    (fun y hy => (hJH1 (y 1) (by linarith [(abs_lt.mp (show |y 1 + L| < L / 2 + 1 from hy)).2])).1)
    (fun y hy => (hJH1 (y 1) (by linarith [(abs_lt.mp (show |y 1 + L| < L / 2 + 1 from hy)).2])).2)
    ξ₁ (Eventually.of_forall fun _ => rfl) (P₁.srcReal.rep_mem w₁ ξ₁ hξ₁).2.1
    (fun i ab y => G₁ i ab (y + !₂[0, L])) hG1_tr hCD1
  have hζ1_ae : ∀ᵐ y ∂(volume.restrict S_neck),
      (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])) (ζ₁ (y - !₂[0, L]) (planeDir 1)) : Fin A.n → ℝ) =
      Φ_neck (y 0, u_1 y) (J₁ y) := by
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + !₂[0, -L])
        (volume.restrict S_neck) (volume.restrict {y : PlaneCoord | |y 1 + L| < L / 2 + 1}) := by
      have hpre : (fun y : PlaneCoord => y + !₂[0, -L]) ⁻¹' {y : PlaneCoord | |y 1 + L| < L / 2 + 1} = S_neck := by
        ext y; simp only [Set.mem_preimage, Set.mem_setOf_eq, S_neck]
        have h1 : (y + !₂[0, -L]) 1 + L = y 1 := by simp [sub_eq_add_neg]
        rw [h1]
      have h := (measurePreserving_add_right volume !₂[0, -L]).restrict_preimage_emb
        (Homeomorph.addRight !₂[0, -L]).measurableEmbedding {y : PlaneCoord | |y 1 + L| < L / 2 + 1}
      rwa [hpre] at h
    filter_upwards [hmp.quasiMeasurePreserving.ae hζ1_raw] with y hy
    have hsub : y + !₂[0, -L] = y - !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
    have h0 : ((y - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
    have h0r : (y - !₂[0, L]) 0 = y 0 := by simp
    have hadd : y - !₂[0, L] + !₂[0, L] = y := sub_add_cancel _ _
    rw [hsub, h0, h0r, hadd] at hy
    exact hy
  -- 4. Apply `hΦ_spec` to `(m₂, ξ₂, ζ₂)` on `{y | |y 1 - L| < L / 2 + 1}` and translate by `!₂[0, L]`
  have hG2_tr : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti {y : PlaneCoord | |y 1 - L| < L / 2 + 1} ab
        (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (m₂.stage.includeData.1.raw.liftMap y) (ξ₂ y) i)
        (fun y => G₂ i ab (y - !₂[0, L])) := fun i ab hab => by
    have htr := chartWeakDerivMulti_translate hS2_o !₂[0, -L] ab (by
      have hsub : (fun y => y + !₂[0, -L]) '' {y : PlaneCoord | |y 1 - L| < L / 2 + 1} = S_neck := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩
          change |(z + !₂[0, -L]) 1| < L / 2 + 1
          have h1 : (z + !₂[0, -L]) 1 = z 1 - L := by simp [sub_eq_add_neg]
          rw [h1]; exact hz
        · intro hy; refine ⟨y + !₂[0, L], ?_, by ext i; fin_cases i <;> simp⟩
          change |(y + !₂[0, L]) 1 - L| < L / 2 + 1; simpa [S_neck] using hy
      rw [hsub]; exact hG₂ i ab hab)
    have hsub : ∀ y : PlaneCoord, y + !₂[0, -L] = y - !₂[0, L] := fun y => by
      ext i; fin_cases i <;> simp [sub_eq_add_neg]
    have heq : (fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log ((y + !₂[0, -L]) 0 : FloerTime))
        (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, -L] + !₂[0, L])) (ξ₂ (y + !₂[0, -L] + !₂[0, L])) i) =
        fun y => mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
          (m₂.stage.includeData.1.raw.liftMap y) (ξ₂ y) i := by
      funext y
      have h0 : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
      rw [h0, hsub, sub_add_cancel]
    rw [heq] at htr
    simpa only [hsub] using htr
  have hζ2_raw := hΦ_spec m₂ Conn₂ ξ₂ ζ₂ hweq₂ {y : PlaneCoord | |y 1 - L| < L / 2 + 1} hS2_o
    (fun y hy => by
      have hy' : y - !₂[0, L] ∈ S_neck := by
        change |(y - !₂[0, L]) 1| < L / 2 + 1; simpa using hy
      have h0 : ((y - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
      have h1 : (y - !₂[0, L]) 1 + L = y 1 := by simp
      simpa [h0, h1] using (hIn2 (y - !₂[0, L]) hy').1)
    (fun y hy => by
      have hy' : y - !₂[0, L] ∈ S_neck := by
        change |(y - !₂[0, L]) 1| < L / 2 + 1; simpa using hy
      have h0 : ((y - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
      have h1 : (y - !₂[0, L]) 1 + L = y 1 := by simp
      simpa [FloerCylinderInput.liftMap, h0, h1] using (hIn2 (y - !₂[0, L]) hy').2)
    (fun y hy => (hJH2 (y 1) (by linarith [(abs_lt.mp (show |y 1 - L| < L / 2 + 1 from hy)).1])).1)
    (fun y hy => (hJH2 (y 1) (by linarith [(abs_lt.mp (show |y 1 - L| < L / 2 + 1 from hy)).1])).2)
    ξ₂ (Eventually.of_forall fun _ => rfl) (P₂.srcReal.rep_mem w₂ ξ₂ hξ₂).2.1
    (fun i ab y => G₂ i ab (y - !₂[0, L])) hG2_tr hCD2
  have hζ2_ae : ∀ᵐ y ∂(volume.restrict S_neck),
      (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])) (ζ₂ (y + !₂[0, L]) (planeDir 1)) : Fin A.n → ℝ) =
      Φ_neck (y 0, u_2 y) (J₂ y) := by
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + !₂[0, L])
        (volume.restrict S_neck) (volume.restrict {y : PlaneCoord | |y 1 - L| < L / 2 + 1}) := by
      have hpre : (fun y : PlaneCoord => y + !₂[0, L]) ⁻¹' {y : PlaneCoord | |y 1 - L| < L / 2 + 1} = S_neck := by
        ext y; simp only [Set.mem_preimage, Set.mem_setOf_eq, S_neck]
        have h1 : (y + !₂[0, L]) 1 - L = y 1 := by simp
        rw [h1]
      have h := (measurePreserving_add_right volume !₂[0, L]).restrict_preimage_emb
        (Homeomorph.addRight !₂[0, L]).measurableEmbedding {y : PlaneCoord | |y 1 - L| < L / 2 + 1}
      rwa [hpre] at h
    filter_upwards [hmp.quasiMeasurePreserving.ae hζ2_raw] with y hy
    have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
    have h0r : (y + !₂[0, L]) 0 = y 0 := by simp
    have hsub : y + !₂[0, L] - !₂[0, L] = y := add_sub_cancel_right _ _
    rw [h0, h0r, hsub] at hy
    exact hy
  -- 5. Combine `μ₁`, `μ₂`, `ℓ₃ = 0`, and `η = ζ₁(· - L) + ζ₂(· + L)` on `S_neck`
  have hη₁_ae_s : ∀ᵐ y : PlaneCoord, ζ₁ (y - !₂[0, L]) + ℓ₁ (y - !₂[0, L]) = η₁ (y - !₂[0, L]) :=
    (measurePreserving_add_right volume (!₂[0, -L])).quasiMeasurePreserving.ae hη₁_ae |>.mono fun y hy => by
      have h : y + !₂[0, -L] = y - !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      simpa [h] using hy
  have hη₂_ae_s : ∀ᵐ y : PlaneCoord, ζ₂ (y + !₂[0, L]) + ℓ₂ (y + !₂[0, L]) = η₂ (y + !₂[0, L]) :=
    (measurePreserving_add_right volume (!₂[0, L])).quasiMeasurePreserving.ae hη₂_ae
  have hη₁_lo_s : ∀ᵐ y : PlaneCoord, y 1 ≤ -1 → η₁ (y - !₂[0, L]) = 0 :=
    (measurePreserving_add_right volume (!₂[0, -L])).quasiMeasurePreserving.ae hη₁_lo |>.mono fun y hy hy1 => by
      have h : y + !₂[0, -L] = y - !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      have h1 : (y + !₂[0, -L]) 1 + L = y 1 := by simp [sub_eq_add_neg]
      rw [h1] at hy; rw [← h]; exact hy hy1
  have hη₁_hi_s : ∀ᵐ y : PlaneCoord, 1 ≤ y 1 → η₁ (y - !₂[0, L]) = η y :=
    (measurePreserving_add_right volume (!₂[0, -L])).quasiMeasurePreserving.ae hη₁_hi |>.mono fun y hy hy1 => by
      have h : y + !₂[0, -L] = y - !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      have h1 : (y + !₂[0, -L]) 1 + L = y 1 := by simp [sub_eq_add_neg]
      have h2 : y + !₂[0, -L] + !₂[0, L] = y := by ext i; fin_cases i <;> simp
      rw [h1, h2] at hy; rw [← h]; exact hy hy1
  have hη₁_mid_s : ∀ᵐ y : PlaneCoord, |y 1| ≤ 1 →
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L])) (η₁ (y - !₂[0, L]) (planeDir 1)) =
      floerStep (y 1) • gluingNeckTubeExpr d A η y :=
    (measurePreserving_add_right volume (!₂[0, -L])).quasiMeasurePreserving.ae hη₁_mid |>.mono fun y hy hy1 => by
      have h : y + !₂[0, -L] = y - !₂[0, L] := by ext i; fin_cases i <;> simp [sub_eq_add_neg]
      have h0 : ((y + !₂[0, -L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
      have h1 : (y + !₂[0, -L]) 1 + L = y 1 := by simp [sub_eq_add_neg]
      have h2 : y + !₂[0, -L] + !₂[0, L] = y := by ext i; fin_cases i <;> simp
      rw [h0, h1, h2] at hy; rw [← h]; exact hy hy1
  have hη₂_hi_s : ∀ᵐ y : PlaneCoord, 1 ≤ y 1 → η₂ (y + !₂[0, L]) = 0 :=
    (measurePreserving_add_right volume (!₂[0, L])).quasiMeasurePreserving.ae hη₂_hi |>.mono fun y hy hy1 => by
      have h1 : (y + !₂[0, L]) 1 - L = y 1 := by simp
      rw [h1] at hy; exact hy hy1
  have hη₂_lo_s : ∀ᵐ y : PlaneCoord, y 1 ≤ -1 → η₂ (y + !₂[0, L]) = η y :=
    (measurePreserving_add_right volume (!₂[0, L])).quasiMeasurePreserving.ae hη₂_lo |>.mono fun y hy hy1 => by
      have h1 : (y + !₂[0, L]) 1 - L = y 1 := by simp
      have h2 : y + !₂[0, L] - !₂[0, L] = y := by ext i; fin_cases i <;> simp
      rw [h1, h2] at hy; exact hy hy1
  have hη₂_mid_s : ∀ᵐ y : PlaneCoord, |y 1| ≤ 1 →
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L])) (η₂ (y + !₂[0, L]) (planeDir 1)) =
      (1 - floerStep (y 1)) • gluingNeckTubeExpr d A η y :=
    (measurePreserving_add_right volume (!₂[0, L])).quasiMeasurePreserving.ae hη₂_mid |>.mono fun y hy hy1 => by
      have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
      have h1 : (y + !₂[0, L]) 1 - L = y 1 := by simp
      have h2 : y + !₂[0, L] - !₂[0, L] = y := by ext i; fin_cases i <;> simp
      rw [h0, h1, h2] at hy; exact hy hy1
  -- Product rule for `axisMulJet`: `jet(γ · G) = γ • J + (0, 0, γ' • G(0,0))`
  have hax_jet : ∀ (γ : ℝ → ℝ) (G : Fin A.n → ℕ × ℕ → PlaneCoord → ℝ) (y : PlaneCoord),
      Fin.append (fun i => axisMulJet γ (G i) (0, 0) y)
        (Fin.append (fun i => axisMulJet γ (G i) (1, 0) y) (fun i => axisMulJet γ (G i) (0, 1) y)) =
      (fun p => γ (y 1) * Fin.append (fun i => G i (0, 0) y)
        (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y)) p) +
      Fin.append (fun _ => 0) (Fin.append (fun _ => 0) (fun i => deriv γ (y 1) * G i (0, 0) y)) := by
    intro γ G y; ext p
    induction p using Fin.addCases with
    | left i =>
      simp only [Pi.add_apply, Fin.append_left, axisMulJet, Nat.zero_add, Finset.sum_range_one,
        Nat.choose_self, Nat.cast_one, Nat.sub_self, iteratedDeriv_zero, one_mul, add_zero]
    | right q =>
      induction q using Fin.addCases with
      | left i =>
        simp only [Pi.add_apply, Fin.append_right, Fin.append_left, axisMulJet, Nat.zero_add,
          Finset.sum_range_one, Nat.choose_self, Nat.cast_one, Nat.sub_self, iteratedDeriv_zero,
          one_mul, add_zero]
      | right i =>
        simp only [Pi.add_apply, Fin.append_right, axisMulJet, Finset.sum_range_succ,
          Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
          Nat.sub_zero, Nat.sub_self, iteratedDeriv_zero, iteratedDeriv_one, one_mul]
        ring
  filter_upwards [hμ1_ae, hμ2_ae, hζ1_ae, hζ2_ae, ae_restrict_of_ae hℓ₃_ae,
    ae_restrict_of_ae hη₁_ae_s, ae_restrict_of_ae hη₂_ae_s,
    ae_restrict_of_ae hη₁_lo_s, ae_restrict_of_ae hη₁_hi_s, ae_restrict_of_ae hη₁_mid_s,
    ae_restrict_of_ae hη₂_hi_s, ae_restrict_of_ae hη₂_lo_s, ae_restrict_of_ae hη₂_mid_s,
    ae_restrict_mem hSo.measurableSet] with y hμ1 hμ2 hζ1 hζ2 hℓ3 h1ae h2ae h1lo h1hi h1mid h2hi h2lo h2mid hy
  have habs_y := abs_lt.mp (show |y 1| < L / 2 + 1 from hy)
  -- `ℓ₁ (y - L) = 0`, `ℓ₂ (y + L) = 0`, `ℓ₃ y = 0`
  have hℓ1_0 : ℓ₁ (y - !₂[0, L]) = 0 := hℓ₁_supp _ (by
    have h1 : (y - !₂[0, L]) 1 = y 1 - L := rfl
    rw [h1, abs_of_nonpos (by linarith)]; linarith [le_max_left (2 * R_L1 + 4) (2 * R_L2 + 4)])
  have hℓ2_0 : ℓ₂ (y + !₂[0, L]) = 0 := hℓ₂_supp _ (by
    have h1 : (y + !₂[0, L]) 1 = y 1 + L := rfl
    rw [h1, abs_of_nonneg (by linarith)]; linarith [le_max_right (2 * R_L1 + 4) (2 * R_L2 + 4)])
  have hℓ3_0 : ℓ₃ y = 0 := by
    have hshift1 : y + d.shift = y - !₂[0, L] := by rw [hd.1]; ext i; fin_cases i <;> simp [sub_eq_add_neg]
    have hshift2 : y - d.shift = y + !₂[0, L] := by rw [hd.1]; ext i; fin_cases i <;> simp [sub_eq_add_neg]
    rw [hℓ3, hshift1, hshift2, hℓ1_0, hℓ2_0, smul_zero, smul_zero, add_zero]
  rw [hℓ1_0, add_zero] at h1ae
  rw [hℓ2_0, add_zero] at h2ae
  -- `gluingNeckTubeExpr d A η y = gam1 L (y 1) • Φ_neck (y 0, u_1 y) (J₁ y) + gam2 L (y 1) • Φ_neck (y 0, u_2 y) (J₂ y)`
  have hη_eq : gluingNeckTubeExpr d A η y =
      gam1 L (y 1) • Φ_neck (y 0, u_1 y) (J₁ y) +
      gam2 L (y 1) • Φ_neck (y 0, u_2 y) (J₂ y) := by
    rw [← hζ1, ← hζ2, h1ae, h2ae]
    by_cases h1 : 1 ≤ y 1
    · rw [h1hi h1, h2hi h1, gam1_one_of_le hLpos (by linarith), one_smul]
      simp only [ContinuousLinearMap.zero_apply, map_zero, smul_zero, add_zero]
      unfold gluingNeckTubeExpr
      have hu : m₁.stage.includeData.1.raw.liftMap (y - !₂[0, L]) = floerPoint d.glued.stage.map y := by
        show m₁.stage.map.u (((y - !₂[0, L]) 0 : FloerTime), (y - !₂[0, L]) 1) =
          d.glued.stage.map.u ((y 0 : FloerTime), y 1)
        have h0 : ((y - !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
        rw [h0]; exact (hd.2.2.2.2.2.1 _ _ h1).symm
      rw [hu]; rfl
    · by_cases h2 : y 1 ≤ -1
      · rw [h1lo h2, h2lo h2, gam2_one_of_le hLpos (by linarith), one_smul]
        simp only [ContinuousLinearMap.zero_apply, map_zero, smul_zero, zero_add]
        unfold gluingNeckTubeExpr
        have hu : m₂.stage.includeData.1.raw.liftMap (y + !₂[0, L]) = floerPoint d.glued.stage.map y := by
          show m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1) =
            d.glued.stage.map.u ((y 0 : FloerTime), y 1)
          have h0 : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by congr 1; simp
          rw [h0]; exact (hd.2.2.2.2.2.2.1 _ _ h2).symm
        rw [hu]; rfl
      · have habs1 : |y 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        rw [gam1_one_of_le hLpos (by linarith), gam2_one_of_le hLpos (by linarith),
          one_smul, one_smul, h1mid habs1, h2mid habs1, ← add_smul, add_sub_cancel, one_smul]
  -- Expand `gluingNeckTubeExpr d A (μ₁ + μ₂ + ℓ₃ - η) y`
  have hlhs : gluingNeckTubeExpr d A (fun z => μ₁ z + μ₂ z + ℓ₃ z - η z) y =
      Φ_neck (y 0, u_g y) (Fin.append (fun i => axisMulJet (gam1 L) (G₁ i) (0, 0) y)
        (Fin.append (fun i => axisMulJet (gam1 L) (G₁ i) (1, 0) y) (fun i => axisMulJet (gam1 L) (G₁ i) (0, 1) y))) +
      Φ_neck (y 0, u_g y) (Fin.append (fun i => axisMulJet (gam2 L) (G₂ i) (0, 0) y)
        (Fin.append (fun i => axisMulJet (gam2 L) (G₂ i) (1, 0) y) (fun i => axisMulJet (gam2 L) (G₂ i) (0, 1) y))) -
      gluingNeckTubeExpr d A η y := by
    unfold gluingNeckTubeExpr
    simp only [hℓ3_0, add_zero]
    change (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime)) (floerPoint d.glued.stage.map y))
      (μ₁ y (planeDir 1) + μ₂ y (planeDir 1) - η y (planeDir 1)) = _
    rw [map_sub, map_add]
    change (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (d.glued.stage.includeData.1.raw.liftMap y)) (μ₁ y (planeDir 1)) +
      (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (y 0 : FloerTime))
        (d.glued.stage.includeData.1.raw.liftMap y)) (μ₂ y (planeDir 1)) - _ = _
    rw [hμ1, hμ2]; rfl
  rw [hlhs, hη_eq, hax_jet (gam1 L) G₁ y, hax_jet (gam2 L) G₂ y, map_add, map_add]
  have hsmul1 : Φ_neck (y 0, u_1 y) (fun p => gam1 L (y 1) * J₁ y p) =
      gam1 L (y 1) • Φ_neck (y 0, u_1 y) (J₁ y) := by
    change Φ_neck (y 0, u_1 y) (gam1 L (y 1) • J₁ y) = _
    exact map_smul _ _ _
  have hsmul2 : Φ_neck (y 0, u_2 y) (fun p => gam2 L (y 1) * J₂ y p) =
      gam2 L (y 1) • Φ_neck (y 0, u_2 y) (J₂ y) := by
    change Φ_neck (y 0, u_2 y) (gam2 L (y 1) • J₂ y) = _
    exact map_smul _ _ _
  rw [← hsmul1, ← hsmul2]
  simp only [ContinuousLinearMap.sub_apply]
  abel

end NeckFormula

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
