import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.GluingError
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear.TailEst
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic

/-!
# Jet, cutoff-derivative, and real-shifted unit-box helpers for `GluingApprox`

Provides five compact, reusable analytic building blocks for `GluingApprox.lean`:
1. `exists_uniform_stab_support`: uniform compact support radius `R_L` for a
   `FloerCompactStabilization`.
2. `exists_gam_iteratedDeriv_bound`: `O(1)` derivative bounds for `gam1 L`, `gam2 L` and
   `O(1 / L)` derivative bounds for `deriv (gam1 L)`, `deriv (gam2 L)` for all `L ≥ 4`.
3. `chartSobolevENorm_mul_axis_le`: `W^{m,2}(U)` bound for multiplying by a smooth `s`-dependent
   function `a (y 1)` via `axisMulJet_weak`.
4. `oneJet_isFloerTail_and_norm_le`: 1-jet `IsFloerTail (k - 1) δ c_cut` and `√3`-norm bound
   for any `IsFloerTail k δ c_cut` function (`k ≥ 1`).
5. Real-shifted unit-box bounds (`unitBox_enorm_le_exp_real`,
   `unitBox_sum_le_floerTailNorm_zero_real_add`, `unitBox_sum_le_floerTailNorm_zero_real_sub`)
   and `refShift 1` invariance of `U0_u` and `V0_u`.
-/

noncomputable section

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
  (axisMulJet axisMulJet_weak weakDeriv_congr_both' refShift refShift_zero refShift_one
    refShift_invol refShiftIso refShift_measurePreserving refShift_measurableEmbedding)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

/-! ### 1. Uniform compact support for `FloerCompactStabilization` -/

section UniformStabSupport

theorem exists_uniform_stab_support {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (C : FloerCompactStabilization m) :
    ∃ R_L : ℝ, 0 < R_L ∧ ∀ a : Aux C.n,
      ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
        m.tgt.rel (C.L a) η ∧ ∀ y : PlaneCoord, R_L ≤ |y 1| → η y = 0 := by
  have hbasis : ∀ i : Fin C.n, ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      m.tgt.rel (C.L (Pi.single i 1)) η ∧ ∃ R : ℝ, ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 :=
    fun i => C.away (Pi.single i 1)
  choose ηb hηb_rel Rb hRb using hbasis
  let R_L : ℝ := (∑ i : Fin C.n, max (Rb i) 0) + 1
  have hR_pos : 0 < R_L := by
    have : 0 ≤ ∑ i : Fin C.n, max (Rb i) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    dsimp only [R_L]; linarith
  refine ⟨R_L, hR_pos, fun a => ?_⟩
  refine ⟨∑ i : Fin C.n, a i • ηb i, ?_, fun y hy => ?_⟩
  · have ha : a = ∑ i : Fin C.n, a i • (Pi.single i 1 : Aux C.n) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hL : C.L a = ∑ i : Fin C.n, a i • C.L (Pi.single i 1) := by
      conv_lhs => rw [ha]
      simp only [map_sum, _root_.map_smul]
    rw [hL]
    have hfin : ∀ s : Finset (Fin C.n),
        m.tgt.rel (∑ i ∈ s, a i • C.L (Pi.single i 1)) (∑ i ∈ s, a i • ηb i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        have h0 := m.tgt.isRealization.rel_smul 0 (0 : m.Y) (fun _ => 0)
        -- Build zero rep from `C.away 0`
        obtain ⟨η₀, hη₀, _⟩ := C.away 0
        rw [map_zero] at hη₀
        have hz := m.tgt.isRealization.rel_smul 0 (0 : m.Y) η₀ hη₀
        simpa only [zero_smul] using hz
      | insert hi ih =>
        rename_i j s
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact m.tgt.isRealization.rel_add _ _ _ _
          (m.tgt.isRealization.rel_smul (a j) _ _ (hηb_rel j)) ih
    exact hfin Finset.univ
  · simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hRi : Rb i ≤ |y 1| := by
      have h1 : Rb i ≤ max (Rb i) 0 := le_max_left _ _
      have h2 : max (Rb i) 0 ≤ ∑ j : Fin C.n, max (Rb j) 0 :=
        Finset.single_le_sum (f := fun j => max (Rb j) 0) (fun _ _ => le_max_right _ _)
          (Finset.mem_univ i)
      dsimp only [R_L] at hy; linarith
    rw [hRb i y hRi, smul_zero]

end UniformStabSupport

/-! ### 2. Higher derivative bounds for `gam1 L` and `gam2 L` -/

section GamDerivs

private theorem contDiff_infty_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ r : ℕ, ContDiff ℝ ∞ (iteratedDeriv r f)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | r + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iteratedDeriv hf r)).2

private theorem iteratedDeriv_const_succ (c : ℝ) :
    ∀ (r : ℕ) (x : ℝ), iteratedDeriv (r + 1) (fun _ => c) x = 0
  | 0, x => by simp [iteratedDeriv_succ]
  | r + 1, x => by
    have hfun : iteratedDeriv (r + 1) (fun _ : ℝ => c) = fun _ => 0 :=
      funext (iteratedDeriv_const_succ c r)
    rw [iteratedDeriv_succ, hfun, deriv_const]

private theorem iteratedDeriv_comp_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (a b : ℝ) (r : ℕ) :
    ∀ s : ℝ, iteratedDeriv r (fun x => f (a * x + b)) s =
      a ^ r * iteratedDeriv r f (a * s + b) := by
  induction r with
  | zero => intro s; simp
  | succ r ih =>
    intro s
    have hfun : iteratedDeriv r (fun x => f (a * x + b)) =
        fun x => a ^ r * iteratedDeriv r f (a * x + b) := funext ih
    rw [iteratedDeriv_succ, hfun]
    have hcd : ContDiff ℝ ∞ (iteratedDeriv r f) :=
      contDiff_infty_iteratedDeriv hf r
    have h1 : HasDerivAt (fun x : ℝ => a * x + b) a s := by
      simpa using ((hasDerivAt_id s).const_mul a).add_const b
    have h2 : HasDerivAt (iteratedDeriv r f) (deriv (iteratedDeriv r f) (a * s + b)) (a * s + b) :=
      (hcd.differentiable (by simp) _).hasDerivAt
    have h3 : HasDerivAt (fun x => a ^ r * iteratedDeriv r f (a * x + b))
        (a ^ r * (deriv (iteratedDeriv r f) (a * s + b) * a)) s :=
      (h2.comp s h1).const_mul (a ^ r)
    rw [h3.deriv, iteratedDeriv_succ, pow_succ]
    ring

theorem exists_gam_iteratedDeriv_bound (m : ℕ) :
    ∃ B_gam : ℝ, 0 < B_gam ∧ ∀ (L : ℝ), 4 ≤ L → ∀ r ≤ m, ∀ s : ℝ,
      |iteratedDeriv r (fun x => Real.smoothTransition ((x + L / 2) / (L / 4))) s| ≤ B_gam ∧
      |iteratedDeriv r (fun x => Real.smoothTransition ((-x + L / 2) / (L / 4))) s| ≤ B_gam ∧
      |iteratedDeriv r (deriv (fun x => Real.smoothTransition ((x + L / 2) / (L / 4)))) s| ≤ B_gam / L ∧
      |iteratedDeriv r (deriv (fun x => Real.smoothTransition ((-x + L / 2) / (L / 4)))) s| ≤ B_gam / L := by
  have hst_cd : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hbd_r : ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ M := by
    intro r
    have hcont : Continuous (iteratedDeriv r Real.smoothTransition) :=
      (contDiff_infty_iteratedDeriv hst_cd r).continuous
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M 1, le_trans zero_le_one (le_max_right M 1), fun x => ?_⟩
    cases r with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (abs_le.mpr ⟨by linarith [Real.smoothTransition.nonneg x],
        Real.smoothTransition.le_one x⟩).trans (le_max_right M 1)
    | succ r =>
      by_cases h0 : x < 0
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds h0) fun y hy =>
            Real.smoothTransition.zero_of_nonpos hy.le
        rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_const_succ 0 r x, abs_zero]
        exact le_trans zero_le_one (le_max_right M 1)
      · by_cases h1 : 1 < x
        · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h1) fun y hy =>
              Real.smoothTransition.one_of_one_le hy.le
          rw [hev.iteratedDeriv_eq (r + 1), iteratedDeriv_const_succ 1 r x, abs_zero]
          exact le_trans zero_le_one (le_max_right M 1)
        · exact (hM x ⟨not_lt.1 h0, not_lt.1 h1⟩).trans (le_max_left M 1)
  choose Mr hMr_nn hMr using hbd_r
  let Mmax : ℝ := (∑ r ∈ Finset.range (m + 2), Mr r) + 1
  have hMmax_pos : 0 < Mmax := by
    have : 0 ≤ ∑ r ∈ Finset.range (m + 2), Mr r := Finset.sum_nonneg fun r _ => hMr_nn r
    dsimp only [Mmax]; linarith
  have hMr_le : ∀ r ≤ m + 1, ∀ x : ℝ, |iteratedDeriv r Real.smoothTransition x| ≤ Mmax := fun r hr x =>
    (hMr r x).trans ((Finset.single_le_sum (s := Finset.range (m + 2)) (f := Mr)
      (fun j _ => hMr_nn j) (Finset.mem_range.mpr (by omega))).trans (by dsimp only [Mmax]; linarith))
  refine ⟨4 * Mmax, by positivity, fun L hL r hr s => ?_⟩
  have hLpos : 0 < L := by linarith
  have h4L_nn : 0 ≤ 4 / L := by positivity
  have h4L_le1 : 4 / L ≤ 1 := by rw [div_le_one hLpos]; linarith
  have h4L_pow : ∀ n : ℕ, (4 / L) ^ n ≤ 1 := fun n => pow_le_one₀ h4L_nn h4L_le1
  have hgam1_eq : (fun x => Real.smoothTransition ((x + L / 2) / (L / 4))) =
      fun x => Real.smoothTransition ((4 / L) * x + 2) := by
    funext x; congr 1; field_simp [hLpos.ne']; ring
  have hgam2_eq : (fun x => Real.smoothTransition ((-x + L / 2) / (L / 4))) =
      fun x => Real.smoothTransition ((-(4 / L)) * x + 2) := by
    funext x; congr 1; field_simp [hLpos.ne']; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgam1_eq, iteratedDeriv_comp_affine hst_cd (4 / L) 2 r s, abs_mul, abs_pow,
      abs_of_nonneg h4L_nn]
    calc (4 / L) ^ r * |iteratedDeriv r Real.smoothTransition ((4 / L) * s + 2)|
        ≤ 1 * Mmax := mul_le_mul (h4L_pow r) (hMr_le r (by omega) _) (abs_nonneg _) zero_le_one
      _ ≤ 4 * Mmax := by linarith
  · rw [hgam2_eq, iteratedDeriv_comp_affine hst_cd (-(4 / L)) 2 r s, abs_mul, abs_pow,
      abs_neg, abs_of_nonneg h4L_nn]
    calc (4 / L) ^ r * |iteratedDeriv r Real.smoothTransition (-(4 / L) * s + 2)|
        ≤ 1 * Mmax := mul_le_mul (h4L_pow r) (hMr_le r (by omega) _) (abs_nonneg _) zero_le_one
      _ ≤ 4 * Mmax := by linarith
  · rw [← iteratedDeriv_succ', hgam1_eq, iteratedDeriv_comp_affine hst_cd (4 / L) 2 (r + 1) s,
      abs_mul, abs_pow, abs_of_nonneg h4L_nn, pow_succ]
    calc (4 / L) ^ r * (4 / L) * |iteratedDeriv (r + 1) Real.smoothTransition ((4 / L) * s + 2)|
        ≤ 1 * (4 / L) * Mmax := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (h4L_pow r) h4L_nn)
            (hMr_le (r + 1) (by omega) _) (abs_nonneg _) (by positivity)
      _ = 4 * Mmax / L := by ring
  · rw [← iteratedDeriv_succ', hgam2_eq, iteratedDeriv_comp_affine hst_cd (-(4 / L)) 2 (r + 1) s,
      abs_mul, abs_pow, abs_neg, abs_of_nonneg h4L_nn, pow_succ]
    calc (4 / L) ^ r * (4 / L) * |iteratedDeriv (r + 1) Real.smoothTransition (-(4 / L) * s + 2)|
        ≤ 1 * (4 / L) * Mmax := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (h4L_pow r) h4L_nn)
            (hMr_le (r + 1) (by omega) _) (abs_nonneg _) (by positivity)
      _ = 4 * Mmax / L := by ring

end GamDerivs

/-! ### 3. Axis scalar multiplier bound in `W^{m,2}(U)` -/

section AxisScalarMul

theorem chartSobolevENorm_mul_axis_le {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : 0 ≤ M)
    (hMa : ∀ r ≤ m, ∀ s : ℝ, |iteratedDeriv r a s| ≤ M)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    IsChartSobolev U m 2 (fun y => a (y 1) * f y) ∧
    chartSobolevENorm U m 2 (fun y => a (y 1) * f y) ≤
      ENNReal.ofReal ((2 ^ m * (m + 1 : ℝ)) * M) * chartSobolevENorm U m 2 f := by
  have hmem_iff : ∀ ab : ℕ × ℕ, ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := fun ab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hjet_bound : ∀ G : ℕ × ℕ → PlaneCoord → ℝ, HasChartWeakJet U m 2 f G →
      HasChartWeakJet U m 2 (fun y => a (y 1) * f y) (axisMulJet a G) ∧
      chartJetNormPow U m 2 (axisMulJet a G) ≤
        ENNReal.ofReal (((2 ^ m * (m + 1 : ℝ)) * M) ^ 2) * chartJetNormPow U m 2 G := by
    intro G hG
    have hpt : ∀ ab ∈ chartMultiIndices m, ∀ y : PlaneCoord,
        (axisMulJet a G ab y) ^ 2 ≤
          ((2 ^ m : ℝ) * M) ^ 2 * ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, j) y) ^ 2 := by
      intro ab hab y
      have hab_le : ab.1 + ab.2 ≤ m := (hmem_iff ab).mp hab
      have hsum_abs : |axisMulJet a G ab y| ≤
          ∑ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * M) * |G (ab.1, j) y| := by
        unfold axisMulJet
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hder : |iteratedDeriv (ab.2 - j) a (y 1)| ≤ M := hMa (ab.2 - j) (by omega) (y 1)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hder (Nat.cast_nonneg _)) (abs_nonneg _)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (ab.2 + 1))
        (fun j => (Nat.choose ab.2 j : ℝ) * M) (fun j => |G (ab.1, j) y|)
      have hch_sq : ∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * M) ^ 2 ≤
          ((2 ^ m : ℝ) * M) ^ 2 := by
        have h1 : ∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * M) ^ 2 ≤
            (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ) * M) ^ 2 := by
          have hsq : ∀ s : Finset ℕ, (∑ j ∈ s, ((Nat.choose ab.2 j : ℝ) * M) ^ 2) ≤
              (∑ j ∈ s, (Nat.choose ab.2 j : ℝ) * M) ^ 2 := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | insert hi ih =>
              rename_i j s
              rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
              have hnn1 : 0 ≤ (Nat.choose ab.2 j : ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
              have hnn2 : 0 ≤ ∑ i ∈ s, (Nat.choose ab.2 i : ℝ) * M :=
                Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) hM
              nlinarith
          exact hsq _
        refine h1.trans ?_
        rw [← Finset.sum_mul]
        have hsum_ch : (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ)) = (2 : ℝ) ^ ab.2 := by
          exact_mod_cast Nat.sum_range_choose ab.2
        rw [hsum_ch]
        have h2le : (2 : ℝ) ^ ab.2 ≤ (2 : ℝ) ^ m := by
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hnn : 0 ≤ (2 : ℝ) ^ ab.2 * M := mul_nonneg (by positivity) hM
        have hle : (2 : ℝ) ^ ab.2 * M ≤ (2 : ℝ) ^ m * M := mul_le_mul_of_nonneg_right h2le hM
        nlinarith
      have hsq_rhs : ∑ j ∈ Finset.range (ab.2 + 1), |G (ab.1, j) y| ^ 2 =
          ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, j) y) ^ 2 :=
        Finset.sum_congr rfl fun j _ => sq_abs _
      have hnn_sum : 0 ≤ ∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ) * M * |G (ab.1, j) y| :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) (abs_nonneg _)
      calc (axisMulJet a G ab y) ^ 2 = |axisMulJet a G ab y| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ) * M * |G (ab.1, j) y|) ^ 2 := by
            nlinarith [abs_nonneg (axisMulJet a G ab y)]
        _ ≤ (∑ j ∈ Finset.range (ab.2 + 1), ((Nat.choose ab.2 j : ℝ) * M) ^ 2) *
              (∑ j ∈ Finset.range (ab.2 + 1), |G (ab.1, j) y| ^ 2) := hcs
        _ ≤ ((2 ^ m : ℝ) * M) ^ 2 * ∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, j) y) ^ 2 := by
            rw [hsq_rhs]
            exact mul_le_mul_of_nonneg_right hch_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hlint : ∀ ab ∈ chartMultiIndices m,
        (∫⁻ y in U, (‖axisMulJet a G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) ≤
          ENNReal.ofReal (((2 ^ m : ℝ) * M) ^ 2) * chartJetNormPow U m 2 G := by
      intro ab hab
      have hab_le : ab.1 + ab.2 ≤ m := (hmem_iff ab).mp hab
      rw [h2]
      have h1 : (∫⁻ y in U, (‖axisMulJet a G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)) =
          ∫⁻ y in U, ENNReal.ofReal ((axisMulJet a G ab y) ^ 2) := by
        refine lintegral_congr fun y => ?_
        change ‖axisMulJet a G ab y‖ₑ ^ (2 : ℝ) = _
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.rpow_two, sq_abs]
      rw [h1]
      calc (∫⁻ y in U, ENNReal.ofReal ((axisMulJet a G ab y) ^ 2))
          ≤ ∫⁻ y in U, ENNReal.ofReal (((2 ^ m : ℝ) * M) ^ 2) *
              ∑ j ∈ Finset.range (ab.2 + 1), ENNReal.ofReal ((G (ab.1, j) y) ^ 2) := by
            refine lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
              ← ENNReal.ofReal_mul (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hpt ab hab y)
        _ = ENNReal.ofReal (((2 ^ m : ℝ) * M) ^ 2) *
              ∑ j ∈ Finset.range (ab.2 + 1), ∫⁻ y in U, ENNReal.ofReal ((G (ab.1, j) y) ^ 2) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_finset_sum' _ fun j hj => ?_]
            have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact (((hG (ab.1, j) ((hmem_iff _).mpr (by omega))).2.1.aemeasurable.pow_const 2).ennreal_ofReal)
        _ ≤ ENNReal.ofReal (((2 ^ m : ℝ) * M) ^ 2) * chartJetNormPow U m 2 G := by
            refine mul_le_mul_left' ?_ _
            unfold chartJetNormPow
            have hsub : (Finset.range (ab.2 + 1)).image (fun j => (ab.1, j)) ⊆ chartMultiIndices m := by
              intro cd hcd
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hcd
              exact (hmem_iff _).mpr (by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega)
            have hinj : Set.InjOn (fun j : ℕ => (ab.1, j)) (Finset.range (ab.2 + 1)) :=
              fun _ _ _ _ h => (Prod.mk.inj h).2
            calc (∑ j ∈ Finset.range (ab.2 + 1), ∫⁻ y in U, ENNReal.ofReal ((G (ab.1, j) y) ^ 2))
                = ∑ cd ∈ (Finset.range (ab.2 + 1)).image (fun j => (ab.1, j)),
                    ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
                  rw [Finset.sum_image hinj]
                  refine Finset.sum_congr rfl fun j _ => lintegral_congr fun y => ?_
                  rw [h2]; change _ = ‖G (ab.1, j) y‖ₑ ^ (2 : ℝ)
                  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
                    Real.rpow_two, sq_abs]
              _ ≤ ∑ cd ∈ chartMultiIndices m,
                    ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal :=
                  Finset.sum_le_sum_of_subset hsub
    have hfin_G : chartJetNormPow U m 2 G < ⊤ := by
      unfold chartJetNormPow
      rw [ENNReal.sum_lt_top]
      intro ab hab
      have hlp := (hG ab hab).2.2
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2] at hlp
      by_contra htop
      rw [not_lt_top_iff] at htop
      have htop' : (∫⁻ x in U, ‖G ab x‖ₑ ^ (2 : ℝ)) = ⊤ := by simpa [h2] using htop
      rw [htop', ENNReal.top_rpow_of_pos (by norm_num)] at hlp
      exact lt_irrefl ⊤ hlp
    have hjet : HasChartWeakJet U m 2 (fun y => a (y 1) * f y) (axisMulJet a G) := by
      intro ab hab
      have hab_le : ab.1 + ab.2 ≤ m := (hmem_iff ab).mp hab
      refine ⟨axisMulJet_weak hU ha (fun cd hcd => (hG cd hcd).1) hab_le, ?_, ?_⟩
      · unfold axisMulJet
        refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
        have hjb : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc1 : Continuous (fun y : PlaneCoord =>
            (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1)) :=
          continuous_const.mul
            (((contDiff_infty_iteratedDeriv ha (ab.2 - j)).continuous).comp
              (EuclideanSpace.proj (1 : Fin 2)).continuous)
        exact hc1.aestronglyMeasurable.mul
          (hG (ab.1, j) ((hmem_iff _).mpr (by omega))).2.1
      · rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), h2]
        refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
        have hle := hlint ab hab
        rw [h2] at hle
        exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_G)).ne
    refine ⟨hjet, ?_⟩
    unfold chartJetNormPow
    have hcard : (chartMultiIndices m).card ≤ (m + 1) ^ 2 := by
      calc (chartMultiIndices m).card
          ≤ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = (m + 1) ^ 2 := by simp [sq]
    calc (∑ ab ∈ chartMultiIndices m, ∫⁻ y in U, (‖axisMulJet a G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
        ≤ ∑ _ab ∈ chartMultiIndices m, ENNReal.ofReal (((2 ^ m : ℝ) * M) ^ 2) * chartJetNormPow U m 2 G :=
          Finset.sum_le_sum hlint
      _ = ((chartMultiIndices m).card : ℝ≥0∞) *
            (ENNReal.ofReal (((2 ^ m : ℝ) * M) ^ 2) * chartJetNormPow U m 2 G) := by simp
      _ ≤ ENNReal.ofReal (((m + 1 : ℝ)) ^ 2) *
            (ENNReal.ofReal (((2 ^ m : ℝ) * M) ^ 2) * chartJetNormPow U m 2 G) := by
          refine mul_le_mul_right' ?_ _
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcard)
      _ = ENNReal.ofReal (((2 ^ m * (m + 1 : ℝ)) * M) ^ 2) * chartJetNormPow U m 2 G := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 2; ring
  obtain ⟨G₀, hG₀⟩ := hf
  refine ⟨⟨axisMulJet a G₀, (hjet_bound G₀ hG₀).1⟩, ?_⟩
  have hpow : chartSobolevNormPow U m 2 (fun y => a (y 1) * f y) ≤
      ENNReal.ofReal (((2 ^ m * (m + 1 : ℝ)) * M) ^ 2) * chartSobolevNormPow U m 2 f := by
    set C := ENNReal.ofReal (((2 ^ m * (m + 1 : ℝ)) * M) ^ 2)
    by_cases hC0 : C = 0
    · rw [hC0, zero_mul]
      have h0 : chartJetNormPow U m 2 (axisMulJet a G₀) ≤ 0 := by
        simpa [C, hC0] using (hjet_bound G₀ hG₀).2
      exact (iInf_le_of_le (axisMulJet a G₀) (iInf_le _ (hjet_bound G₀ hG₀).1)).trans h0
    · have hCtop : C ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCtop)]
      unfold chartSobolevNormPow
      refine le_iInf fun G => le_iInf fun hG => ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCtop), mul_comm]
      exact (iInf_le_of_le (axisMulJet a G) (iInf_le _ (hjet_bound G hG).1)).trans (hjet_bound G hG).2
  unfold chartSobolevENorm
  rw [h2]
  have hr := ENNReal.rpow_le_rpow hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (mul_nonneg (by positivity) hM)] at hr
  exact hr

end AxisScalarMul

/-! ### 4. 1-Jet `IsFloerTail` and `√3`-norm bound -/

section OneJetTail

private theorem deriv_congr' {U : Set PlaneCoord} {v : PlaneCoord} {p p' q q' : PlaneCoord → ℝ}
    (hd : chartWeakDeriv U v p q) (hp : p =ᵐ[volume.restrict U] p')
    (hq : q =ᵐ[volume.restrict U] q') : chartWeakDeriv U v p' q' := by
  refine ⟨fun x hx => let ⟨s, hs, hInt⟩ := hd.1 x hx;
      ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
        (hInt.mono_set Set.inter_subset_left).congr
          (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hp)⟩,
    fun x hx => let ⟨s, hs, hInt⟩ := hd.2.1 x hx;
      ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
        (hInt.mono_set Set.inter_subset_left).congr
          (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right hq)⟩,
    fun φ hφ => ?_⟩
  have h1 : (∫ y in U, p' y * fderiv ℝ φ y v) = ∫ y in U, p y * fderiv ℝ φ y v :=
    integral_congr_ae (hp.symm.mono fun y hy => by simp [hy])
  have h2 : (∫ y in U, q' y * φ y) = ∫ y in U, q y * φ y :=
    integral_congr_ae (hq.symm.mono fun y hy => by simp [hy])
  rw [h1, h2]; exact hd.2.2 φ hφ

private theorem word_append_dir1 {U : Set PlaneCoord} {f g : PlaneCoord → ℝ}
    (a b : ℕ) (h : chartWeakDerivMulti U (a, b + 1) f g)
    {f₁ : PlaneCoord → ℝ} (hf₁ : chartWeakDerivMulti U (0, 1) f f₁)
    (hU : IsOpen U) :
    chartWeakDerivMulti U (a, b) f₁ g := by
  unfold chartWeakDerivMulti at h hf₁ ⊢
  have hsplit : chartDirectionWord (a, b + 1) = chartDirectionWord (a, b) ++ [planeDir 1] := by
    simp only [chartDirectionWord, List.replicate_succ', List.append_assoc]
  rw [hsplit] at h
  obtain ⟨m, hm, hg⟩ := word_split (chartDirectionWord (a, b)) g h
  have hf₁' : chartWeakDerivWord U [planeDir 1] f f₁ := by
    simpa [chartDirectionWord] using hf₁
  have heq : m =ᵐ[volume.restrict U] f₁ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      hU [planeDir 1] f m f₁ hm hf₁'
  have hcongr : ∀ w : List PlaneCoord, ∀ {p q r : PlaneCoord → ℝ},
      p =ᵐ[volume.restrict U] q → chartWeakDerivWord U w p r → chartWeakDerivWord U w q r := by
    intro w; induction w with
    | nil => intro p q r hpq hpr; exact hpq.symm.trans hpr
    | cons v w ih => intro p q r hpq ⟨k, hk, hd⟩; exact ⟨k, ih hpq hk, hd⟩
  exact hcongr (chartDirectionWord (a, b)) heq hg

/-- Explicit 1-jet `IsFloerTail (k - 1) δ c_cut` and `√3`-norm bound for any `IsFloerTail k δ c_cut`
function `f` (`1 ≤ k`) with weak jet `G`. -/
theorem oneJet_isFloerTail_and_norm_le {n k : ℕ} (hk : 1 ≤ k) {δ c_cut : ℝ}
    {f : PlaneCoord → Fin n → ℝ} {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet k c_cut f G)
    (hfin : (∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
      ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤) :
    let J : PlaneCoord → Fin (n + (n + n)) → ℝ := fun y =>
      Fin.append (fun i => G i (0, 0) y)
        (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y))
    IsFloerTail (k - 1) δ c_cut J ∧
    floerTailNorm (k - 1) δ c_cut J ≤ Real.sqrt 3 * floerTailNorm k δ c_cut f := by
  have hU := isOpen_endStrip c_cut
  have hmem_k : ∀ a b : ℕ, a + b ≤ k → (a, b) ∈ chartMultiIndices k := fun a b h => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hmem_km1 : ∀ ab : ℕ × ℕ, ab ∈ chartMultiIndices (k - 1) ↔ ab.1 + ab.2 ≤ k - 1 := fun ab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hword_congr : ∀ w : List PlaneCoord, ∀ {p q r : PlaneCoord → ℝ},
      p =ᵐ[volume.restrict (endStrip c_cut)] q →
      chartWeakDerivWord (endStrip c_cut) w p r →
      chartWeakDerivWord (endStrip c_cut) w q r := by
    intro w; induction w with
    | nil => intro p q r hpq hpr; exact hpq.symm.trans hpr
    | cons v w ih => intro p q r hpq ⟨m, hm, hd⟩; exact ⟨m, ih hpq hm, hd⟩
  -- For each `i`, weak derivative of `G i (0, 0)` along `(a, b)` is `G i (a, b)`
  have h00 : ∀ i : Fin n, ∀ a b : ℕ, a + b ≤ k - 1 →
      chartWeakDerivMulti (endStrip c_cut) (a, b) (G i (0, 0)) (G i (a, b)) := fun i a b hab =>
    hword_congr (chartDirectionWord (a, b)) (hG i (0, 0) (hmem_k 0 0 (by omega))).1
      (hG i (a, b) (hmem_k a b (by omega))).1
  -- For each `i`, weak derivative of `G i (0, 1)` along `(a, b)` is `G i (a, b + 1)`
  have h01 : ∀ i : Fin n, ∀ a b : ℕ, a + b ≤ k - 1 →
      chartWeakDerivMulti (endStrip c_cut) (a, b) (G i (0, 1)) (G i (a, b + 1)) := fun i a b hab =>
    word_append_dir1 a b (hG i (a, b + 1) (hmem_k a (b + 1) (by omega))).1
      (hG i (0, 1) (hmem_k 0 1 (by omega))).1 hU
  -- For each `i`, `∂_1 (G i (1, j)) = G i (1, j + 1)` for `j + 1 ≤ k - 1`
  have h1_step1 : ∀ i : Fin n, ∀ j : ℕ, j + 2 ≤ k →
      chartWeakDeriv (endStrip c_cut) (planeDir 1) (G i (1, j)) (G i (1, j + 1)) := by
    intro i j hj
    have h1j := (hG i (1, j) (hmem_k 1 j (by omega))).1
    have h1jp := (hG i (1, j + 1) (hmem_k 1 (j + 1) (by omega))).1
    have h0j := (hG i (0, j) (hmem_k 0 j (by omega))).1
    have h0jp := (hG i (0, j + 1) (hmem_k 0 (j + 1) (by omega))).1
    obtain ⟨m1, hm1, hd1⟩ : ∃ m1, chartWeakDerivWord (endStrip c_cut) (List.replicate j (planeDir 1))
        (fun y => f y i) m1 ∧ chartWeakDeriv (endStrip c_cut) (planeDir 0) m1 (G i (1, j)) := h1j
    obtain ⟨m2, hm2, hd2⟩ : ∃ m2, chartWeakDerivWord (endStrip c_cut) (List.replicate (j + 1) (planeDir 1))
        (fun y => f y i) m2 ∧ chartWeakDeriv (endStrip c_cut) (planeDir 0) m2 (G i (1, j + 1)) := h1jp
    obtain ⟨m3, hm3, hd3⟩ : ∃ m3, chartWeakDerivWord (endStrip c_cut) (List.replicate j (planeDir 1))
        (fun y => f y i) m3 ∧ chartWeakDeriv (endStrip c_cut) (planeDir 1) m3 m2 := hm2
    have hm13 : m1 =ᵐ[volume.restrict (endStrip c_cut)] m3 :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
        hU _ _ _ _ hm1 hm3
    exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.deriv_comm
      hd1 (deriv_congr' hd3 hm13.symm EventuallyEq.rfl) hd2
  -- By induction on `b`, `chartWeakDerivWord (List.replicate b (planeDir 1)) (G i (1, 0)) (G i (1, b))`
  have h1_b : ∀ i : Fin n, ∀ b : ℕ, b + 1 ≤ k →
      chartWeakDerivWord (endStrip c_cut) (List.replicate b (planeDir 1)) (G i (1, 0)) (G i (1, b)) := by
    intro i b
    induction b with
    | zero => intro _; exact EventuallyEq.rfl
    | succ b ih =>
      intro hb
      exact ⟨G i (1, b), ih (by omega), h1_step1 i b (by omega)⟩
  -- For each `i`, `∂_0 (G i (a, b)) = G i (a + 1, b)` for `a + 1 + b ≤ k`
  have h_step0 : ∀ i : Fin n, ∀ a b : ℕ, a + 1 + b ≤ k →
      chartWeakDeriv (endStrip c_cut) (planeDir 0) (G i (a, b)) (G i (a + 1, b)) := by
    intro i a b hab
    obtain ⟨m, hm, hd⟩ : ∃ m, chartWeakDerivWord (endStrip c_cut) (chartDirectionWord (a, b))
        (fun y => f y i) m ∧ chartWeakDeriv (endStrip c_cut) (planeDir 0) m (G i (a + 1, b)) :=
      (hG i (a + 1, b) (hmem_k (a + 1) b (by omega))).1
    exact deriv_congr' hd
      (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
        hU _ _ _ _ hm (hG i (a, b) (hmem_k a b (by omega))).1)
      EventuallyEq.rfl
  -- By induction on `a`, `chartWeakDerivMulti (a, b) (G i (1, 0)) (G i (a + 1, b))`
  have h10 : ∀ i : Fin n, ∀ a b : ℕ, a + b ≤ k - 1 →
      chartWeakDerivMulti (endStrip c_cut) (a, b) (G i (1, 0)) (G i (a + 1, b)) := by
    intro i a
    induction a with
    | zero =>
      intro b hab
      simpa [chartWeakDerivMulti, chartDirectionWord] using h1_b i b (by omega)
    | succ a ih =>
      intro b hab
      exact ⟨G i (a + 1, b), ih b (by omega), h_step0 i (a + 1) b (by omega)⟩
  -- Assemble the jet `GJ` for `J`
  let J : PlaneCoord → Fin (n + (n + n)) → ℝ := fun y =>
    Fin.append (fun i => G i (0, 0) y)
      (Fin.append (fun i => G i (1, 0) y) (fun i => G i (0, 1) y))
  let GJ : Fin (n + (n + n)) → ℕ × ℕ → PlaneCoord → ℝ := fun j ab y =>
    Fin.addCases (fun i => G i ab y)
      (Fin.addCases (fun i => G i (ab.1 + 1, ab.2) y) (fun i => G i (ab.1, ab.2 + 1) y)) j
  have hGJ : FloerTailJet (k - 1) c_cut J GJ := by
    intro j ab hab
    have hab' : ab.1 + ab.2 ≤ k - 1 := (hmem_km1 ab).mp hab
    induction j using Fin.addCases with
    | left i =>
      have hJ : (fun y => J y (Fin.castAdd (n + n) i)) = G i (0, 0) :=
        funext fun y => Fin.append_left _ _ i
      have hGeq : GJ (Fin.castAdd (n + n) i) ab = G i ab :=
        funext fun y => by simp only [GJ, Fin.addCases_left]
      rw [hJ, hGeq]
      exact ⟨h00 i ab.1 ab.2 hab', (hG i ab (hmem_k ab.1 ab.2 (by omega))).2⟩
    | right j' =>
      induction j' using Fin.addCases with
      | left i =>
        have hJ : (fun y => J y (Fin.natAdd n (Fin.castAdd n i))) = G i (1, 0) :=
          funext fun y => by simp only [J, Fin.append_right, Fin.append_left]
        have hGeq : GJ (Fin.natAdd n (Fin.castAdd n i)) ab = G i (ab.1 + 1, ab.2) :=
          funext fun y => by simp only [GJ, Fin.addCases_right, Fin.addCases_left]
        rw [hJ, hGeq]
        exact ⟨h10 i ab.1 ab.2 hab', (hG i (ab.1 + 1, ab.2) (hmem_k (ab.1 + 1) ab.2 (by omega))).2⟩
      | right i =>
        have hJ : (fun y => J y (Fin.natAdd n (Fin.natAdd n i))) = G i (0, 1) :=
          funext fun y => by simp only [J, Fin.append_right]
        have hGeq : GJ (Fin.natAdd n (Fin.natAdd n i)) ab = G i (ab.1, ab.2 + 1) :=
          funext fun y => by simp only [GJ, Fin.addCases_right]
        rw [hJ, hGeq]
        exact ⟨h01 i ab.1 ab.2 hab', (hG i (ab.1, ab.2 + 1) (hmem_k ab.1 (ab.2 + 1) (by omega))).2⟩
  -- Compare squared `jetQ` sums
  have hsum_le : (∑ j : Fin (n + (n + n)), ∑ ab ∈ chartMultiIndices (k - 1),
      ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((GJ j ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
      3 * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have h1 : (∑ i : Fin n, ∑ ab ∈ chartMultiIndices (k - 1),
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((GJ (Fin.castAdd (n + n) i) ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsub : chartMultiIndices (k - 1) ⊆ chartMultiIndices k := fun ab hab =>
        hmem_k ab.1 ab.2 (by have := (hmem_km1 ab).mp hab; omega)
      refine (Finset.sum_congr rfl fun ab _ => by simp [GJ]).le.trans (Finset.sum_le_sum_of_subset hsub)
    have h2 : (∑ i : Fin n, ∑ ab ∈ chartMultiIndices (k - 1),
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((GJ (Fin.natAdd n (Fin.castAdd n i)) ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsub : (chartMultiIndices (k - 1)).image (fun ab => (ab.1 + 1, ab.2)) ⊆ chartMultiIndices k := by
        intro cd hcd; obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hcd
        exact hmem_k (ab.1 + 1) ab.2 (by have := (hmem_km1 ab).mp hab; omega)
      have hinj : Set.InjOn (fun ab : ℕ × ℕ => (ab.1 + 1, ab.2)) (chartMultiIndices (k - 1)) :=
        fun _ _ _ _ h => Prod.ext (Nat.succ.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
      calc (∑ ab ∈ chartMultiIndices (k - 1),
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((GJ (Fin.natAdd n (Fin.castAdd n i)) ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          = ∑ cd ∈ (chartMultiIndices (k - 1)).image (fun ab => (ab.1 + 1, ab.2)),
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun ab _ => by simp [GJ]
        _ ≤ ∑ cd ∈ chartMultiIndices k,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            Finset.sum_le_sum_of_subset hsub
    have h3 : (∑ i : Fin n, ∑ ab ∈ chartMultiIndices (k - 1),
        ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((GJ (Fin.natAdd n (Fin.natAdd n i)) ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsub : (chartMultiIndices (k - 1)).image (fun ab => (ab.1, ab.2 + 1)) ⊆ chartMultiIndices k := by
        intro cd hcd; obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hcd
        exact hmem_k ab.1 (ab.2 + 1) (by have := (hmem_km1 ab).mp hab; omega)
      have hinj : Set.InjOn (fun ab : ℕ × ℕ => (ab.1, ab.2 + 1)) (chartMultiIndices (k - 1)) :=
        fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)
      calc (∑ ab ∈ chartMultiIndices (k - 1),
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((GJ (Fin.natAdd n (Fin.natAdd n i)) ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          = ∑ cd ∈ (chartMultiIndices (k - 1)).image (fun ab => (ab.1, ab.2 + 1)),
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            rw [Finset.sum_image hinj]
            exact Finset.sum_congr rfl fun ab _ => by simp only [GJ, Fin.addCases_right]
        _ ≤ ∑ cd ∈ chartMultiIndices k,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i cd y) ^ 2 * Real.exp (2 * δ * y 1)) :=
            Finset.sum_le_sum_of_subset hsub
    have hadd3 : ∀ a : ℝ≥0∞, a + (a + a) = 3 * a := fun a => by ring
    exact (add_le_add h1 (add_le_add h2 h3)).trans_eq (hadd3 _)
  have hfin_J : (∑ j : Fin (n + (n + n)), ∑ ab ∈ chartMultiIndices (k - 1),
      ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((GJ j ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ :=
    lt_of_le_of_lt hsum_le (ENNReal.mul_lt_top (by norm_num) hfin)
  refine ⟨⟨GJ, hGJ, hfin_J⟩, ?_⟩
  rw [Seminorm.floerTailNorm_eq hGJ, Seminorm.floerTailNorm_eq hG]
  have hQ_ne_top : Seminorm.jetQ k δ c_cut G ≠ ⊤ := by
    have hfin' : floerTailJetPow k δ c_cut G < ⊤ := hfin
    rw [Seminorm.floerTailJetPow_eq hG] at hfin'
    exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hfin'; exact lt_irrefl ⊤ hfin'
  have hpow_le : (Seminorm.jetQ (k - 1) δ c_cut GJ) ^ 2 ≤ 3 * (Seminorm.jetQ k δ c_cut G) ^ 2 := by
    rw [← Seminorm.floerTailJetPow_eq hGJ, ← Seminorm.floerTailJetPow_eq hG]
    exact hsum_le
  have hr := ENNReal.rpow_le_rpow hpow_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
  norm_num at hr
  have h3 : (3 : ℝ≥0∞) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt 3) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  rw [h3] at hr
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ_ne_top) hr
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg 3)] at htoReal

end OneJetTail

/-! ### 5. Real-shifted unit-box bounds and `refShift 1` invariance -/

section RealUnitBox

private theorem word_restrict_u {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (ab : ℕ × ℕ) (f g : PlaneCoord → ℝ) (h : chartWeakDerivMulti V ab f g) :
    chartWeakDerivMulti U ab f g := by
  have h1 : ∀ {v : PlaneCoord} {p q : PlaneCoord → ℝ},
      chartWeakDeriv V v p q → chartWeakDeriv U v p q := fun {v p q} hd => by
    refine ⟨hd.1.mono_set hUV, hd.2.1.mono_set hUV, fun φ hφ => ?_⟩
    have hφV : IsChartTestFunction V φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hUV⟩
    have hstep := hd.2.2 φ hφV
    have hzero1 : ∀ y ∉ U, p y * fderiv ℝ φ y v = 0 := fun y hy => by
      have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun hmem => hy (hφ.2.2 hmem))] with z hz
        exact image_eq_zero_of_nmem_tsupport hz
      rw [hev.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply, mul_zero]
    have hzero2 : ∀ y ∉ U, q y * φ y = 0 := fun y hy => by
      rw [image_eq_zero_of_nmem_tsupport (fun hmem => hy (hφ.2.2 hmem)), mul_zero]
    rw [← (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hzero1 y fun hyU => hy (hUV hyU)).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero1).symm,
        ← (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hzero2 y fun hyU => hy (hUV hyU)).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero2).symm]
    exact hstep
  unfold chartWeakDerivMulti at h ⊢
  generalize chartDirectionWord ab = w at h ⊢
  induction w generalizing g with
  | nil => exact ae_mono (Measure.restrict_mono hUV le_rfl) h
  | cons v w ih => obtain ⟨h', hh', hd⟩ := h; exact ⟨h', ih _ hh', h1 hd⟩

private theorem lintegral_U0_u_real_shift_le_band {g : PlaneCoord → ℝ≥0∞}
    (hg_per : Function.Periodic g (planeDir 0)) (s₀ : ℝ) :
    (∫⁻ y in U0_u, g (y + !₂[0, s₀])) ≤
      3 * ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ s₀ - 1 < y 1 ∧ y 1 < s₀ + 2},
        g y := by
  have hmp := measurePreserving_add_right volume !₂[0, s₀]
  have hme := (Homeomorph.addRight !₂[0, s₀]).measurableEmbedding
  have h1 : (∫⁻ y in U0_u, g (y + !₂[0, s₀])) =
      ∫⁻ y in (fun y => y + !₂[0, s₀]) '' U0_u, g y := by
    rw [← hmp.setLIntegral_comp_preimage_emb hme g _, Set.preimage_image_eq U0_u (add_left_injective _)]
  rw [h1]
  let B : Set PlaneCoord :=
    {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ s₀ - 1 < y 1 ∧ y 1 < s₀ + 2}
  let B_m1 : Set PlaneCoord := (fun y => y + (-planeDir 0)) '' B
  let B_p1 : Set PlaneCoord := (fun y => y + planeDir 0) '' B
  have hsub : (fun y => y + !₂[0, s₀]) '' U0_u ⊆ B_m1 ∪ (B ∪ B_p1) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : (y + !₂[0, s₀]) 0 = y 0 := by simp
    have hy1 : (y + !₂[0, s₀]) 1 = y 1 + s₀ := rfl
    have hy1_lo : s₀ - 1 < y 1 + s₀ := by linarith [hy.2.2.1]
    have hy1_hi : y 1 + s₀ < s₀ + 2 := by linarith [hy.2.2.2]
    by_cases hlt0 : y 0 < 0
    · left
      refine ⟨(y + !₂[0, s₀]) + planeDir 0, ⟨?_, ?_, ?_, ?_⟩, by abel⟩
      · simp [planeDir]; linarith [hy.1]
      · simp [planeDir]; linarith
      · simp [planeDir, hy1]; exact hy1_lo
      · simp [planeDir, hy1]; exact hy1_hi
    · by_cases hlt1 : y 0 < 1
      · right; left
        exact ⟨by dsimp only; rw [hy0]; exact not_lt.1 hlt0,
          by dsimp only; rw [hy0]; exact hlt1,
          by dsimp only; rw [hy1]; exact hy1_lo,
          by dsimp only; rw [hy1]; exact hy1_hi⟩
      · right; right
        refine ⟨(y + !₂[0, s₀]) - planeDir 0, ⟨?_, ?_, ?_, ?_⟩, by abel⟩
        · simp [planeDir]; linarith [not_lt.1 hlt1]
        · simp [planeDir]; linarith [hy.2.1]
        · simp [planeDir, hy1]; exact hy1_lo
        · simp [planeDir, hy1]; exact hy1_hi
  have hm1 : (∫⁻ y in B_m1, g y) = ∫⁻ y in B, g y := by
    have hmp0 := measurePreserving_add_right volume (-planeDir 0)
    have hme0 := (Homeomorph.addRight (-planeDir 0)).measurableEmbedding
    rw [← hmp0.setLIntegral_comp_preimage_emb hme0 g _, Set.preimage_image_eq B (add_left_injective _)]
    exact lintegral_congr fun y => by simpa [add_assoc] using (hg_per (y + (-planeDir 0))).symm
  have hp1 : (∫⁻ y in B_p1, g y) = ∫⁻ y in B, g y := by
    have hmp0 := measurePreserving_add_right volume (planeDir 0)
    have hme0 := (Homeomorph.addRight (planeDir 0)).measurableEmbedding
    rw [← hmp0.setLIntegral_comp_preimage_emb hme0 g _, Set.preimage_image_eq B (add_left_injective _)]
    exact lintegral_congr fun y => hg_per y
  calc (∫⁻ y in (fun y => y + !₂[0, s₀]) '' U0_u, g y)
      ≤ ∫⁻ y in B_m1 ∪ (B ∪ B_p1), g y := lintegral_mono_set hsub
    _ ≤ (∫⁻ y in B_m1, g y) + ((∫⁻ y in B, g y) + ∫⁻ y in B_p1, g y) :=
        (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
    _ = 3 * ∫⁻ y in B, g y := by rw [hm1, hp1]; ring

/-- Exponential decay of unit-box `W^{m,2}(U0_u)` norm for any real vertical shift `s₀ ≥ c_cut + 1`. -/
theorem unitBox_enorm_le_exp_real {n m : ℕ} {δ c_cut : ℝ} (hδ : 0 ≤ δ)
    {h : PlaneCoord → Fin n → ℝ} (hh : IsFloerTail m δ c_cut h)
    (s₀ : ℝ) (hs₀ : c_cut + 1 ≤ s₀) :
    (∀ i : Fin n, IsChartSobolev U0_u m 2 (fun y => h (y + !₂[0, s₀]) i)) ∧
    (∑ i : Fin n, chartSobolevENorm U0_u m 2 (fun y => h (y + !₂[0, s₀]) i)) ≤
      ENNReal.ofReal (Real.sqrt 3 * (n : ℝ) * Real.exp (-δ * (s₀ - 1)) *
        floerTailNorm m δ c_cut h) := by
  obtain ⟨G, hG, hfin⟩ := hh
  have hU_sub : (fun y => y + !₂[0, s₀]) '' U0_u ⊆ endStrip c_cut := by
    rintro _ ⟨y, hy, rfl⟩
    show c_cut < (y + !₂[0, s₀]) 1
    have : (y + !₂[0, s₀]) 1 = y 1 + s₀ := rfl
    rw [this]; linarith [hy.2.2.1]
  have hU_open : IsOpen ((fun y => y + !₂[0, s₀]) '' U0_u) :=
    (Homeomorph.addRight !₂[0, s₀]).isOpenMap _ isOpen_U0_u
  have hB_sub : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ s₀ - 1 < y 1 ∧ y 1 < s₀ + 2} ⊆
      endPeriod c_cut := fun y hy => ⟨hy.1, hy.2.1, by linarith [hy.2.2.1]⟩
  have hcoord_pow : ∀ i : Fin n,
      (∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, s₀])) ^ 2)) ≤
      ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) *
        (Seminorm.jetQ m δ c_cut G) ^ 2 := by
    intro i
    have hterm : ∀ ab ∈ chartMultiIndices m,
        (∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, s₀])) ^ 2)) ≤
        ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) *
          ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      intro ab hab
      have h1 := lintegral_U0_u_real_shift_le_band
        (g := fun y => ENNReal.ofReal ((G i ab y) ^ 2))
        (fun y => by simp only [(hG i ab hab).2.1 y]) s₀
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
      have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
      rw [← h3]
      refine mul_le_mul_left' ?_ 3
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hB_sub)
      have hB_meas : MeasurableSet
          {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ s₀ - 1 < y 1 ∧ y 1 < s₀ + 2} :=
        (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet.inter
          ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet.inter
            ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet.inter
              (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const).measurableSet))
      filter_upwards [ae_restrict_mem hB_meas] with y hy
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 1 ≤ Real.exp (-(2 * δ * (s₀ - 1))) * Real.exp (2 * δ * y 1) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hy.2.2.1])
      nlinarith [sq_nonneg (G i ab y)]
    calc (∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, s₀])) ^ 2))
        ≤ ∑ ab ∈ chartMultiIndices m,
            ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) *
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) *
            ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) *
            (Seminorm.jetQ m δ c_cut G) ^ 2 := by
          refine mul_le_mul_left' ?_ _
          rw [← Seminorm.floerTailJetPow_eq hG]
          exact Finset.single_le_sum
            (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i)
  have hQ_ne_top : Seminorm.jetQ m δ c_cut G ≠ ⊤ := by
    rw [Seminorm.floerTailJetPow_eq hG] at hfin
    exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hfin; exact lt_irrefl ⊤ hfin
  have hsob : ∀ i : Fin n, IsChartSobolev U0_u m 2 (fun y => h (y + !₂[0, s₀]) i) ∧
      chartSobolevENorm U0_u m 2 (fun y => h (y + !₂[0, s₀]) i) ≤
        ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * (s₀ - 1))) * Seminorm.jetQ m δ c_cut G := by
    intro i
    have hjet : HasChartWeakJet U0_u m 2 (fun y => h (y + !₂[0, s₀]) i)
        (fun ab y => G i ab (y + !₂[0, s₀])) := fun ab hab => by
      have hG_box := chartWeakDerivMulti_translate isOpen_U0_u !₂[0, s₀] ab
        (word_restrict_u hU_open (isOpen_endStrip c_cut) hU_sub ab _ _ (hG i ab hab).1)
      have hmp : MeasurePreserving (fun y : PlaneCoord => y + !₂[0, s₀])
          (volume.restrict U0_u) (volume.restrict ((fun y => y + !₂[0, s₀]) '' U0_u)) := by
        have := (measurePreserving_add_right volume !₂[0, s₀]).restrict_preimage_emb
          (Homeomorph.addRight !₂[0, s₀]).measurableEmbedding
          ((fun y => y + !₂[0, s₀]) '' U0_u)
        rwa [Set.preimage_image_eq U0_u (add_left_injective _)] at this
      refine ⟨hG_box,
        ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hU_sub le_rfl)).comp_measurePreserving hmp, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hrew : (∫⁻ y in U0_u, ‖G i ab (y + !₂[0, s₀])‖ₑ ^ (2 : ℝ)) =
          ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, s₀])) ^ 2) := by
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      rw [hrew]
      exact (lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => zero_le _) hab).trans (hcoord_pow i))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hQ_ne_top.lt_top 2))).ne
    refine ⟨⟨_, hjet⟩, ?_⟩
    have hpow_le : chartSobolevNormPow U0_u m 2 (fun y => h (y + !₂[0, s₀]) i) ≤
        ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) * (Seminorm.jetQ m δ c_cut G) ^ 2 := by
      unfold chartSobolevNormPow
      refine (iInf_le_of_le (fun ab y => G i ab (y + !₂[0, s₀])) (iInf_le _ hjet)).trans ?_
      unfold chartJetNormPow
      have hrew : ∀ ab ∈ chartMultiIndices m,
          (∫⁻ x in U0_u, ((‖(fun ab y => G i ab (y + !₂[0, s₀])) ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)) =
          ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, s₀])) ^ 2) := fun ab _ => by
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        dsimp only; rw [h2]
        refine lintegral_congr fun y => ?_
        change ‖G i ab (y + !₂[0, s₀])‖ₑ ^ (2 : ℝ) = _
        rw [Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      rw [Finset.sum_congr rfl hrew]
      exact hcoord_pow i
    unfold chartSobolevENorm
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    have hr := ENNReal.rpow_le_rpow hpow_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hr
    norm_num at hr
    have hsq : ENNReal.ofReal (3 * Real.exp (-(2 * δ * (s₀ - 1)))) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * (s₀ - 1))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (by norm_num)]
      congr 1
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), ← Real.exp_half]
      congr 2; ring
    rwa [hsq] at hr
  refine ⟨fun i => (hsob i).1, ?_⟩
  rw [Seminorm.floerTailNorm_eq hG]
  calc (∑ i : Fin n, chartSobolevENorm U0_u m 2 (fun y => h (y + !₂[0, s₀]) i))
      ≤ ∑ _i : Fin n, ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * (s₀ - 1))) *
          Seminorm.jetQ m δ c_cut G := Finset.sum_le_sum fun i _ => (hsob i).2
    _ = (n : ℝ≥0∞) * (ENNReal.ofReal (Real.sqrt 3 * Real.exp (-δ * (s₀ - 1))) *
          Seminorm.jetQ m δ c_cut G) := by simp
    _ = ENNReal.ofReal (Real.sqrt 3 * (n : ℝ) * Real.exp (-δ * (s₀ - 1)) *
          (Seminorm.jetQ m δ c_cut G).toReal) := by
        rw [← ENNReal.ofReal_toReal hQ_ne_top, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_natCast n,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1; ring

/-- Overlap bound for real-shifted integer boxes `s₀(k_z) = a + σ * k_z` (`σ = ±1`). -/
theorem unitBox_sum_le_floerTailNorm_zero_real {n m : ℕ} {c_cut a σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {g : PlaneCoord → Fin n → ℝ} (hg : IsFloerTail m 0 c_cut g)
    (S_Z : Finset ℤ) (hS : ∀ k_z ∈ S_Z, c_cut + 1 ≤ a + σ * (k_z : ℝ)) :
    (∑ k_z ∈ S_Z,
      (∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)).toReal) ^ 2) ≤
      9 * (n : ℝ) * (floerTailNorm m 0 c_cut g) ^ 2 := by
  obtain ⟨G, hG, hfin⟩ := hg
  rw [Seminorm.floerTailNorm_eq hG]
  have hQ_ne_top : Seminorm.jetQ m 0 c_cut G ≠ ⊤ := by
    rw [Seminorm.floerTailJetPow_eq hG] at hfin
    exact fun h => by rw [h, ENNReal.top_pow (by norm_num)] at hfin; exact lt_irrefl ⊤ hfin
  have hbox_i : ∀ k_z ∈ S_Z, ∀ i : Fin n,
      (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)) ^ 2 ≤
      3 * ∑ ab ∈ chartMultiIndices m,
        ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧
            a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2},
          ENNReal.ofReal ((G i ab y) ^ 2) := by
    intro k_z hk_z i
    set s₀ : ℝ := a + σ * (k_z : ℝ)
    have hU_sub : (fun y => y + !₂[0, s₀]) '' U0_u ⊆ endStrip c_cut := by
      rintro _ ⟨y, hy, rfl⟩
      show c_cut < (y + !₂[0, s₀]) 1
      have : (y + !₂[0, s₀]) 1 = y 1 + s₀ := rfl
      rw [this]; dsimp only [s₀]; linarith [hy.2.2.1, hS k_z hk_z]
    have hU_open : IsOpen ((fun y => y + !₂[0, s₀]) '' U0_u) :=
      (Homeomorph.addRight !₂[0, s₀]).isOpenMap _ isOpen_U0_u
    have hB_sub : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ s₀ - 1 < y 1 ∧ y 1 < s₀ + 2} ⊆
        endPeriod c_cut := fun y hy => ⟨hy.1, hy.2.1, by dsimp only [s₀] at hy; linarith [hy.2.2.1, hS k_z hk_z]⟩
    have hjet : HasChartWeakJet U0_u m 2 (fun y => g (y + !₂[0, s₀]) i)
        (fun ab y => G i ab (y + !₂[0, s₀])) := fun ab hab => by
      have hG_box := chartWeakDerivMulti_translate isOpen_U0_u !₂[0, s₀] ab
        (word_restrict_u hU_open (isOpen_endStrip c_cut) hU_sub ab _ _ (hG i ab hab).1)
      have hmp : MeasurePreserving (fun y : PlaneCoord => y + !₂[0, s₀])
          (volume.restrict U0_u) (volume.restrict ((fun y => y + !₂[0, s₀]) '' U0_u)) := by
        have := (measurePreserving_add_right volume !₂[0, s₀]).restrict_preimage_emb
          (Homeomorph.addRight !₂[0, s₀]).measurableEmbedding
          ((fun y => y + !₂[0, s₀]) '' U0_u)
        rwa [Set.preimage_image_eq U0_u (add_left_injective _)] at this
      refine ⟨hG_box,
        ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hU_sub le_rfl)).comp_measurePreserving hmp, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hrew : (∫⁻ y in U0_u, ‖G i ab (y + !₂[0, s₀])‖ₑ ^ (2 : ℝ)) =
          ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, s₀])) ^ 2) := by
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      rw [hrew]
      have hlt : (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2)) < ⊤ := by
        have h0 : (∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2)) =
            ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) := by
          simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
        rw [h0]
        exact lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => zero_le _) hab).trans
          (Finset.single_le_sum
            (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * 0 * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i))) hfin
      exact (lt_of_le_of_lt ((lintegral_U0_u_real_shift_le_band
        (fun y => by simp only [(hG i ab hab).2.1 y]) s₀).trans
        (mul_le_mul_left' (lintegral_mono_set hB_sub) 3))
        (ENNReal.mul_lt_top (by norm_num) hlt)).ne
    unfold chartSobolevENorm
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]; norm_num
    unfold chartSobolevNormPow
    refine (iInf_le_of_le (fun ab y => G i ab (y + !₂[0, s₀])) (iInf_le _ hjet)).trans ?_
    unfold chartJetNormPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ab hab => ?_
    dsimp only; rw [h2]
    have hrew : (∫⁻ y in U0_u, ((‖G i ab (y + !₂[0, s₀])‖₊ : ℝ≥0∞) ^ (2 : ℝ))) =
        ∫⁻ y in U0_u, ENNReal.ofReal ((G i ab (y + !₂[0, s₀])) ^ 2) := by
      refine lintegral_congr fun y => ?_
      change ‖G i ab (y + !₂[0, s₀])‖ₑ ^ (2 : ℝ) = _
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, sq_abs]
    rw [hrew]
    exact lintegral_U0_u_real_shift_le_band (fun y => by simp only [(hG i ab hab).2.1 y]) s₀
  have hoverlap : ∀ i : Fin n, ∀ ab ∈ chartMultiIndices m,
      (∑ k_z ∈ S_Z,
        ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧
            a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2},
          ENNReal.ofReal ((G i ab y) ^ 2)) ≤
      3 * ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) := by
    intro i ab hab
    have hind : ∀ k_z ∈ S_Z,
        (∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧
            a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2},
          ENNReal.ofReal ((G i ab y) ^ 2)) =
        ∫⁻ y in endPeriod c_cut,
          ({y : PlaneCoord | a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2}).indicator
            (fun y => ENNReal.ofReal ((G i ab y) ^ 2)) y := fun k_z hk_z => by
      have hm_band : MeasurableSet
          {y : PlaneCoord | a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2} :=
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)).measurableSet
      rw [lintegral_indicator hm_band, Measure.restrict_restrict hm_band]
      congr 1; congr 1; ext y; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, endPeriod]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h3, h4⟩, h1, h2, by linarith [hS k_z hk_z]⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4, _⟩; exact ⟨h3, h4, h1, h2⟩
    rw [Finset.sum_congr rfl hind, ← lintegral_finset_sum' _ fun k_z hk_z => ?_]
    swap
    · have hm_band : MeasurableSet
          {y : PlaneCoord | a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2} :=
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)).measurableSet
      exact ((((hG i ab hab).2.2.mono_measure (Seminorm.restrict_endPeriod_le c_cut)).aemeasurable.pow_const 2).ennreal_ofReal).indicator hm_band
    rw [← lintegral_const_mul' 3 _ (by norm_num)]
    refine lintegral_mono fun y => ?_
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
    have hcard : (S_Z.filter fun k_z : ℤ =>
        a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2).card ≤ 3 := by
      rcases hσ with rfl | rfl
      · set t : ℝ := y 1 - a
        have hsub : (S_Z.filter fun k_z : ℤ =>
            a + (1 : ℝ) * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + (1 : ℝ) * (k_z : ℝ) + 2) ⊆
            Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1) := by
          intro k_z hk_z
          have h := (Finset.mem_filter.mp hk_z).2
          have hfl1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
          have hfl2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
          have hkt : t - 2 < (k_z : ℝ) ∧ (k_z : ℝ) < t + 1 := by
            dsimp only [t]; constructor <;> linarith
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · have : (⌊t⌋ - 2 : ℤ) < k_z := by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
            omega
          · have : k_z < (⌊t⌋ + 2 : ℤ) := by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
            omega
        calc (S_Z.filter fun k_z : ℤ =>
                a + (1 : ℝ) * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + (1 : ℝ) * (k_z : ℝ) + 2).card
            ≤ (Finset.Icc (⌊t⌋ - 1) (⌊t⌋ + 1)).card := Finset.card_le_card hsub
          _ = 3 := by rw [Int.card_Icc]; omega
      · set t : ℝ := a - y 1
        have hsub : (S_Z.filter fun k_z : ℤ =>
            a + (-1 : ℝ) * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + (-1 : ℝ) * (k_z : ℝ) + 2) ⊆
            Finset.Icc ⌊t⌋ (⌊t⌋ + 2) := by
          intro k_z hk_z
          have h := (Finset.mem_filter.mp hk_z).2
          have hfl1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
          have hfl2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
          have hkt : t - 1 < (k_z : ℝ) ∧ (k_z : ℝ) < t + 2 := by
            dsimp only [t]; constructor <;> linarith
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · have : (⌊t⌋ - 1 : ℤ) < k_z := by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
            omega
          · have : k_z < (⌊t⌋ + 3 : ℤ) := by rw [← Int.cast_lt (R := ℝ)]; push_cast; linarith
            omega
        calc (S_Z.filter fun k_z : ℤ =>
                a + (-1 : ℝ) * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + (-1 : ℝ) * (k_z : ℝ) + 2).card
            ≤ (Finset.Icc ⌊t⌋ (⌊t⌋ + 2)).card := Finset.card_le_card hsub
          _ = 3 := by rw [Int.card_Icc]; omega
    have hsum_ind : (∑ k_z ∈ S_Z,
        ({z : PlaneCoord | a + σ * (k_z : ℝ) - 1 < z 1 ∧ z 1 < a + σ * (k_z : ℝ) + 2}).indicator
          (fun z => ENNReal.ofReal ((G i ab z) ^ 2)) y) =
        ((S_Z.filter fun k_z : ℤ =>
          a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2).card : ℝ≥0∞) *
          ENNReal.ofReal ((G i ab y) ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not S_Z
        (fun k_z : ℤ => a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2)]
      have h0 : (∑ k_z ∈ S_Z.filter (fun k_z : ℤ =>
          ¬(a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2)),
          ({z : PlaneCoord | a + σ * (k_z : ℝ) - 1 < z 1 ∧ z 1 < a + σ * (k_z : ℝ) + 2}).indicator
            (fun z => ENNReal.ofReal ((G i ab z) ^ 2)) y) = 0 :=
        Finset.sum_eq_zero fun k_z hk_z =>
          Set.indicator_of_not_mem (show y ∉ {z : PlaneCoord |
            a + σ * (k_z : ℝ) - 1 < z 1 ∧ z 1 < a + σ * (k_z : ℝ) + 2}
            from (Finset.mem_filter.mp hk_z).2) _
      have h1 : (∑ k_z ∈ S_Z.filter (fun k_z : ℤ =>
          a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2),
          ({z : PlaneCoord | a + σ * (k_z : ℝ) - 1 < z 1 ∧ z 1 < a + σ * (k_z : ℝ) + 2}).indicator
            (fun z => ENNReal.ofReal ((G i ab z) ^ 2)) y) =
          ∑ _k_z ∈ S_Z.filter (fun k_z : ℤ =>
            a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2),
            ENNReal.ofReal ((G i ab y) ^ 2) :=
        Finset.sum_congr rfl fun k_z hk_z =>
          Set.indicator_of_mem (show y ∈ {z : PlaneCoord |
            a + σ * (k_z : ℝ) - 1 < z 1 ∧ z 1 < a + σ * (k_z : ℝ) + 2}
            from (Finset.mem_filter.mp hk_z).2) _
      rw [h0, add_zero, h1, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ind]
    exact mul_le_mul_right' (by exact_mod_cast hcard) _
  have hsum_enn : (∑ k_z ∈ S_Z, ∑ i : Fin n,
      (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)) ^ 2) ≤
      9 * (Seminorm.jetQ m 0 c_cut G) ^ 2 := by
    calc (∑ k_z ∈ S_Z, ∑ i : Fin n,
            (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)) ^ 2)
        ≤ ∑ k_z ∈ S_Z, ∑ i : Fin n,
            3 * ∑ ab ∈ chartMultiIndices m,
              ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧
                  a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2},
                ENNReal.ofReal ((G i ab y) ^ 2) :=
          Finset.sum_le_sum fun k_z hk_z => Finset.sum_le_sum fun i _ => hbox_i k_z hk_z i
      _ = 3 * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, ∑ k_z ∈ S_Z,
            ∫⁻ y in {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧
                a + σ * (k_z : ℝ) - 1 < y 1 ∧ y 1 < a + σ * (k_z : ℝ) + 2},
              ENNReal.ofReal ((G i ab y) ^ 2) := by
          simp_rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ 3 * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            3 * ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) :=
          mul_le_mul_left' (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab hab => hoverlap i ab hab) 3
      _ = 9 * ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod c_cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * 0 * y 1)) := by
          simp_rw [← Finset.mul_sum]; rw [← mul_assoc]; norm_num
      _ = 9 * (Seminorm.jetQ m 0 c_cut G) ^ 2 := by
          rw [← Seminorm.floerTailJetPow_eq hG]; rfl
  have hfin_box : ∀ k_z ∈ S_Z, ∀ i : Fin n,
      (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)) ^ 2 ≠ ⊤ := fun k_z hk_z i => by
    have hle : (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)) ^ 2 ≤
        9 * (Seminorm.jetQ m 0 c_cut G) ^ 2 :=
      ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (s := S_Z)
          (f := fun k_z : ℤ => ∑ i : Fin n,
            (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)) ^ 2)
          (fun _ _ => zero_le _) hk_z)).trans hsum_enn
    exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hQ_ne_top.lt_top 2))).ne
  have hcs : ∀ k_z ∈ S_Z,
      (∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)).toReal) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)).toReal ^ 2 := by
    intro k_z _
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)).toReal)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using h
  calc (∑ k_z ∈ S_Z,
          (∑ i : Fin n, (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)).toReal) ^ 2)
      ≤ ∑ k_z ∈ S_Z,
          (n : ℝ) * ∑ i : Fin n,
            (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)).toReal ^ 2 :=
        Finset.sum_le_sum hcs
    _ = (n : ℝ) * ∑ k_z ∈ S_Z, ∑ i : Fin n,
          (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)).toReal ^ 2 := by
        rw [← Finset.mul_sum]
    _ = (n : ℝ) * (∑ k_z ∈ S_Z, ∑ i : Fin n,
          (chartSobolevENorm U0_u m 2 (fun y => g (y + !₂[0, a + σ * (k_z : ℝ)]) i)) ^ 2).toReal := by
        congr 1
        rw [ENNReal.toReal_sum fun k_z hk_z => ENNReal.sum_ne_top.2 fun i _ => hfin_box k_z hk_z i]
        refine Finset.sum_congr rfl fun k_z hk_z => ?_
        rw [ENNReal.toReal_sum fun i _ => hfin_box k_z hk_z i]
        exact Finset.sum_congr rfl fun i _ => (ENNReal.toReal_pow _ _).symm
    _ ≤ (n : ℝ) * (9 * (Seminorm.jetQ m 0 c_cut G) ^ 2).toReal :=
        mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hQ_ne_top)) hsum_enn)
          (Nat.cast_nonneg n)
    _ = 9 * (n : ℝ) * (Seminorm.jetQ m 0 c_cut G).toReal ^ 2 := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_pow]; norm_num; ring

/-- `refShift (1 / 2)` (`(t, s) ↦ (t, 1 - s)`) preserves `chartSobolevENorm` on `U0_u` and `V0_u`. -/
theorem chartSobolevENorm_comp_refShift_half {U : Set PlaneCoord} (hU : IsOpen U)
    (hU_symm : refShift (1 / 2) '' U = U) {m : ℕ} {f : PlaneCoord → ℝ} :
    (IsChartSobolev U m 2 (fun y => f (refShift (1 / 2) y)) ↔ IsChartSobolev U m 2 f) ∧
    chartSobolevENorm U m 2 (fun y => f (refShift (1 / 2) y)) = chartSobolevENorm U m 2 f := by
  let refLin : PlaneCoord →L[ℝ] PlaneCoord :=
    ContinuousLinearMap.id ℝ PlaneCoord -
      (2 : ℝ) • ((EuclideanSpace.proj (1 : Fin 2)).smulRight (planeDir 1))
  have href_eq : refShift (1 / 2) = fun y => refLin y + planeDir 1 := by
    funext y; ext i; fin_cases i
    · simp [refShift_zero, refLin, planeDir]
    · simp [refShift_one, refLin, planeDir]; ring
  have href_cd : ContDiff ℝ ∞ (refShift (1 / 2)) := by
    rw [href_eq]; exact refLin.contDiff.add contDiff_const
  have href_fd : ∀ x, fderiv ℝ (refShift (1 / 2)) x = refLin := fun x => by
    rw [href_eq, fderiv_add_const, refLin.fderiv]
  have hfd0 : ∀ x, fderiv ℝ (refShift (1 / 2)) x (planeDir 0) = (1 : ℝ) • planeDir 0 := fun x => by
    rw [href_fd x]; ext i; fin_cases i <;> simp [refLin, planeDir]
  have hfd1 : ∀ x, fderiv ℝ (refShift (1 / 2)) x (planeDir 1) = (-1 : ℝ) • planeDir 1 := fun x => by
    rw [href_fd x]; ext i; fin_cases i <;> simp [refLin, planeDir] <;> norm_num
  have hpre : refShift (1 / 2) ⁻¹' U = U := by
    ext y; simp only [Set.mem_preimage]
    conv_rhs => rw [← hU_symm]
    exact ⟨fun hy => ⟨refShift (1 / 2) y, hy, refShift_invol (1 / 2) y⟩,
      fun ⟨z, hz, heq⟩ => by rw [← heq, refShift_invol (1 / 2)]; exact hz⟩
  have hmp : MeasurePreserving (refShift (1 / 2)) (volume.restrict U) (volume.restrict U) := by
    have h := (refShift_measurePreserving (1 / 2)).restrict_preimage_emb
      (refShift_measurableEmbedding (1 / 2)) U
    rwa [hpre] at h
  have hloc_comp : ∀ {p : PlaneCoord → ℝ}, LocallyIntegrableOn p U volume →
      LocallyIntegrableOn (fun y => p (refShift (1 / 2) y)) U volume := fun {p} hp x hx => by
    have hx' : refShift (1 / 2) x ∈ U := by
      rw [← hU_symm]; exact ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hInt⟩ := hp (refShift (1 / 2) x) hx'
    have hpre_mem : refShift (1 / 2) ⁻¹' s ∈ 𝓝[U] x := by
      have hcont : ContinuousWithinAt (refShift (1 / 2)) U x :=
        href_cd.continuous.continuousWithinAt
      have hmaps : Set.MapsTo (refShift (1 / 2)) U U := fun y hy => by
        rw [← hU_symm]; exact ⟨y, hy, rfl⟩
      exact hcont.tendsto_nhdsWithin hmaps hs
    refine ⟨refShift (1 / 2) ⁻¹' s, hpre_mem, ?_⟩
    exact ((refShift_measurePreserving (1 / 2)).integrableOn_comp_preimage
      (refShift_measurableEmbedding (1 / 2)) (s := s) (f := p)).mpr hInt
  have h1 : ∀ (v : PlaneCoord) (σ : ℝ), (∀ x, fderiv ℝ (refShift (1 / 2)) x v = σ • v) → σ ^ 2 = 1 →
      ∀ {p q : PlaneCoord → ℝ}, chartWeakDeriv U v p q →
        chartWeakDeriv U v (fun y => p (refShift (1 / 2) y)) (fun y => σ * q (refShift (1 / 2) y)) := by
    intro v σ hfd hσ2 p q hd
    refine ⟨hloc_comp hd.1,
      fun x hx => let ⟨s, hs, hInt⟩ := hloc_comp hd.2.1 x hx; ⟨s, hs, hInt.const_mul σ⟩,
      fun φ hφ => ?_⟩
    let ψ : PlaneCoord → ℝ := fun y => φ (refShift (1 / 2) y)
    have hψ_cd : ∀ k' : ℕ, ContDiff ℝ k' ψ := fun k' =>
      (hφ.1 k').comp (href_cd.of_le (mod_cast le_top))
    have href_coe : ((refShiftIso (1 / 2)).toHomeomorph : PlaneCoord → PlaneCoord) = refShift (1 / 2) := rfl
    have hψ_supp : tsupport ψ ⊆ U := by
      have hsub : Function.support ψ = ((refShiftIso (1 / 2)).toHomeomorph) ⁻¹' Function.support φ := rfl
      rw [tsupport, hsub, ← (refShiftIso (1 / 2)).toHomeomorph.preimage_closure]
      intro y hy
      have hmem : refShift (1 / 2) y ∈ U := hφ.2.2 hy
      rw [← hU_symm]
      exact ⟨refShift (1 / 2) y, hmem, refShift_invol (1 / 2) y⟩
    have hψ_cpct : HasCompactSupport ψ := by
      have hsub0 : Function.support ψ = ((refShiftIso (1 / 2)).toHomeomorph) ⁻¹' Function.support φ := rfl
      have hsub : tsupport ψ = ((refShiftIso (1 / 2)).toHomeomorph) ⁻¹' tsupport φ := by
        rw [tsupport, tsupport, hsub0, ← (refShiftIso (1 / 2)).toHomeomorph.preimage_closure]
      rw [HasCompactSupport, hsub]
      exact (refShiftIso (1 / 2)).toHomeomorph.isCompact_preimage.mpr hφ.2.1
    have hψ : IsChartTestFunction U ψ := ⟨hψ_cd, hψ_cpct, hψ_supp⟩
    have hstep := hd.2.2 ψ hψ
    have hfd_ψ : ∀ y : PlaneCoord, fderiv ℝ ψ y v = σ * fderiv ℝ φ (refShift (1 / 2) y) v := fun y => by
      have hc : fderiv ℝ ψ y = (fderiv ℝ φ (refShift (1 / 2) y)).comp (fderiv ℝ (refShift (1 / 2)) y) :=
        fderiv_comp y (((hφ.1 1).differentiable (by simp)) _) (href_cd.differentiable (by simp) _)
      rw [hc, ContinuousLinearMap.comp_apply, hfd y, _root_.map_smul, smul_eq_mul]
    have hL : (∫ y in U, p (refShift (1 / 2) y) * fderiv ℝ φ y v) =
        σ * ∫ y in U, p y * fderiv ℝ ψ y v := by
      have hchg := hmp.integral_comp (refShift_measurableEmbedding (1 / 2))
        (fun y => p y * fderiv ℝ ψ y v)
      rw [← hchg, ← integral_mul_left]
      refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
      rw [hfd_ψ (refShift (1 / 2) y), refShift_invol (1 / 2) y]
      have : σ * (p (refShift (1 / 2) y) * (σ * fderiv ℝ φ y v)) =
          σ ^ 2 * (p (refShift (1 / 2) y) * fderiv ℝ φ y v) := by ring
      rw [this, hσ2, one_mul]
    have hR : (∫ y in U, (σ * q (refShift (1 / 2) y)) * φ y) =
        σ * ∫ y in U, q y * ψ y := by
      have hchg := hmp.integral_comp (refShift_measurableEmbedding (1 / 2))
        (fun y => q y * ψ y)
      rw [← hchg, ← integral_mul_left]
      refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
      simp only [ψ, refShift_invol (1 / 2) y]; ring
    rw [hL, hR, hstep]; ring
  have hjet_map : ∀ {p : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ},
      HasChartWeakJet U m 2 p G →
      HasChartWeakJet U m 2 (fun y => p (refShift (1 / 2) y))
        (fun ab y => (-1 : ℝ) ^ ab.2 * G ab (refShift (1 / 2) y)) ∧
      chartJetNormPow U m 2 (fun ab y => (-1 : ℝ) ^ ab.2 * G ab (refShift (1 / 2) y)) =
        chartJetNormPow U m 2 G := by
    intro p G hG
    have hwk : ∀ ab ∈ chartMultiIndices m,
        chartWeakDerivMulti U ab (fun y => p (refShift (1 / 2) y))
          (fun y => (-1 : ℝ) ^ ab.2 * G ab (refShift (1 / 2) y)) := by
      intro ab hab
      have h := (hG ab hab).1
      unfold chartWeakDerivMulti at h ⊢
      rcases ab with ⟨a, b⟩
      dsimp only at h ⊢
      have hrec : ∀ a' b' : ℕ, ∀ {g : PlaneCoord → ℝ},
          chartWeakDerivWord U (List.replicate a' (planeDir 0) ++ List.replicate b' (planeDir 1)) p g →
          chartWeakDerivWord U (List.replicate a' (planeDir 0) ++ List.replicate b' (planeDir 1))
            (fun y => p (refShift (1 / 2) y)) (fun y => (-1 : ℝ) ^ b' * g (refShift (1 / 2) y)) := by
        intro a'
        induction a' with
        | zero =>
          intro b'
          induction b' with
          | zero => intro g hg; simpa using hmp.quasiMeasurePreserving.ae hg
          | succ b' ihb =>
            intro g ⟨h', hh', hd⟩
            refine ⟨fun y => (-1 : ℝ) ^ b' * h' (refShift (1 / 2) y), ihb hh', ?_⟩
            have hstep := h1 (planeDir 1) (-1) hfd1 (by norm_num) hd
            have hsc := Seminorm.weakDeriv_smul (U := U) (v := planeDir 1) ((-1 : ℝ) ^ b') hstep
            convert hsc using 1
            funext y; simp [pow_succ]
        | succ a' iha =>
          intro b' g ⟨h', hh', hd⟩
          refine ⟨fun y => (-1 : ℝ) ^ b' * h' (refShift (1 / 2) y), iha b' hh', ?_⟩
          have hstep := h1 (planeDir 0) 1 hfd0 (by norm_num) hd
          have hsc := Seminorm.weakDeriv_smul (U := U) (v := planeDir 0) ((-1 : ℝ) ^ b') hstep
          simpa using hsc
      exact hrec a b h
    have hjet : HasChartWeakJet U m 2 (fun y => p (refShift (1 / 2) y))
        (fun ab y => (-1 : ℝ) ^ ab.2 * G ab (refShift (1 / 2) y)) := fun ab hab => by
      refine ⟨hwk ab hab,
        ((hG ab hab).2.1.comp_measurePreserving hmp).const_mul _, ?_⟩
      have hlp : eLpNorm (fun y => (-1 : ℝ) ^ ab.2 * G ab (refShift (1 / 2) y)) 2 (volume.restrict U) =
          eLpNorm (G ab) 2 (volume.restrict U) := by
        change eLpNorm (((-1 : ℝ) ^ ab.2) • (G ab ∘ refShift (1 / 2))) 2 (volume.restrict U) = _
        rw [eLpNorm_const_smul, show ‖(-1 : ℝ) ^ ab.2‖ₑ = 1 by simp, one_mul,
          eLpNorm_comp_measurePreserving (hG ab hab).2.1 hmp]
      rw [hlp]; exact (hG ab hab).2.2
    refine ⟨hjet, ?_⟩
    unfold chartJetNormPow
    refine Finset.sum_congr rfl fun ab hab => ?_
    have heq : (fun y => ((‖(-1 : ℝ) ^ ab.2 * G ab (refShift (1 / 2) y)‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)) =
        fun y => ((‖G ab (refShift (1 / 2) y)‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) := by
      funext y; simp [nnnorm_mul, nnnorm_pow]
    rw [heq]
    exact hmp.lintegral_comp_emb (refShift_measurableEmbedding (1 / 2))
      (fun x => ((‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal))
  have hle : ∀ p : PlaneCoord → ℝ,
      chartSobolevENorm U m 2 (fun y => p (refShift (1 / 2) y)) ≤ chartSobolevENorm U m 2 p := fun p => by
    unfold chartSobolevENorm chartSobolevNormPow
    refine ENNReal.rpow_le_rpow (le_iInf fun G => le_iInf fun hG => ?_) (by norm_num)
    exact (iInf_le_of_le (fun ab y => (-1 : ℝ) ^ ab.2 * G ab (refShift (1 / 2) y))
      (iInf_le _ (hjet_map hG).1)).trans_eq (hjet_map hG).2
  refine ⟨⟨fun ⟨G, hG⟩ => ?_, fun ⟨G, hG⟩ => ⟨_, (hjet_map hG).1⟩⟩, le_antisymm (hle f) ?_⟩
  · have h := (hjet_map hG).1
    have heq : (fun y => f (refShift (1 / 2) (refShift (1 / 2) y))) = f :=
      funext fun y => by rw [refShift_invol]
    rw [heq] at h; exact ⟨_, h⟩
  · have h := hle (fun y => f (refShift (1 / 2) y))
    have heq : (fun y => f (refShift (1 / 2) (refShift (1 / 2) y))) = f :=
      funext fun y => by rw [refShift_invol]
    rwa [heq] at h

theorem U0_u_refShift_half : refShift (1 / 2) '' U0_u = U0_u := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨by simpa [refShift_zero] using hz.1, by simpa [refShift_zero] using hz.2.1,
      by rw [refShift_one]; linarith [hz.2.2.2], by rw [refShift_one]; linarith [hz.2.2.1]⟩
  · intro hy
    refine ⟨refShift (1 / 2) y, ⟨by simpa [refShift_zero] using hy.1, by simpa [refShift_zero] using hy.2.1,
      by rw [refShift_one]; linarith [hy.2.2.2], by rw [refShift_one]; linarith [hy.2.2.1]⟩,
      refShift_invol (1 / 2) y⟩

theorem V0_u_refShift_half : refShift (1 / 2) '' V0_u = V0_u := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨by simpa [refShift_zero] using hz.1, by simpa [refShift_zero] using hz.2.1,
      by rw [refShift_one]; linarith [hz.2.2.2], by rw [refShift_one]; linarith [hz.2.2.1]⟩
  · intro hy
    refine ⟨refShift (1 / 2) y, ⟨by simpa [refShift_zero] using hy.1, by simpa [refShift_zero] using hy.2.1,
      by rw [refShift_one]; linarith [hy.2.2.2], by rw [refShift_one]; linarith [hy.2.2.1]⟩,
      refShift_invol (1 / 2) y⟩

end RealUnitBox

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg
end
