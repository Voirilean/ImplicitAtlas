import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion.Operator

/-!
# Density of the target inclusion

A target element is approximated by cutting off the bubble ends far out and pushing the result to
the disc along the section of the holomorphic parameter.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (weakPullback HasSmoothChartInverse)
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (lintegral_nnnorm_rpow_eq)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_congr extWd_unique extMem_idx extWord_append)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (deriv_restrict)
open scoped ENNReal Topology ContDiff Matrix

variable (dir : EndDirection) (N : ℝ)

/-! ### Cutoffs -/

/-- The smooth step in the longitudinal distance, `0` before `R` and `1` after `R + 1`. -/
def tailFn (R : ℝ) (y : PlaneCoord) : ℝ := Real.smoothTransition ((dir.region N).distance y - R)

/-- The complementary cutoff. -/
def cut (R : ℝ) (y : PlaneCoord) : ℝ := 1 - tailFn dir N R y

theorem contDiff_distance : ContDiff ℝ ∞ (fun y => (dir.region N).distance y) := by
  have e : (fun y => (dir.region N).distance y) = fun y => dir.outwardSign * (y 1 - N) :=
    funext fun y => distance_eq dir N y
  rw [e]
  exact contDiff_const.mul ((contDiff_coord 1).sub contDiff_const)

theorem contDiff_tailFn (R : ℝ) : ContDiff ℝ ∞ (tailFn dir N R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_distance dir N).sub contDiff_const)

theorem contDiff_cut (R : ℝ) : ContDiff ℝ ∞ (cut dir N R) :=
  contDiff_const.sub (contDiff_tailFn dir N R)

theorem tailFn_eq_zero {R : ℝ} {y : PlaneCoord} (h : (dir.region N).distance y ≤ R) :
    tailFn dir N R y = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_eq_one {R : ℝ} {y : PlaneCoord} (h : (dir.region N).distance y ≤ R) :
    cut dir N R y = 1 := by rw [cut, tailFn_eq_zero dir N h, sub_zero]

theorem cut_eq_zero {R : ℝ} {y : PlaneCoord} (h : R + 1 ≤ (dir.region N).distance y) :
    cut dir N R y = 0 := by
  rw [cut, tailFn, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem cut_add (R : ℝ) (y : PlaneCoord) : cut dir N R (y + planeDir 0) = cut dir N R y := by
  rw [cut, cut, tailFn, tailFn, distance_add]

theorem periodic_redPeriod {α : Type*} {f : PlaneCoord → α} (h : ∀ y, f (y + planeDir 0) = f y)
    (y : PlaneCoord) : f (redPeriod y) = f y := by
  have hp : Function.Periodic f (planeDir 0) := h
  rw [redPeriod, Int.cast_smul_eq_zsmul]
  exact hp.sub_zsmul_eq _

theorem exists_iteratedDeriv_smoothTransition_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv m Real.smoothTransition t‖ ≤ C := by
  cases m with
  | zero =>
    refine ⟨1, zero_le_one, fun t => ?_⟩
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  | succ m =>
    have hd : HasCompactSupport (deriv Real.smoothTransition) := by
      refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      obtain h | h := ht
      · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds h] with s hs
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
        rw [e.deriv_eq, deriv_const]
      · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds h] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [e.deriv_eq, deriv_const]
    have hs : ∀ m : ℕ, HasCompactSupport (iteratedDeriv (m + 1) Real.smoothTransition) := by
      intro m
      induction m with
      | zero => rwa [zero_add, iteratedDeriv_one]
      | succ m ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv
    have hc : Continuous (iteratedDeriv (m + 1) Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ((m + 1 : ℕ) : ℕ∞))).continuous_iteratedDeriv (m + 1)
        (by exact_mod_cast le_rfl)
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (hs m)
    exact ⟨max C 0, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩

/-- A bound for all derivatives up to order `n`. -/
def DerK (U : Set PlaneCoord) (n : ℕ) (K : ℝ) (a : PlaneCoord → ℝ) : Prop :=
  ∀ m ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ m a x‖ ≤ K

/-- The derivatives of the tail step are bounded independently of its position. -/
theorem exists_derK_tail (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, DerK univ n K (tailFn dir N R) := by
  choose C hC0 hC using exists_iteratedDeriv_smoothTransition_bound
  set L : PlaneCoord →L[ℝ] ℝ := dir.outwardSign • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) with hL
  refine ⟨∑ m ∈ Finset.range (n + 1), C m * ‖L‖ ^ m,
    Finset.sum_nonneg fun m _ => mul_nonneg (hC0 m) (pow_nonneg (norm_nonneg _) _),
    fun R m hm x _ => ?_⟩
  set c : ℝ := -(dir.outwardSign * N) - R with hc
  set g : ℝ → ℝ := fun t => Real.smoothTransition (t + c) with hg
  have e : tailFn dir N R = g ∘ L := by
    funext y
    have hLy : L y = dir.outwardSign * y 1 := rfl
    simp only [tailFn, Function.comp_apply, hg, hLy, hc, distance_eq]
    congr 1
    ring
  have hsm : ContDiff ℝ (m : WithTop ℕ∞) g :=
    (Real.smoothTransition.contDiff (n := (m : ℕ∞))).comp (contDiff_id.add contDiff_const)
  have h1 : ‖iteratedFDeriv ℝ m (tailFn dir N R) x‖ ≤ C m * ‖L‖ ^ m := by
    rw [e, L.iteratedFDeriv_comp_right hsm x le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
    have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := Real.smoothTransition) m c (L x)
    rw [show g = fun t => Real.smoothTransition (t + c) from rfl, h2,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC m _
  exact h1.trans (Finset.single_le_sum (f := fun m => C m * ‖L‖ ^ m)
    (fun m _ => mul_nonneg (hC0 m) (pow_nonneg (norm_nonneg _) _))
    (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))

theorem derK_dir {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ} {n : ℕ} {K : ℝ}
    (ha : SmoothOnAll U a) (h : DerK U (n + 1) K a) (i : Fin 2) :
    DerK U n K (fun x => fderiv ℝ a x (planeDir i)) := by
  intro m hm x hx
  have hc : ContDiffAt ℝ m (fderiv ℝ a) x :=
    ((ha (m + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).contDiffAt (hU.mem_nhds hx)
  refine (norm_iteratedFDeriv_clm_apply_const (c := planeDir i) hc le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have e : ‖(planeDir i : PlaneCoord)‖ = 1 := by simp [planeDir]
  rw [e, one_mul]
  exact h (m + 1) (by omega) x hx

theorem derK_step {U : Set PlaneCoord} (hU : IsOpen U) {i : Fin 2} {e : ℕ × ℕ → ℕ × ℕ}
    {L : List (LeibnizTerm)} {n : ℕ} {K : ℝ} (hs : ∀ t ∈ L, SmoothOnAll U t.1)
    (hL : ∀ t ∈ L, DerK U (n + 1) K t.1) :
    ∀ t ∈ stepTerms (planeDir i) e L, DerK U n K t.1 := by
  intro t ht
  simp only [stepTerms, List.mem_append, List.mem_map] at ht
  obtain ⟨s, hs', rfl⟩ | ⟨s, hs', rfl⟩ := ht
  · exact fun m hm => hL s hs' m (by omega)
  · exact derK_dir hU (hs s hs') (hL s hs') i

theorem derK_termsY {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ} {K : ℝ}
    (ha : SmoothOnAll U a) (j : ℕ) :
    ∀ n, DerK U (n + j) K a → ∀ t ∈ termsY a j, DerK U n K t.1 := by
  induction j with
  | zero =>
    intro n h t ht
    simp only [termsY, List.mem_singleton] at ht
    subst ht
    exact h
  | succ j ih =>
    intro n h
    have h' : DerK U (n + 1 + j) K a := by
      rwa [show n + 1 + j = n + (j + 1) by omega]
    exact derK_step hU (smooth_termsY hU ha j) (ih (n + 1) h')

theorem derK_termsXY {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ} {K : ℝ}
    (ha : SmoothOnAll U a) (j i : ℕ) :
    ∀ n, DerK U (n + i + j) K a → ∀ t ∈ termsXY a j i, DerK U n K t.1 := by
  induction i with
  | zero => exact fun n h => derK_termsY hU ha j n h
  | succ i ih =>
    intro n h
    have h' : DerK U (n + 1 + i + j) K a := by
      rwa [show n + 1 + i + j = n + (i + 1) + j by omega]
    exact derK_step hU (smooth_termsXY hU ha j i) (ih (n + 1) h')

theorem length_termsY (a : PlaneCoord → ℝ) (j : ℕ) : (termsY a j).length = 2 ^ j := by
  induction j with
  | zero => simp [termsY]
  | succ j ih =>
    simp only [termsY, stepTerms, List.length_append, List.length_map, ih, pow_succ]
    omega

theorem length_termsXY (a : PlaneCoord → ℝ) (j i : ℕ) :
    (termsXY a j i).length = 2 ^ (i + j) := by
  induction i with
  | zero => simp [termsXY, length_termsY]
  | succ i ih =>
    simp only [termsXY, stepTerms, List.length_append, List.length_map, ih]
    rw [show i + 1 + j = i + j + 1 by omega, pow_succ]
    omega

theorem evalTerms_le (L : List (LeibnizTerm)) {n : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (x : PlaneCoord) (hb : ∀ t ∈ L, |t.1 x| ≤ K) (hi : ∀ t ∈ L, t.2 ∈ chartMultiIndices n)
    (F : ℕ × ℕ → PlaneCoord → ℝ) :
    |evalTerms L F x| ≤ L.length * (K * ∑ cd ∈ chartMultiIndices n, |F cd x|) := by
  induction L with
  | nil => simp [evalTerms]
  | cons t L ih =>
    have h2 := ih (fun s h => hb s (List.mem_cons_of_mem _ h))
      (fun s h => hi s (List.mem_cons_of_mem _ h))
    have h1 : |t.1 x * F t.2 x| ≤ K * ∑ cd ∈ chartMultiIndices n, |F cd x| := by
      rw [abs_mul]
      exact mul_le_mul (hb t (List.mem_cons_self _ _))
        (Finset.single_le_sum (f := fun cd => |F cd x|) (fun _ _ => abs_nonneg _)
          (hi t (List.mem_cons_self _ _))) (abs_nonneg _) hK
    have e : evalTerms (t :: L) F x = t.1 x * F t.2 x + evalTerms L F x := by
      simp [evalTerms]
    rw [e, List.length_cons]
    push_cast
    rw [add_mul, one_mul, add_comm ((L.length : ℝ) * _)]
    exact (abs_add _ _).trans (add_le_add h1 h2)

theorem productJet_uniform {U : Set PlaneCoord} (hU : IsOpen U) {a : PlaneCoord → ℝ}
    (ha : SmoothOnAll U a) {n : ℕ} {K : ℝ} (hK : 0 ≤ K) (h : DerK U n K a) {ab : ℕ × ℕ}
    (hab : ab ∈ chartMultiIndices n) (F : ℕ × ℕ → PlaneCoord → ℝ) {x : PlaneCoord} (hx : x ∈ U) :
    |evalTerms (termsXY a ab.2 ab.1) F x| ≤
      2 ^ n * (K * ∑ cd ∈ chartMultiIndices n, |F cd x|) := by
  have hn := extMem_idx.mp hab
  have hb : ∀ t ∈ termsXY a ab.2 ab.1, |t.1 x| ≤ K := by
    intro t ht
    have h0 : DerK U (0 + ab.1 + ab.2) K a := fun m hm => h m (by omega)
    have h1 := derK_termsXY hU ha ab.2 ab.1 0 h0 t ht 0 le_rfl x hx
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
  have hi : ∀ t ∈ termsXY a ab.2 ab.1, t.2 ∈ chartMultiIndices n := by
    intro t ht
    have h1 := index_termsXY a ab.2 ab.1 t ht
    exact extMem_idx.mpr (by omega)
  refine (evalTerms_le _ hK x hb hi F).trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg hK (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  rw [length_termsXY]
  exact_mod_cast Nat.pow_le_pow_right two_pos hn

/-! ### The tail of a function on the end -/

theorem memLp_sum_abs {μ : Measure PlaneCoord} {n : ℕ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (h : ∀ ab ∈ chartMultiIndices n, Memℒp (G ab) 2 μ) :
    Memℒp (fun y => ∑ cd ∈ chartMultiIndices n, |G cd y|) 2 μ :=
  memℒp_finset_sum _ fun cd hcd => by simpa only [Real.norm_eq_abs] using (h cd hcd).norm

theorem tail_tendsto {m : ℕ} (hm : 1 ≤ m) {w : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasEndWeakJet (dir.region N) m w G) :
    Tendsto (fun R : ℕ => endSobolevNorm (dir.region N) m
      (fun y => tailFn dir N R y * w y)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hder⟩ := exists_derK_tail dir N m
  set μ := volume.restrict (dir.region N).period with hμ
  set S : PlaneCoord → ℝ := fun y => ∑ cd ∈ chartMultiIndices m, |G cd y| with hS
  have hSm : Memℒp S 2 μ := memLp_sum_abs fun ab hab => endJet_memLp hm hG hab
  set B : PlaneCoord → ℝ := fun y => 2 ^ m * (K * S y) with hB
  have hBm : Memℒp B 2 μ := (hSm.const_mul K).const_mul _
  have hSo : IsOpen (stripOf dir N) := isOpen_stripOf dir N
  set H : ℕ → ℕ × ℕ → PlaneCoord → ℝ :=
    fun R ab => evalTerms (termsXY (tailFn dir N R) ab.2 ab.1) G with hH
  have hsm : ∀ (R : ℝ) (U : Set PlaneCoord), SmoothOnAll U (tailFn dir N R) := fun R U k =>
    ((contDiff_tailFn dir N R).of_le (by exact_mod_cast le_top)).contDiffOn
  have haesm : ∀ R : ℕ, ∀ ab ∈ chartMultiIndices m, AEStronglyMeasurable (H R ab) μ := by
    intro R ab hab
    refine AEStronglyMeasurable.mono_measure ?_ (period_le_strip dir N)
    refine evalTerms_aemeasurable hSo.measurableSet _
      (fun t ht => (smooth_termsXY hSo (hsm R _) ab.2 ab.1 t ht 0).continuousOn) G
      fun t ht => ?_
    have h1 := index_termsXY (tailFn dir N R) ab.2 ab.1 t ht
    have h2 := extMem_idx.mp hab
    exact jet_aesm hSo (endJet_word hG) hm (extMem_idx.mpr (by omega))
  have hstrip : ∀ᵐ y ∂μ, y ∈ stripOf dir N :=
    ae_mono (period_le_strip dir N) (ae_restrict_mem hSo.measurableSet)
  have hbound : ∀ R : ℕ, ∀ ab ∈ chartMultiIndices m, ∀ᵐ y ∂μ, ‖H R ab y‖ ≤ ‖B y‖ := by
    intro R ab hab
    filter_upwards [hstrip] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    exact productJet_uniform hSo (hsm R _) hK (fun k hk x _ => hder R k hk x (mem_univ _)) hab G
      hy
  have hjet : ∀ R : ℕ, HasEndWeakJet (dir.region N) m (fun y => tailFn dir N R y * w y) (H R) := by
    intro R ab hab
    refine ⟨IsWordJet.mul hSo (endJet_word hG) (hsm R _) ab hab, ?_⟩
    exact lintegral_sq_lt_top (hBm.of_le (haesm R ab hab) (hbound R ab hab))
  have hzero : ∀ ab ∈ chartMultiIndices m, ∀ y ∈ stripOf dir N, ∀ R : ℕ,
      (dir.region N).distance y < R → H R ab y = 0 := by
    intro ab hab y hy R hR
    set V : Set PlaneCoord := {z | (dir.region N).distance z < R} with hV
    have hVo : IsOpen V := isOpen_lt (dir.region N).continuous_distance continuous_const
    have hV0 : DerK V m 0 (tailFn dir N R) := by
      intro k _ x hx
      have hz : tailFn dir N R =ᶠ[𝓝 x] 0 := by
        filter_upwards [hVo.mem_nhds hx] with z hz
        exact tailFn_eq_zero dir N (le_of_lt hz)
      have hn : x ∉ tsupport (tailFn dir N R) := not_mem_tsupport_iff_eventuallyEq.2 hz
      have h0 : iteratedFDeriv ℝ k (tailFn dir N R) x = 0 := by
        by_contra h
        exact hn (support_iteratedFDeriv_subset k h)
      rw [h0, norm_zero]
    have h := productJet_uniform hVo (hsm R _) le_rfl hV0 hab G (x := y) hR
    rw [zero_mul, mul_zero] at h
    exact abs_nonpos_iff.1 h
  have hlim : ∀ ab ∈ chartMultiIndices m,
      Tendsto (fun R : ℕ => (eLpNorm (H R ab) 2 μ).toReal) atTop (𝓝 0) := by
    intro ab hab
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hI : Tendsto (fun R : ℕ => ∫⁻ y, (‖H R ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ) atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence' (μ := μ)
        (F := fun (R : ℕ) y => (‖H R ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)) (f := fun _ => 0)
        (fun y => (‖B y‖₊ : ℝ≥0∞) ^ (2 : ℝ))
        (fun R => ((haesm R ab hab).aemeasurable.nnnorm.coe_nnreal_ennreal.pow_const _))
        (fun R => by
          filter_upwards [hbound R ab hab] with y hy
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          exact_mod_cast hy)
        (lintegral_sq_lt_top hBm).ne (by
          filter_upwards [hstrip] with y hy
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨M, hM⟩ := exists_nat_gt ((dir.region N).distance y)
          filter_upwards [eventually_ge_atTop M] with R hR
          have h0 : H R ab y = 0 :=
            hzero ab hab y hy R (lt_of_lt_of_le hM (by exact_mod_cast hR))
          rw [h0, nnnorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos (by norm_num)])
      simpa using h
    have hE : Tendsto (fun R : ℕ => eLpNorm (H R ab) 2 μ) atTop (𝓝 0) := by
      have h := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0 |>.comp hI
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
      refine h.congr fun R => ?_
      have e := lintegral_nnnorm_rpow_eq μ exponentTwo (H R ab)
      rw [h2] at e
      simp only [Function.comp_apply]
      rw [e, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
    simpa using h
  have hsum := tendsto_finset_sum (chartMultiIndices m) hlim
  rw [Finset.sum_const_zero] at hsum
  refine squeeze_zero (fun R => endNorm_nonneg _ _ _) (fun R => ?_) hsum
  exact (endNorm_jet (hjet R) (haesm R)).2

/-! ### Pushing compactly supported functions to the disc -/

/-- A periodic `W^{n,2}` function on the strip, vanishing beyond distance `T`, with its jet. -/
structure CutJet (T : ℝ) (n : ℕ) (F : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ) :
    Prop where
  jet : IsWordJet (stripOf dir N) n F G
  mem : ∀ ab ∈ chartMultiIndices n, Memℒp (G ab) 2 (volume.restrict (dir.region N).period)
  meas : ∀ ab ∈ chartMultiIndices n, AEStronglyMeasurable (G ab) (volume.restrict (stripOf dir N))
  per : IsEndPeriodic (dir.region N) F
  van : ∀ᵐ y ∂volume.restrict (stripOf dir N), T < (dir.region N).distance y → F y = 0

variable {dir N}

theorem zero_mem_idx (n : ℕ) : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices n :=
  extMem_idx.mpr (Nat.zero_le n)

theorem CutJet.memLp {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T n F G) :
    Memℒp F 2 (volume.restrict (dir.region N).period) :=
  (h.mem _ (zero_mem_idx n)).ae_eq (ae_mono (period_le_strip dir N) h.jet.ae_zero.symm)

theorem CutJet.aesm {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T n F G) :
    AEStronglyMeasurable F (volume.restrict (stripOf dir N)) :=
  (h.meas _ (zero_mem_idx n)).congr h.jet.ae_zero.symm

theorem word_restrict {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ),
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hVU h
  | _ :: w, f, _, ⟨m, h1, h2⟩ =>
    ⟨m, word_restrict hU hV hVU w f m h1, deriv_restrict hV hU hVU h2⟩

theorem CutJet.entry_per {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T n F G) {ab : ℕ × ℕ}
    (hab : ab ∈ chartMultiIndices n) : IsEndPeriodic (dir.region N) (G ab) :=
  h.jet.periodic (isOpen_stripOf dir N) (planeDir 0) (strip_add dir N) h.per hab

theorem CutJet.entry_van {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T n F G) {ab : ℕ × ℕ}
    (hab : ab ∈ chartMultiIndices n) :
    ∀ᵐ y ∂volume.restrict (stripOf dir N), T < (dir.region N).distance y → G ab y = 0 := by
  set V : Set PlaneCoord := stripOf dir N ∩ {y | T < (dir.region N).distance y} with hV
  have hVo : IsOpen V := (isOpen_stripOf dir N).inter
    (isOpen_lt continuous_const (dir.region N).continuous_distance)
  have hVs : V ⊆ stripOf dir N := inter_subset_left
  have h0 : F =ᵐ[volume.restrict V] fun _ => (0 : ℝ) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVs h.van, ae_restrict_mem hVo.measurableSet]
      with y hy hyV
    exact hy hyV.2
  have h1 : G ab =ᵐ[volume.restrict V] fun _ => (0 : ℝ) :=
    weakWordUnique_ae V hVo _ _ _ _ _ h0
      (word_restrict (isOpen_stripOf dir N) hVo hVs _ _ _ (h.jet ab hab))
      (IsWordJet.zero V n ab hab)
  have h2 := (ae_restrict_iff' hVo.measurableSet).1 h1
  filter_upwards [ae_restrict_of_ae h2, ae_restrict_mem (isOpen_stripOf dir N).measurableSet]
    with y hy hys ht
  exact hy ⟨hys, ht⟩

theorem CutJet.shift {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T (n + 1) F G) (d : Fin 2) :
    CutJet dir N T n (G (unit d)) (fun ab => G (ab + unit d)) where
  jet := h.jet.shift (isOpen_stripOf dir N) d
  mem ab hab := h.mem _ (add_unit_mem hab d)
  meas ab hab := h.meas _ (add_unit_mem hab d)
  per := by
    have hm := add_unit_mem (zero_mem_idx n) d
    rw [show ((0, 0) : ℕ × ℕ) + unit d = unit d from zero_add _] at hm
    exact h.entry_per hm
  van := by
    have hm := add_unit_mem (zero_mem_idx n) d
    rw [show ((0, 0) : ℕ × ℕ) + unit d = unit d from zero_add _] at hm
    exact h.entry_van hm

/-- Smooth periodic coefficients vanishing far out have bounded derivatives. -/
theorem derBdd_of_cut {c : PlaneCoord → ℝ} (hc : ContDiff ℝ ∞ c)
    (hp : ∀ y, c (y + planeDir 0) = c y) (R0 : ℝ)
    (h0 : ∀ y, R0 ≤ (dir.region N).distance y → c y = 0) (n : ℕ) :
    DerBdd (stripOf dir N) (fun _ => 1) n c := by
  have hσ : dir.outwardSign = 1 ∨ dir.outwardSign = -1 := by
    cases dir <;> simp [EndDirection.outwardSign]
  have es : stripOf dir N = {y : PlaneCoord | 0 < dir.outwardSign * (y 1 - N)} := by
    ext y
    rw [mem_strip_iff, distance_eq]
    rfl
  rw [es]
  refine derBdd_of_converges (ℓ := fun _ => 0) hσ contDiff_const (fun _ => rfl)
    (fun m => (hc.of_le (by exact_mod_cast le_top)).contDiffOn) (fun y _ => hp y)
    fun m _ ε hε => ⟨R0 + 1, fun y _ hy => ?_⟩
  have e : (fun z : PlaneCoord => c z - (fun _ => (0 : ℝ)) (z 0)) = c := funext fun z => sub_zero _
  rw [e]
  have hz : c =ᶠ[𝓝 y] 0 := by
    have ho : IsOpen {z : PlaneCoord | R0 < (dir.region N).distance z} :=
      isOpen_lt continuous_const (dir.region N).continuous_distance
    have hy' : R0 < (dir.region N).distance y := by
      rw [distance_eq]
      linarith
    filter_upwards [ho.mem_nhds hy'] with z hz
    exact h0 z (le_of_lt hz)
  have hn : y ∉ tsupport c := not_mem_tsupport_iff_eventuallyEq.2 hz
  have h1 : iteratedFDeriv ℝ m c y = 0 := by
    by_contra h
    exact hn (support_iteratedFDeriv_subset m h)
  rw [h1, norm_zero]
  exact hε.le

theorem CutJet.mul {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T n F G) {c : PlaneCoord → ℝ}
    (hc : ContDiff ℝ ∞ c) (hp : ∀ y, c (y + planeDir 0) = c y)
    (hb : DerBdd (stripOf dir N) (fun _ => 1) n c) :
    CutJet dir N T n (fun y => c y * F y) (fun ab => evalTerms (termsXY c ab.2 ab.1) G) := by
  have hSo : IsOpen (stripOf dir N) := isOpen_stripOf dir N
  have hsm : SmoothOnAll (stripOf dir N) c := fun k =>
    (hc.of_le (by exact_mod_cast le_top)).contDiffOn
  have haesm : ∀ ab ∈ chartMultiIndices n,
      AEStronglyMeasurable (evalTerms (termsXY c ab.2 ab.1) G)
        (volume.restrict (stripOf dir N)) := by
    intro ab hab
    refine evalTerms_aemeasurable hSo.measurableSet _
      (fun t ht => (smooth_termsXY hSo hsm ab.2 ab.1 t ht 0).continuousOn) G fun t ht => ?_
    have h1 := index_termsXY c ab.2 ab.1 t ht
    have h2 := extMem_idx.mp hab
    exact h.meas _ (extMem_idx.mpr (by omega))
  refine ⟨h.jet.mul hSo hsm, fun ab hab => ?_, haesm, ?_, ?_⟩
  · obtain ⟨K, hK, hbd⟩ := productJet_bound hSo (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      hsm n hb hab
    have hS := (memLp_sum_abs h.mem).const_mul K
    refine hS.of_le ((haesm ab hab).mono_measure (period_le_strip dir N)) ?_
    filter_upwards [ae_mono (period_le_strip dir N) (ae_restrict_mem hSo.measurableSet)]
      with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    simpa only [mul_one] using hbd G y hy
  · show ∀ᵐ y ∂volume.restrict (stripOf dir N), c (y + planeDir 0) * F (y + planeDir 0) = c y * F y
    filter_upwards [h.per] with y hy
    rw [hp, hy]
  · filter_upwards [h.van] with y hy ht
    rw [hy ht, mul_zero]

theorem CutJet.add {T : ℝ} {n : ℕ} {F F' G G'} (h : CutJet dir N T n F G)
    (h' : CutJet dir N T n F' G') :
    CutJet dir N T n (fun y => F y + F' y) (fun ab y => G ab y + G' ab y) where
  jet := h.jet.add (isOpen_stripOf dir N) h'.jet
  mem ab hab := (h.mem ab hab).add (h'.mem ab hab)
  meas ab hab := (h.meas ab hab).add (h'.meas ab hab)
  per := by
    show ∀ᵐ y ∂volume.restrict (stripOf dir N),
      F (y + planeDir 0) + F' (y + planeDir 0) = F y + F' y
    filter_upwards [h.per, h'.per] with y h1 h2
    rw [h1, h2]
  van := by
    filter_upwards [h.van, h'.van] with y h1 h2 ht
    rw [h1 ht, h2 ht, add_zero]

theorem CutJet.zero (T : ℝ) (n : ℕ) :
    CutJet dir N T n (fun _ => 0) (fun _ _ => 0) where
  jet := IsWordJet.zero _ n
  mem _ _ := Memℒp.zero'
  meas _ _ := aestronglyMeasurable_const
  per := Eventually.of_forall fun _ => rfl
  van := Eventually.of_forall fun _ _ => rfl

theorem CutJet.sum {α : Type*} {T : ℝ} {n : ℕ} (s : Finset α) {F : α → PlaneCoord → ℝ}
    {G : α → ℕ × ℕ → PlaneCoord → ℝ} (h : ∀ a ∈ s, CutJet dir N T n (F a) (G a)) :
    CutJet dir N T n (fun y => ∑ a ∈ s, F a y) (fun ab y => ∑ a ∈ s, G a ab y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact CutJet.zero T n
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem disc_memLp {f : PlaneCoord → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (stripOf dir N)))
    (h2 : Memℒp f 2 (volume.restrict (dir.region N).period)) :
    Memℒp (fun z => f (sect dir N z)) 2 (volume.restrict bubbleDisc) := by
  have hms : AEStronglyMeasurable (fun z => f (sect dir N z)) (volume.restrict bubbleDisc) :=
    hm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sect dir N)
  refine memLp_of_lintegral_sq hms ?_
  refine lt_of_le_of_lt (lintegral_disc_le dir N _)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have e : ∫⁻ y in box dir N, (‖f (sect dir N (bubbleParam dir N y))‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
      ∫⁻ y in box dir N, (‖f y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    refine setLIntegral_congr_fun (measurableSet_box dir N) (Eventually.of_forall fun y hy => ?_)
    rw [sect_bubbleParam dir N hy]
  rw [e]
  exact lt_of_le_of_lt (lintegral_mono_set (box_subset_period dir N)) (lintegral_sq_lt_top h2)

theorem CutJet.memLp_compact {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T n F G) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKs : K ⊆ stripOf dir N) : Memℒp F 2 (volume.restrict K) := by
  obtain ⟨M, hM⟩ := exists_setLIntegral_le (dir := dir) (N := N) hK hKs
  refine memLp_of_lintegral_sq (h.aesm.mono_measure (Measure.restrict_mono hKs le_rfl)) ?_
  have e : ∫⁻ y in K, (‖F y‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
      ∫⁻ y in K, (‖F (redPeriod y)‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKs
      (ae_eq_redPeriod (dir := dir) (N := N) h.per)] with y hy
    rw [hy]
  rw [e]
  exact lt_of_le_of_lt (hM fun y => (‖F y‖₊ : ℝ≥0∞) ^ (2 : ℝ))
    (ENNReal.mul_lt_top (by simp) (lintegral_sq_lt_top h.memLp))

theorem ae_sigma {W' : Set PlaneCoord} (hW' : MeasurableSet W') {σ : PlaneCoord → PlaneCoord}
    (hσ : MapsTo σ W' (stripOf dir N)) (hβ : ∀ z ∈ W', bubbleParam dir N (σ z) = z)
    {P : PlaneCoord → Prop} (h : ∀ᵐ y ∂volume.restrict (stripOf dir N), P y) :
    ∀ᵐ z ∂volume.restrict W', P (σ z) := by
  set bad := {y : PlaneCoord | y ∈ stripOf dir N ∧ ¬P y} with hbd
  have hbad : volume bad = 0 := by
    have h1 := (ae_restrict_iff' (isOpen_stripOf dir N).measurableSet).1 h
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro y hy hh
    exact hy.2 (hh hy.1)
  have himg : volume (bubbleParam dir N '' bad) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (differentiable_bubbleParam dir N).differentiableOn hbad
  refine (ae_restrict_iff' hW').2 (ae_iff.2 (measure_mono_null (fun z hz => ?_) himg))
  rw [mem_setOf_eq, Classical.not_imp] at hz
  exact ⟨σ z, ⟨hσ hz.1, hz.2⟩, hβ z hz.1⟩

theorem fderiv_sigma {W' : Set PlaneCoord} (hW' : IsOpen W') {σ : PlaneCoord → PlaneCoord}
    (hσ : ContDiffOn ℝ 1 σ W') (hβ : ∀ z ∈ W', bubbleParam dir N (σ z) = z) {z : PlaneCoord}
    (hz : z ∈ W') (i : Fin 2) : fderiv ℝ σ z (planeDir i) = invCol dir N i (σ z) := by
  have hd : DifferentiableAt ℝ σ z :=
    (hσ.contDiffAt (hW'.mem_nhds hz)).differentiableAt le_rfl
  have hc : HasFDerivAt (fun x => bubbleParam dir N (σ x))
      ((fderiv ℝ (bubbleParam dir N) (σ z)).comp (fderiv ℝ σ z)) z :=
    (differentiable_bubbleParam dir N (σ z)).hasFDerivAt.comp z hd.hasFDerivAt
  have hi : HasFDerivAt (fun x => bubbleParam dir N (σ x)) (ContinuousLinearMap.id ℝ PlaneCoord)
      z := by
    refine (hasFDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [hW'.mem_nhds hz] with x hx
    exact hβ x hx
  have he := hc.unique hi
  apply (fderiv_bubbleParam_bijective dir N (σ z)).1
  rw [fderiv_invCol]
  exact DFunLike.congr_fun he (planeDir i)

theorem word_unit (d : Fin 2) : chartDirectionWord (unit d) = [planeDir d] := by
  fin_cases d <;> rfl

theorem unit_mem (n : ℕ) (d : Fin 2) : unit d ∈ chartMultiIndices (n + 1) := by
  have h := add_unit_mem (zero_mem_idx n) d
  rwa [show ((0, 0) : ℕ × ℕ) + unit d = unit d from zero_add _] at h

theorem invCol_redPeriod (i : Fin 2) (y : PlaneCoord) :
    invCol dir N i (redPeriod y) = invCol dir N i y :=
  periodic_redPeriod (invCol_add dir N i) y

theorem cut_redPeriod (R : ℝ) (y : PlaneCoord) : cut dir N R (redPeriod y) = cut dir N R y :=
  periodic_redPeriod (cut_add dir N R) y

/-- The derivative of the pushed function, read on the strip. -/
def cutDeriv (dir : EndDirection) (N T : ℝ) (i : Fin 2) (G : ℕ × ℕ → PlaneCoord → ℝ)
    (y : PlaneCoord) : ℝ :=
  ∑ d, cut dir N (T + 1) y * invCol dir N i y d * G (unit d) y

theorem CutJet.ae_facts {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T (n + 1) F G) :
    ∀ᵐ y ∂volume.restrict (stripOf dir N), F (redPeriod y) = F y ∧
      (T < (dir.region N).distance y → F y = 0) ∧
      (T < (dir.region N).distance y → ∀ d, G (unit d) y = 0) ∧
      ∀ d, G (unit d) (redPeriod y) = G (unit d) y := by
    have h3 : ∀ᵐ y ∂volume.restrict (stripOf dir N),
        ∀ d, T < (dir.region N).distance y → G (unit d) y = 0 :=
      ae_all_iff.2 fun d => h.entry_van (unit_mem n d)
    have h4 : ∀ᵐ y ∂volume.restrict (stripOf dir N),
        ∀ d, G (unit d) (redPeriod y) = G (unit d) y :=
      ae_all_iff.2 fun d => ae_eq_redPeriod (h.entry_per (unit_mem n d))
    filter_upwards [ae_eq_redPeriod (dir := dir) (N := N) h.per, h.van, h3, h4]
      with y a b c d
    exact ⟨a, b, fun ht e => c e ht, d⟩

theorem weakDeriv_sect_zero {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T (n + 1) F G) (i : Fin 2) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ (0 : PlaneCoord) ∈ W ∧ W ⊆ bubbleDisc ∧
      chartWeakDeriv W (planeDir i) (fun z => F (sect dir N z))
        (fun z => cutDeriv dir N T i G (sect dir N z)) := by
      have hP := h.ae_facts
      set ρ : ℝ := Real.exp (-(|T| + 1)) with hρ
      have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg T])
      have hWsub : Metric.ball (0 : PlaneCoord) ρ ⊆ bubbleDisc := Metric.ball_subset_ball hρ1
      refine ⟨Metric.ball 0 ρ, Metric.isOpen_ball,
        Metric.mem_ball_self (Real.exp_pos _), hWsub, ?_⟩
      have h1' : ∀ᵐ y ∂volume.restrict (stripOf dir N), T < (dir.region N).distance y →
          F y = 0 ∧ ∀ d, G (unit d) y = 0 :=
        hP.mono fun y hy ht => ⟨hy.2.1 ht, hy.2.2.1 ht⟩
      have h1 : ∀ᵐ x ∂volume.restrict bubbleDisc, T < (dir.region N).distance (sect dir N x) →
          F (sect dir N x) = 0 ∧ ∀ d, G (unit d) (sect dir N x) = 0 :=
        (quasiMeasurePreserving_sect dir N).ae
          (p := fun y => T < (dir.region N).distance y → F y = 0 ∧ ∀ d, G (unit d) y = 0) h1'
      have h2 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : PlaneCoord) ρ), x ≠ 0 :=
        ae_restrict_of_ae (by rw [ae_iff]; simp)
      have hz0 : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : PlaneCoord) ρ),
          F (sect dir N x) = 0 ∧ cutDeriv dir N T i G (sect dir N x) = 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hWsub h1, h2,
          ae_restrict_mem measurableSet_ball] with x hx hx0 hxb
        have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
        have hlt : ‖x‖ < ρ := mem_ball_zero_iff.1 hxb
        have ht : T < (dir.region N).distance (sect dir N x) := by
          rw [distance_sect]
          have := Real.log_lt_log hn hlt
          rw [hρ, Real.log_exp] at this
          linarith [le_abs_self T]
        obtain ⟨hF, hG⟩ := hx ht
        refine ⟨hF, Finset.sum_eq_zero fun d _ => ?_⟩
        rw [hG d, mul_zero]
      exact extWd_congr (weakConst _ (planeDir i) 0) (hz0.mono fun x hx => hx.1.symm)
        (hz0.mono fun x hx => hx.2.symm)

theorem weakDeriv_sect_ne {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T (n + 1) F G) (i : Fin 2)
    {z : PlaneCoord} (hz : z ∈ bubbleDisc) (h0 : z ≠ 0) :
    ∃ W : Set PlaneCoord, IsOpen W ∧ z ∈ W ∧ W ⊆ bubbleDisc ∧
      chartWeakDeriv W (planeDir i) (fun z => F (sect dir N z))
        (fun z => cutDeriv dir N T i G (sect dir N z)) := by
      have hP := h.ae_facts
      have hSo : IsOpen (stripOf dir N) := isOpen_stripOf dir N
      have hwd : ∀ d, chartWeakDeriv (stripOf dir N) (planeDir d) F (G (unit d)) := by
        intro d
        have hw := h.jet (unit d) (unit_mem n d)
        rw [word_unit] at hw
        obtain ⟨m, hm, hd⟩ := hw
        exact extWd_congr hd (Filter.EventuallyEq.symm hm) Filter.EventuallyEq.rfl
      have hy0 := (sect_mem_box dir N hz h0).2.2
      obtain ⟨W0, W', σ, hW0, hW', hy0W, hW0S, hσ, hmap, hσm, hleft, hright⟩ :=
        local_inverse_bubble dir N hy0
      have hzW' : z ∈ W' := by
        have := hmap hy0W
        rwa [bubbleParam_sect dir N h0] at this
      have hσz : σ z = sect dir N z := by
        have := hleft _ hy0W
        rwa [bubbleParam_sect dir N h0] at this
      have himage : σ '' W' = W0 ∩ bubbleParam dir N ⁻¹' W' := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨hσm hx, ?_⟩
          show bubbleParam dir N (σ x) ∈ W'
          rw [hright x hx]
          exact hx
        · rintro ⟨hy, hy'⟩
          exact ⟨bubbleParam dir N y, hy', hleft y hy⟩
      have hinv : HasSmoothChartInverse W' σ := by
        refine ⟨?_, bubbleParam dir N, fun _ =>
          ((contDiff_bubbleParam dir N).of_le (by exact_mod_cast le_top)).contDiffOn, hright⟩
        rw [himage]
        exact hW0.inter (hW'.preimage (contDiff_bubbleParam dir N).continuous)
      obtain ⟨r1, hr1, hb1⟩ := Metric.isOpen_iff.1 (hW'.inter isOpen_bubbleDisc) z ⟨hzW', hz⟩
      obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.1 hW0 (sect dir N z) hy0W
      have hcont : ContinuousAt σ z := ((hσ 1).contDiffAt (hW'.mem_nhds hzW')).continuousAt
      obtain ⟨r3, hr3, hb3⟩ := Metric.continuousAt_iff.1 hcont (r2 / 4) (by positivity)
      set ρ : ℝ := min (r1 / 2) (r3 / 2) with hρ
      have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
      set W : Set PlaneCoord := Metric.ball z ρ with hW
      have hclW : closure W ⊆ Metric.closedBall z ρ := Metric.closure_ball_subset_closedBall
      have hcl1 : closure W ⊆ W' ∩ bubbleDisc :=
        hclW.trans ((Metric.closedBall_subset_ball
          (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans hb1)
      set V' : Set PlaneCoord := Metric.ball (sect dir N z) (r2 / 2) with hV'
      have hclV : closure V' ⊆ Metric.closedBall (sect dir N z) (r2 / 2) :=
        Metric.closure_ball_subset_closedBall
      have hclV0 : closure V' ⊆ W0 :=
        hclV.trans ((Metric.closedBall_subset_ball (by linarith)).trans hb2)
      have hV'c : IsCompact (closure V') :=
        (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclV
      have hWc : IsCompact (closure W) :=
        (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclW
      have hmapsV : MapsTo σ (closure W) V' := by
        intro x hx
        have h1 : dist x z < r3 := lt_of_le_of_lt (Metric.mem_closedBall.1 (hclW hx))
          (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        have h2 := hb3 h1
        rw [hσz] at h2
        exact Metric.mem_ball.2 (h2.trans (by linarith))
      have hV'S : V' ⊆ stripOf dir N := subset_closure.trans (hclV0.trans hW0S)
      have hVsub : ∀ {f : PlaneCoord → ℝ}, Memℒp f 2 (volume.restrict (closure V')) →
          Memℒp f 2 (volume.restrict V') := fun hf =>
        hf.mono_measure (Measure.restrict_mono subset_closure le_rfl)
      have hFL : Memℒp F 2 (volume.restrict V') :=
        hVsub (h.memLp_compact hV'c (hclV0.trans hW0S))
      have hGL : ∀ d, Memℒp (G (unit d)) 2 (volume.restrict V') := fun d =>
        hVsub ((h.shift d).memLp_compact hV'c (hclV0.trans hW0S))
      have hpull := weakPullback W' W0 hW' hW0 σ hσ hσm hinv W Metric.isOpen_ball
        ⟨hWc, fun x hx => (hcl1 hx).1⟩ V' Metric.isOpen_ball ⟨hV'c, hclV0⟩ hmapsV 2 exponentTwo
        F (fun d => G (unit d)) hFL
        (fun d => ⟨deriv_restrict Metric.isOpen_ball hSo hV'S (hwd d), hGL d⟩) (planeDir i)
      have hWW' : W ⊆ W' := fun x hx => (hcl1 (subset_closure hx)).1
      have hae : ∀ᵐ x ∂volume.restrict W, F (σ x) = F (sect dir N x) ∧
          (∑ d, (fderiv ℝ σ x (planeDir i)) d * G (unit d) (σ x)) =
            cutDeriv dir N T i G (sect dir N x) := by
        have h1 := ae_sigma (dir := dir) (N := N) hW'.measurableSet
          (fun x hx => hW0S (hσm hx)) hright hP
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hWW' h1,
          ae_restrict_mem measurableSet_ball] with x hx hxW
        have hxW' := hWW' hxW
        have hs : sect dir N x = redPeriod (σ x) := by
          have := sect_bubbleParam_red dir N (hW0S (hσm hxW'))
          rwa [hright x hxW'] at this
        obtain ⟨a1, a2, a3, a4⟩ := hx
        refine ⟨?_, ?_⟩
        · rw [hs, a1]
        · unfold cutDeriv
          rw [hs]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [fderiv_sigma hW' (hσ 1) hright hxW' i, cut_redPeriod, invCol_redPeriod, a4 d]
          by_cases ht : T < (dir.region N).distance (σ x)
          · rw [a3 ht d, mul_zero, mul_zero]
          · rw [cut_eq_one dir N (by linarith [not_lt.1 ht]), one_mul]
      refine ⟨W, Metric.isOpen_ball, Metric.mem_ball_self hρ0,
        fun x hx => (hcl1 (subset_closure hx)).2, ?_⟩
      exact extWd_congr hpull (hae.mono fun x hx => hx.1) (hae.mono fun x hx => hx.2)

/-- The weak derivative of the pushed function. -/
theorem weakDeriv_sect {T : ℝ} {n : ℕ} {F G} (h : CutJet dir N T (n + 1) F G) (i : Fin 2) :
    chartWeakDeriv bubbleDisc (planeDir i) (fun z => F (sect dir N z))
      (fun z => cutDeriv dir N T i G (sect dir N z)) := by
  have hlocal : ∀ z ∈ bubbleDisc, ∃ W : Set PlaneCoord, IsOpen W ∧ z ∈ W ∧ W ⊆ bubbleDisc ∧
      chartWeakDeriv W (planeDir i) (fun z => F (sect dir N z))
        (fun z => cutDeriv dir N T i G (sect dir N z)) := by
    intro z hz
    by_cases h0 : z = 0
    · subst h0
      exact weakDeriv_sect_zero h i
    · exact weakDeriv_sect_ne h i hz h0
  obtain ⟨g', hg'⟩ := weakDeriv_of_local isOpen_bubbleDisc (v := planeDir i)
    (f := fun z => F (sect dir N z)) fun z hz => by
      obtain ⟨W, hW, hzW, hWs, hd⟩ := hlocal z hz
      exact ⟨W, hW, hzW, hWs, _, hd⟩
  have he : g' =ᵐ[volume.restrict bubbleDisc] fun z => cutDeriv dir N T i G (sect dir N z) := by
    refine ae_restrict_of_locally isOpen_bubbleDisc fun z hz => ?_
    obtain ⟨W, hW, hzW, hWs, hd⟩ := hlocal z hz
    exact ⟨W, hW, hzW, extWd_unique hW (deriv_restrict hW isOpen_bubbleDisc hWs hg') hd⟩
  exact extWd_congr hg' Filter.EventuallyEq.rfl he

theorem cut_mul_invCol_contDiff (R : ℝ) (i d : Fin 2) :
    ContDiff ℝ ∞ (fun y => cut dir N R y * invCol dir N i y d) :=
  (contDiff_cut dir N R).mul (contDiff_euclidean.1 (contDiff_invCol dir N i) d)

/-- Compactly supported `W^{n,2}` functions on the strip become `W^{n,2}` functions on the disc. -/
theorem push_jet (n : ℕ) : ∀ {T : ℝ} {F G}, CutJet dir N T n F G →
    ∃ H, HasChartWeakJet bubbleDisc n 2 (fun z => F (sect dir N z)) H := by
  induction n with
  | zero =>
    intro T F G h
    refine ⟨fun _ z => F (sect dir N z), fun ab hab => ?_⟩
    have h0 := extMem_idx.mp hab
    have e : ab = (0, 0) := by
      ext <;> simp only <;> omega
    subst e
    exact ⟨Filter.EventuallyEq.rfl, disc_memLp h.aesm h.memLp⟩
  | succ n ih =>
    intro T F G h
    set c : Fin 2 → Fin 2 → PlaneCoord → ℝ :=
      fun i d y => cut dir N (T + 1) y * invCol dir N i y d with hc
    set K : Fin 2 → PlaneCoord → ℝ := fun i y => cutDeriv dir N T i G y with hK
    have hKjet : ∀ i : Fin 2, ∃ GK, CutJet dir N T n (K i) GK := by
      intro i
      have h1 : ∀ d, ∃ Gd, CutJet dir N T n (fun y => c i d y * G (unit d) y) Gd := by
        intro d
        have hper : ∀ y, c i d (y + planeDir 0) = c i d y := by
          intro y
          simp only [hc, cut_add, invCol_add]
        refine ⟨_, (h.shift d).mul (c := c i d) (cut_mul_invCol_contDiff (T + 1) i d) hper
          (derBdd_of_cut (cut_mul_invCol_contDiff (T + 1) i d) hper (T + 2) (fun y hy => ?_) n)⟩
        simp only [hc, cut_eq_zero dir N (show T + 1 + 1 ≤ (dir.region N).distance y by linarith),
          zero_mul]
      choose Gd hGd using h1
      exact ⟨_, CutJet.sum Finset.univ fun d _ => hGd d⟩
    have hH : ∀ i : Fin 2, ∃ H, HasChartWeakJet bubbleDisc n 2 (fun z => K i (sect dir N z)) H := by
      intro i
      obtain ⟨GK, hGK⟩ := hKjet i
      exact ih hGK
    choose H hH using hH
    have hFm : Memℒp (fun z => F (sect dir N z)) 2 (volume.restrict bubbleDisc) :=
      disc_memLp h.aesm h.memLp
    have hwd : ∀ i : Fin 2, chartWeakDerivWord bubbleDisc [planeDir i]
        (fun z => F (sect dir N z)) (fun z => K i (sect dir N z)) := fun i =>
      ⟨_, Filter.EventuallyEq.rfl, weakDeriv_sect h i⟩
    set J : ℕ × ℕ → PlaneCoord → ℝ := fun ab =>
      match ab with
      | (0, 0) => fun z => F (sect dir N z)
      | (a, b + 1) => H 1 (a, b)
      | (a + 1, 0) => H 0 (a, 0) with hJ
    refine ⟨J, fun ab hab => ?_⟩
    have h0 := extMem_idx.mp hab
    obtain ⟨a, b⟩ := ab
    simp only at h0
    cases b with
    | zero =>
      cases a with
      | zero => exact ⟨Filter.EventuallyEq.rfl, hFm⟩
      | succ a =>
        have hm : (a, 0) ∈ chartMultiIndices n := extMem_idx.mpr (by simp only; omega)
        refine ⟨?_, (hH 0 _ hm).2⟩
        show chartWeakDerivWord bubbleDisc (chartDirectionWord (a + 1, 0)) _ (H 0 (a, 0))
        have e : chartDirectionWord (a + 1, 0) = chartDirectionWord (a, 0) ++ [planeDir 0] := by
          simp [chartDirectionWord, List.replicate_succ']
        rw [e]
        exact (extWord_append _ _ _ _).mpr ⟨_, hwd 0, (hH 0 _ hm).1⟩
    | succ b =>
      have hm : (a, b) ∈ chartMultiIndices n := extMem_idx.mpr (by simp only; omega)
      have eJ : J (a, b + 1) = H 1 (a, b) := by
        cases a <;> rfl
      rw [eJ]
      refine ⟨?_, (hH 1 _ hm).2⟩
      show chartWeakDerivWord bubbleDisc (chartDirectionWord (a, b + 1)) _ (H 1 (a, b))
      have e : chartDirectionWord (a, b + 1) = chartDirectionWord (a, b) ++ [planeDir 1] := by
        simp [chartDirectionWord, List.replicate_succ']
      rw [e]
      exact (extWord_append _ _ _ _).mpr ⟨_, hwd 1, (hH 1 _ hm).1⟩

/-! ### Density -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

/-- The approximation on a bubble end, read in the coordinates of the end. -/
theorem bubble_approx_end (dir : EndDirection) (N : ℝ) {J : Matrix ι ι ℝ} (hJ : J * J = -1)
    {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) (f : PlaneCoord → ι → ℝ)
    (hf : IsEndSobolevVec (dir.region N) m
      (fun y => Real.exp (δ * (dir.region N).distance y) • f y))
    (R : ℝ) :
    ∃ g : PlaneCoord → ι → ℝ, IsChartSobolevVec bubbleDisc m 2 g ∧
      ∀ᵐ y ∂volume.restrict (stripOf dir N),
        bubbleTargetPull dir N J g y = cut dir N R y • f y := by
  set w : PlaneCoord → ι → ℝ := fun y => Real.exp (δ * (dir.region N).distance y) • f y with hw
  have hwjet : ∀ j, ∃ G, HasEndWeakJet (dir.region N) m (fun y => w y j) G := fun j =>
    (hf j).2
  choose G hG using hwjet
  have hwper : ∀ j, IsEndPeriodic (dir.region N) (fun y => w y j) := fun j => (hf j).1
  set c : ι → ι → PlaneCoord → ℝ := fun i j y => cut dir N R y * Minv dir N J y i j *
    Real.exp (-(δ * (dir.region N).distance y)) with hc
  set F : ι → PlaneCoord → ℝ := fun i y => ∑ j, c i j y * w y j with hF
  have hcsm : ∀ i j, ContDiff ℝ ∞ (c i j) := by
    intro i j
    refine ((contDiff_cut dir N R).mul (contDiff_Minv dir N J i j)).mul ?_
    exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_distance dir N)).neg
  have hcper : ∀ i j y, c i j (y + planeDir 0) = c i j y := by
    intro i j y
    simp only [hc, cut_add, Minv_add, distance_add]
  have hcvan : ∀ i j y, R + 1 ≤ (dir.region N).distance y → c i j y = 0 := by
    intro i j y hy
    simp only [hc, cut_eq_zero dir N hy, zero_mul]
  have hFjet : ∀ i, ∃ GF, CutJet dir N (R + 1) m (F i) GF := by
    intro i
    have h1 : ∀ j, ∃ Gj, CutJet dir N (R + 1) m (fun y => c i j y * w y j) Gj := by
      intro j
      have hSo : IsOpen (stripOf dir N) := isOpen_stripOf dir N
      have hsm : SmoothOnAll (stripOf dir N) (c i j) := fun m =>
        ((hcsm i j).of_le (by exact_mod_cast le_top)).contDiffOn
      have hb := derBdd_of_cut (dir := dir) (N := N) (hcsm i j) (hcper i j) (R + 1) (hcvan i j)
        m
      have haesm : ∀ ab ∈ chartMultiIndices m,
          AEStronglyMeasurable (evalTerms (termsXY (c i j) ab.2 ab.1) (G j))
            (volume.restrict (stripOf dir N)) := by
        intro ab hab
        refine evalTerms_aemeasurable hSo.measurableSet _
          (fun t ht => (smooth_termsXY hSo hsm ab.2 ab.1 t ht 0).continuousOn) (G j)
          fun t ht => ?_
        have h1 := index_termsXY (c i j) ab.2 ab.1 t ht
        have h2 := extMem_idx.mp hab
        exact jet_aesm hSo (endJet_word (hG j)) hm (extMem_idx.mpr (by omega))
      refine ⟨fun ab => evalTerms (termsXY (c i j) ab.2 ab.1) (G j),
        IsWordJet.mul hSo (endJet_word (hG j)) hsm, fun ab hab => ?_, haesm, ?_, ?_⟩
      · obtain ⟨K, hK, hbd⟩ := productJet_bound hSo (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
          hsm m hb hab
        have hS := (memLp_sum_abs fun cd hcd => endJet_memLp hm (hG j) hcd).const_mul K
        refine hS.of_le ((haesm ab hab).mono_measure (period_le_strip dir N)) ?_
        filter_upwards [ae_mono (period_le_strip dir N) (ae_restrict_mem hSo.measurableSet)]
          with y hy
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        refine le_trans ?_ (le_abs_self _)
        simpa only [mul_one] using hbd (G j) y hy
      · show ∀ᵐ y ∂volume.restrict (stripOf dir N),
          c i j (y + planeDir 0) * w (y + planeDir 0) j = c i j y * w y j
        have hp : ∀ᵐ y ∂volume.restrict (stripOf dir N), w (y + planeDir 0) j = w y j := hwper j
        filter_upwards [hp] with y hy
        rw [hcper, hy]
      · refine Eventually.of_forall fun y hy => ?_
        rw [hcvan i j y hy.le, zero_mul]
    choose Gj hGj using h1
    exact ⟨_, CutJet.sum Finset.univ fun j _ => hGj j⟩
  set g : PlaneCoord → ι → ℝ := fun z i => F i (sect dir N z) with hg
  refine ⟨g, fun i => ?_, ?_⟩
  · obtain ⟨GF, hGF⟩ := hFjet i
    exact push_jet m hGF
  · have hFper : ∀ᵐ y ∂volume.restrict (stripOf dir N), ∀ i, F i (redPeriod y) = F i y := by
      refine ae_all_iff.2 fun i => ?_
      obtain ⟨GF, hGF⟩ := hFjet i
      exact ae_eq_redPeriod hGF.per
    filter_upwards [hFper, ae_restrict_mem (isOpen_stripOf dir N).measurableSet] with y hy hys
    have hgy : g (bubbleParam dir N y) = fun i => F i y := by
      funext i
      show F i (sect dir N (bubbleParam dir N y)) = F i y
      rw [sect_bubbleParam_red dir N hys, hy i]
    have hFv : (fun i => F i y) = (cut dir N R y * Real.exp (-(δ * (dir.region N).distance y))) •
        (Minv dir N J y *ᵥ w y) := by
      funext i
      simp only [hF, hc, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [bubbleTargetPull_eq, hgy, hFv, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Mmat_mul_Minv dir N hJ, Matrix.one_mulVec]
    simp only [hw]
    rw [smul_smul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Target elements are approximated by images of ordinary target elements. -/
theorem incTgt_approx (hD : D.Admissible k δb δm) (t : TgtTuple D)
    (ht : t ∈ tgtSections D k δb δm) (ε : ℝ) (hε : 0 < ε) :
    ∃ η ∈ ordinaryTgtSections D k δb δm, tgtNorm D k δb δm (t - incTgtRep D η) < ε := by
  have hm : 1 ≤ k - 1 := order_pred_one_le hD
  have hcollar : ∀ e : D.E, ∃ R : ℝ,
      ∀ y ∈ (D.endData e).collar, (D.endData e).region.distance y ≤ R := by
    intro e
    obtain ⟨w, _, -, -, -, h⟩ := (hD.ends e).collar_gluing
    refine ⟨w, fun y hy => ?_⟩
    rw [h.1] at hy
    exact le_of_lt hy.2
  choose Rc hRc using hcollar
  have happ : ∀ (e : D.E) (R : ℝ), ∃ g : PlaneCoord → ι → ℝ,
      (∀ mo, (D.endData e).spectral = .main mo → g = t.2 e) ∧
      (∀ J A, (D.endData e).spectral = .bubble J A → IsChartSobolevVec bubbleDisc (k - 1) 2 g ∧
        ∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
          bubbleTargetPull (D.endData e).direction (D.endData e).start J g y =
            cut (D.endData e).direction (D.endData e).start R y • t.2 e y) := by
    intro e R
    cases hs : (D.endData e).spectral with
    | main mo => exact ⟨t.2 e, fun _ _ => rfl, fun J A h => by simp at h⟩
    | bubble J A =>
      have hw : (fun y => Real.exp (δb * (D.endData e).region.distance y) • t.2 e y) =
          tgtWeighted D δb δm t e := by
        funext y
        have hew : D.endWeight δb δm e = δb := by
          unfold CylindricalEllipticData.endWeight
          rw [hs]
          rfl
        rw [tgtWeighted, hew]
      have hJ : J * J = -1 := by
        have := (hD.ends e).spectral
        rw [hs] at this
        exact this.1
      obtain ⟨g, hg, hae⟩ := bubble_approx_end (D.endData e).direction (D.endData e).start hJ hm
        δb (t.2 e) (show IsEndSobolevVec (D.endData e).region (k - 1)
          (fun y => Real.exp (δb * (D.endData e).region.distance y) • t.2 e y) by
          rw [hw]; exact ht.2.1 e) R
      refine ⟨g, fun mo h => by simp at h, fun J' A' h' => ?_⟩
      cases h'
      exact ⟨hg, hae⟩
  choose g hgm hgb using happ
  set η : ℕ → OrdinaryTuple D := fun R => (t.1, fun e => g e (max (R : ℝ) (Rc e))) with hη
  have hpull : ∀ (R : ℕ) (e : D.E), ∀ J A, (D.endData e).spectral = .bubble J A →
      ∀ᵐ y ∂volume.restrict (D.endData e).region.strip,
        (incTgtRep D (η R)).2 e y =
          cut (D.endData e).direction (D.endData e).start (max (R : ℝ) (Rc e)) y • t.2 e y := by
    intro R e J A hs
    filter_upwards [(hgb e (max (R : ℝ) (Rc e)) J A hs).2] with y hy
    rw [incTgtRep_snd, hs]
    exact hy
  have hmain : ∀ (R : ℕ) (e : D.E) mo, (D.endData e).spectral = .main mo →
      (incTgtRep D (η R)).2 e = t.2 e := by
    intro R e mo hs
    funext y
    rw [incTgtRep_snd, hs]
    show g e (max (R : ℝ) (Rc e)) y = t.2 e y
    rw [hgm e _ mo hs]
  have hmem : ∀ R : ℕ, η R ∈ ordinaryTgtSections D k δb δm := by
    intro R
    rw [ordTgtSections_iff]
    refine ⟨ht.1, fun e => ?_, fun e => ?_⟩
    · cases hs : (D.endData e).spectral with
      | main mo =>
        have hmo : ordinaryEndModel D δb δm e = some δm := model_main e hs
        rw [hmo]
        show IsEndSobolevVec _ _ (fun y => Real.exp (δm * (D.endData e).region.distance y) •
          g e (max (R : ℝ) (Rc e)) y)
        rw [hgm e _ mo hs]
        have hew : D.endWeight δb δm e = δm := (endWeight_of_model e).2 mo hs
        have h := ht.2.1 e
        unfold tgtWeighted at h
        rwa [hew] at h
      | bubble J A =>
        rw [model_bubble e hs]
        exact (hgb e _ J A hs).1
    · have hsub : (D.endData e).collar ⊆ (D.endData e).region.strip := (D.endData e).collar_sub
      have hcm : MeasurableSet (D.endData e).collar := (D.endData e).isOpen_collar.measurableSet
      have hag : ∀ᵐ y ∂volume.restrict (D.endData e).collar,
          (incTgtRep D (η R)).2 e y = t.2 e y := by
        cases hs : (D.endData e).spectral with
        | main mo => exact Eventually.of_forall fun y => by rw [hmain R e mo hs]
        | bubble J A =>
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hpull R e J A hs),
            ae_restrict_mem hcm] with y hy hyc
          rw [hy, cut_eq_one _ _ ((hRc e y hyc).trans (le_max_right _ _)), one_smul]
      filter_upwards [ht.2.2 e, hag] with y h1 h2
      rw [← incTgtRep_snd, h2]
      exact h1
  have hnorm : ∀ R : ℕ, tgtNorm D k δb δm (t - incTgtRep D (η R)) =
      ∑ e, endSobolevNormVec (D.endData e).region (k - 1)
        (tgtWeighted D δb δm (t - incTgtRep D (η R)) e) := by
    intro R
    have h0 : (t - incTgtRep D (η R)).1 = 0 := by
      show t.1 - t.1 = 0
      exact sub_self _
    unfold tgtNorm
    rw [h0, core_norm_zero hD, zero_add]
  have hlim : Tendsto (fun R : ℕ => tgtNorm D k δb δm (t - incTgtRep D (η R))) atTop (𝓝 0) := by
    simp only [hnorm]
    have h : Tendsto (fun R : ℕ => ∑ e, endSobolevNormVec (D.endData e).region (k - 1)
        (tgtWeighted D δb δm (t - incTgtRep D (η R)) e)) atTop (𝓝 (∑ _e : D.E, (0 : ℝ))) := by
      refine tendsto_finset_sum _ fun e _ => ?_
      cases hs : (D.endData e).spectral with
      | main mo =>
        refine tendsto_const_nhds.congr fun R => ?_
        have hz : tgtWeighted D δb δm (t - incTgtRep D (η R)) e = 0 := by
          funext y
          show Real.exp _ • (t.2 e y - (incTgtRep D (η R)).2 e y) = 0
          rw [hmain R e mo hs, sub_self, smul_zero]
        rw [hz]
        exact (endNormVec_zero hm).symm
      | bubble J A =>
        have hew : D.endWeight δb δm e = δb := by
          unfold CylindricalEllipticData.endWeight
          rw [hs]
          rfl
        have hi : ∀ i : ι, Tendsto (fun R : ℕ => endSobolevNorm (D.endData e).region (k - 1)
            (fun y => tgtWeighted D δb δm (t - incTgtRep D (η R)) e y i)) atTop (𝓝 0) := by
          intro i
          obtain ⟨G, hG⟩ := (ht.2.1 e i).2
          have h := tail_tendsto (D.endData e).direction (D.endData e).start hm hG
          refine h.congr' ?_
          obtain ⟨M, hM⟩ := exists_nat_ge (Rc e)
          filter_upwards [eventually_ge_atTop M] with R hR
          have hmax : max (R : ℝ) (Rc e) = R := max_eq_left (hM.trans (by exact_mod_cast hR))
          refine endNorm_congr_ae ?_
          filter_upwards [hpull R e J A hs] with y hy
          have e1 : (t - incTgtRep D (η R)).2 e y = t.2 e y - (incTgtRep D (η R)).2 e y := rfl
          simp only [tgtWeighted, e1, hy, hmax, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cut]
          ring
        have h' := tendsto_finset_sum (Finset.univ : Finset ι) fun i _ => hi i
        rw [Finset.sum_const_zero] at h'
        exact h'
    rwa [Finset.sum_const_zero] at h
  obtain ⟨R, hR⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  exact ⟨η R, hmem R, hR⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion
end
