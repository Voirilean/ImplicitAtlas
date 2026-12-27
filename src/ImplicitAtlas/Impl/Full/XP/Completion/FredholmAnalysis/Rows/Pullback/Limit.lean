import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback.Cyl

/-!
# Estimates over one period and the limit passage to weak derivatives
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel

variable {ι : Type}

/-! ### The weight `‖z‖^(-2δ)` -/

theorem integrableOn_weight (δ : ℝ) :
    IntegrableOn (fun z : PlaneCoord => ‖z‖ ^ (-2 * δ)) bubbleDisc ↔ δ < 1 := by
  set w : PlaneCoord → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖ ^ (-2 * δ)) with hw
  have hwm : Measurable w := (measurable_norm.pow_const _).ennreal_ofReal
  have h1 : IntegrableOn (fun z : PlaneCoord => ‖z‖ ^ (-2 * δ)) bubbleDisc
      ↔ ∫⁻ z in bubbleDisc, w z < ⊤ := by
    have hm : AEStronglyMeasurable (fun z : PlaneCoord => ‖z‖ ^ (-2 * δ))
        (volume.restrict bubbleDisc) := (measurable_norm.pow_const _).aestronglyMeasurable
    have h := hasFiniteIntegral_iff_ofReal (μ := volume.restrict bubbleDisc)
      (f := fun z : PlaneCoord => ‖z‖ ^ (-2 * δ))
      (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) _)
    exact ⟨fun hi => h.1 hi.hasFiniteIntegral, fun hf => ⟨hm, h.2 hf⟩⟩
  set A : ℕ → Set PlaneCoord := fun n =>
    {z | (1 / 2 : ℝ) ^ (n + 1) < ‖z‖ ∧ ‖z‖ ≤ (1 / 2 : ℝ) ^ n} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint A) := by
    have key : ∀ p q : ℕ, p < q → Disjoint (A p) (A q) := by
      intro p q hpq
      refine disjoint_left.2 fun z hp hq => ?_
      have h2 : (1 / 2 : ℝ) ^ q ≤ (1 / 2 : ℝ) ^ (p + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hpq
      exact absurd (hp.1.trans_le (hq.2.trans h2)) (lt_irrefl _)
    intro p q hpq
    rcases lt_or_gt_of_ne hpq with h | h
    · exact key p q h
    · exact (key q p h).symm
  have hU : ⋃ n, A n = closedBall (0 : PlaneCoord) 1 \ {0} := by
    ext z
    simp only [mem_iUnion, Set.mem_diff, mem_closedBall_zero_iff, mem_singleton_iff]
    constructor
    · rintro ⟨n, h1, h2⟩
      refine ⟨h2.trans (pow_le_one₀ (by norm_num) (by norm_num)), fun h0 => ?_⟩
      rw [h0, norm_zero] at h1
      exact absurd h1 (not_lt.2 (by positivity))
    · rintro ⟨h1, h0⟩
      exact exists_nat_pow_near_of_lt_one (norm_pos_iff.2 h0) h1 (by norm_num) (by norm_num)
  have hae : (closedBall (0 : PlaneCoord) 1 \ {0} : Set PlaneCoord) =ᵐ[volume] bubbleDisc := by
    refine (diff_null_ae_eq_self (measure_singleton _)).trans (ae_eq_set.2 ⟨?_, ?_⟩)
    · rw [bubbleDisc, closedBall_diff_ball]
      exact Measure.addHaar_sphere _ _ _
    · rw [bubbleDisc, diff_eq_empty.2 ball_subset_closedBall, measure_empty]
  set r : ℝ := (2 : ℝ) ^ (2 * δ - 2) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hscale : ∀ n, ∫⁻ z in A n, w z = ENNReal.ofReal r ^ n * ∫⁻ z in A 0, w z := by
    intro n
    set a : ℝ := (2 : ℝ) ^ n with ha
    have ha0 : 0 < a := by positivity
    have hmem : ∀ y : PlaneCoord, a • y ∈ A 0 ↔ y ∈ A n := by
      intro y
      have e : (1 / 2 : ℝ) ^ n = a⁻¹ := by rw [ha, one_div, inv_pow]
      have e' : (1 / 2 : ℝ) ^ (n + 1) = a⁻¹ * (1 / 2) := by rw [pow_succ, e]
      show ((1 / 2 : ℝ) ^ (0 + 1) < ‖a • y‖ ∧ ‖a • y‖ ≤ (1 / 2 : ℝ) ^ 0)
        ↔ ((1 / 2 : ℝ) ^ (n + 1) < ‖y‖ ∧ ‖y‖ ≤ (1 / 2 : ℝ) ^ n)
      rw [norm_smul, Real.norm_of_nonneg ha0.le, e, e', zero_add, pow_one, pow_zero]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · rw [inv_mul_lt_iff₀ ha0]; exact h1
        · rw [← one_div, le_div_iff₀' ha0]; exact h2
      · rintro ⟨h1, h2⟩
        constructor
        · rwa [inv_mul_lt_iff₀ ha0] at h1
        · rwa [← one_div, le_div_iff₀' ha0] at h2
    set Φ : PlaneCoord → ℝ≥0∞ := (A 0).indicator fun v => w (a⁻¹ • v) with hΦ
    have hΦm : Measurable Φ := (hwm.comp (measurable_const_smul a⁻¹)).indicator (hAm 0)
    have e1 : ∫⁻ z in A n, w z = ∫⁻ y, Φ (a • y + 0) := by
      rw [← lintegral_indicator (hAm n)]
      refine lintegral_congr fun y => ?_
      rw [add_zero, hΦ]
      by_cases hy : y ∈ A n
      · rw [indicator_of_mem hy, indicator_of_mem ((hmem y).2 hy), inv_smul_smul₀ ha0.ne']
      · rw [indicator_of_not_mem hy, indicator_of_not_mem fun h => hy ((hmem y).1 h)]
    have e2 : ∫⁻ z, Φ z = ENNReal.ofReal (a ^ (2 * δ)) * ∫⁻ z in A 0, w z := by
      rw [← lintegral_const_mul _ hwm, ← lintegral_indicator (hAm 0)]
      refine lintegral_congr fun v => ?_
      rw [hΦ]
      by_cases hv : v ∈ A 0
      · rw [indicator_of_mem hv, indicator_of_mem hv, hw]
        dsimp only
        rw [← ENNReal.ofReal_mul (by positivity), norm_smul, norm_inv,
          Real.norm_of_nonneg ha0.le, Real.mul_rpow (inv_nonneg.2 ha0.le) (norm_nonneg _),
          Real.inv_rpow ha0.le, neg_mul, Real.rpow_neg ha0.le (2 * δ), inv_inv]
      · rw [indicator_of_not_mem hv, indicator_of_not_mem hv]
    rw [e1, lintegral_comp_affine ha0 0 hΦm, e2, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hr0.le]
    congr 2
    rw [hr, ha, ← Real.rpow_natCast 2 n, ← Real.rpow_natCast ((2 : ℝ) ^ (2 * δ - 2)) n,
      ← Real.rpow_mul two_pos.le ((n : ℝ)), ← Real.rpow_natCast ((2 : ℝ) ^ (n : ℝ)) 2,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le,
      ← Real.rpow_add two_pos]
    congr 1
    push_cast
    ring
  have hI : ∫⁻ z in bubbleDisc, w z
      = (1 - ENNReal.ofReal r)⁻¹ * ∫⁻ z in A 0, w z := by
    rw [← setLIntegral_congr hae, ← hU, lintegral_iUnion hAm hdis]
    rw [tsum_congr hscale, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have hI0t : ∫⁻ z in A 0, w z ≠ ⊤ := by
    have hle : ∫⁻ z in A 0, w z ≤ ∫⁻ _ in A 0, ENNReal.ofReal (max (2 ^ (2 * δ)) 1) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (hAm 0)] with z hz
      have h1 : (1 / 2 : ℝ) < ‖z‖ := by simpa only [zero_add, pow_one] using hz.1
      have h2 : ‖z‖ ≤ 1 := by simpa only [pow_zero] using hz.2
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total 0 δ with hδ | hδ
      · refine le_trans ?_ (le_max_left _ _)
        have h3 : (2 : ℝ) ^ (2 * δ) = (1 / 2 : ℝ) ^ (-2 * δ) := by
          rw [one_div, Real.inv_rpow two_pos.le, neg_mul, Real.rpow_neg two_pos.le, inv_inv]
        rw [h3]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) h1.le (by linarith)
      · refine le_trans ?_ (le_max_right _ _)
        exact Real.rpow_le_one (norm_nonneg _) h2 (by linarith)
    refine (hle.trans_lt ?_).ne
    rw [setLIntegral_const]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    refine (measure_mono (show A 0 ⊆ closedBall (0 : PlaneCoord) 1 from fun z hz => ?_)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top
    rw [mem_closedBall_zero_iff]
    simpa only [pow_zero] using hz.2
  have hI00 : ∫⁻ z in A 0, w z ≠ 0 := by
    have hsub : ball ((3 / 4 : ℝ) • planeDir 0) (1 / 8) ⊆ A 0 := by
      intro z hz
      have hc : ‖(3 / 4 : ℝ) • planeDir 0‖ = 3 / 4 := by
        rw [norm_smul, show ‖planeDir 0‖ = 1 by simp [planeDir]]
        norm_num
      rw [mem_ball, dist_eq_norm] at hz
      have h1 := norm_le_norm_add_norm_sub' z ((3 / 4 : ℝ) • planeDir 0)
      have h2 := norm_le_norm_add_norm_sub' ((3 / 4 : ℝ) • planeDir 0) z
      rw [norm_sub_rev] at h2
      refine ⟨?_, ?_⟩
      · rw [zero_add, pow_one]
        linarith
      · rw [pow_zero]
        linarith
    intro h0
    have h1 := (lintegral_eq_zero_iff hwm).1 (le_antisymm
      ((lintegral_mono_set hsub).trans_eq h0) (zero_le _))
    have h2 : ∀ᵐ z ∂(volume.restrict (ball ((3 / 4 : ℝ) • planeDir 0) (1 / 8))), False := by
      filter_upwards [h1, ae_restrict_mem measurableSet_ball] with z hz hm
      have h3 : 0 < ‖z‖ := by
        have := (hsub hm).1
        exact lt_trans (by positivity) this
      have h4 : (0 : ℝ≥0∞) < w z := ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos h3 _)
      exact absurd hz h4.ne'
    rw [ae_iff] at h2
    simp only [not_false_eq_true, setOf_true, Measure.restrict_apply_univ] at h2
    exact (measure_ball_pos volume _ (by norm_num : (0 : ℝ) < 1 / 8)).ne' h2
  have hrlt : ENNReal.ofReal r < 1 ↔ δ < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos, hr,
      Real.rpow_lt_one_iff_of_pos two_pos]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · linarith
      · norm_num at h
    · intro h
      exact Or.inl ⟨one_lt_two, by linarith⟩
  rw [h1, hI, ← hrlt]
  constructor
  · intro h
    by_contra hc
    rw [tsub_eq_zero_of_le (not_lt.1 hc), ENNReal.inv_zero, ENNReal.top_mul hI00] at h
    exact lt_irrefl _ h
  · intro h
    refine ENNReal.mul_lt_top ?_ hI0t.lt_top
    exact ENNReal.inv_lt_top.2 (tsub_pos_of_lt h)

theorem weight_lintegral_lt_top {δ : ℝ} (hδ : δ < 1) :
    ∫⁻ w in bubbleDisc, ENNReal.ofReal (‖w‖ ^ (-2 * δ)) < ⊤ := by
  have h := ((integrableOn_weight δ).2 hδ).hasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun w => ?_) h
  rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-! ### Bounds on the data -/

def Bounds (m K : ℕ) (h : ι → ℕ → ℕ → PlaneCoord → ℝ) (M S : ℝ≥0∞) : Prop :=
  (∀ i a b, a + b ≤ K → a + b + m ≤ 1 → ∀ w ∈ bubbleDisc, w ≠ 0 →
    ‖h i a b w‖ₑ ≤ M * ‖w‖ₑ ^ (1 - (a + b + m))) ∧
  (∀ i a b, a + b ≤ K → 2 ≤ a + b + m → sqD (h i a b) ≤ S)

theorem coeff_bound {c : PlaneCoord → ℝ} (hc : Continuous c) {p : ℕ}
    (hhom : ∀ (t : ℝ) (w : PlaneCoord), c (t • w) = t ^ p * c w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : PlaneCoord, w ≠ 0 → |c w| ≤ B * ‖w‖ ^ p := by
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : PlaneCoord) 1).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun w hw => ?_⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hs : ‖w‖⁻¹ • w ∈ sphere (0 : PlaneCoord) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 : c w = ‖w‖ ^ p * c (‖w‖⁻¹ • w) := by
    rw [← hhom, smul_inv_smul₀ hn.ne']
  have h2 := hB _ hs
  rw [Real.norm_eq_abs] at h2
  rw [h1, abs_mul, abs_of_nonneg (pow_nonneg hn.le _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h2.trans (le_max_left _ _)) (pow_nonneg hn.le _)

theorem enorm_add_sq (x y : ℝ) : ‖x + y‖ₑ ^ 2 ≤ 2 * (‖x‖ₑ ^ 2 + ‖y‖ₑ ^ 2) := by
  have h1 : ‖x + y‖ₑ ≤ ‖x‖ₑ + ‖y‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_add _ _)
  have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow ‖x‖ₑ ‖y‖ₑ (p := 2) (by norm_num)
  norm_num at h2
  exact (pow_le_pow_left' h1 2).trans h2

theorem tm_bound {δ : ℝ} (hδ : δ < 1) {m K : ℕ} {τ : Term ι} {n : ℕ} (hτ : Good m n τ)
    (hnK : n ≤ K) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (dir : EndDirection) (N : ℝ)
      (h : ι → ℕ → ℕ → PlaneCoord → ℝ) (M S : ℝ≥0∞), (∀ i a b, Measurable (h i a b)) →
      Bounds m K h M S →
      ∫⁻ y in (dir.region N).period, ‖tm δ dir N h τ y‖ₑ ^ 2 ≤ C * (M ^ 2 + S) := by
  obtain ⟨hc, hhom, hn⟩ := hτ
  obtain ⟨B, hB0, hB⟩ := coeff_bound hc.continuous hhom
  set I := ∫⁻ w in bubbleDisc, ENNReal.ofReal (‖w‖ ^ (-2 * δ)) with hI
  have hIt : I < ⊤ := weight_lintegral_lt_top hδ
  refine ⟨ENNReal.ofReal (B ^ 2) * (I + 1), ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.2 ⟨hIt, ENNReal.one_lt_top⟩), fun dir N h M S hhm hb => ?_⟩
  set p := τ.a + τ.b + m with hp
  set g : PlaneCoord → ℝ≥0∞ := fun w =>
    ENNReal.ofReal (‖w‖ ^ (-2 * δ)) * ‖τ.c w * h τ.i τ.a τ.b w‖ₑ ^ 2 with hg
  have hpt : ∀ y, ‖tm δ dir N h τ y‖ₑ ^ 2 = g (bubbleParam dir N y) := by
    intro y
    have hw : ‖bubbleParam dir N y‖ ^ (-2 * δ)
        = Real.exp (δ * (dir.outwardSign * (y 1 - N))) ^ 2 := by
      rw [norm_bubble, ← Real.exp_mul, sq, ← Real.exp_add]
      congr 1
      ring
    unfold tm
    rw [hg]
    dsimp only
    rw [hw, enorm_mul, mul_pow, Real.enorm_eq_ofReal (Real.exp_pos _).le,
      ← ENNReal.ofReal_pow (Real.exp_pos _).le]
  simp only [hpt]
  refine (lintegral_period_bubble dir N g).trans ?_
  have hne : ∀ᵐ w ∂(volume.restrict bubbleDisc), w ≠ (0 : PlaneCoord) :=
    ae_restrict_of_ae (by
      rw [ae_iff]
      simp)
  have hweight : Measurable fun w : PlaneCoord => ENNReal.ofReal (‖w‖ ^ (-2 * δ)) :=
    (measurable_norm.pow_const _).ennreal_ofReal
  -- the coefficient times the data, in `ℝ≥0∞`
  have hcw : ∀ w : PlaneCoord, w ≠ 0 →
      ‖τ.c w‖ₑ ≤ ENNReal.ofReal B * ‖w‖ₑ ^ p := by
    intro w hw
    rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm_eq_enorm w, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul hB0]
    exact ENNReal.ofReal_le_ofReal (hB w hw)
  have hinv : ∀ w : PlaneCoord, w ≠ 0 →
      ENNReal.ofReal ((‖w‖ ^ 2)⁻¹) * ‖w‖ₑ ^ 2 = 1 := by
    intro w hw
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    rw [← ofReal_norm_eq_enorm w, ← ENNReal.ofReal_pow hn.le,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  by_cases hp1 : p ≤ 1
  · have hbound : ∀ᵐ w ∂(volume.restrict bubbleDisc),
        ENNReal.ofReal ((‖w‖ ^ 2)⁻¹) * g w
          ≤ ENNReal.ofReal (B ^ 2) * M ^ 2 * ENNReal.ofReal (‖w‖ ^ (-2 * δ)) := by
      filter_upwards [hne, ae_restrict_mem measurableSet_ball] with w hw hwD
      have h1 := hb.1 τ.i τ.a τ.b (hn.trans hnK) hp1 w hwD hw
      have h2 : ‖τ.c w * h τ.i τ.a τ.b w‖ₑ ≤ ENNReal.ofReal B * M * ‖w‖ₑ := by
        rw [enorm_mul]
        refine (mul_le_mul' (hcw w hw) h1).trans (le_of_eq ?_)
        have e : ‖w‖ₑ ^ p * ‖w‖ₑ ^ (1 - p) = ‖w‖ₑ := by
          rw [← pow_add, show p + (1 - p) = 1 by omega, pow_one]
        calc ENNReal.ofReal B * ‖w‖ₑ ^ p * (M * ‖w‖ₑ ^ (1 - p))
            = ENNReal.ofReal B * M * (‖w‖ₑ ^ p * ‖w‖ₑ ^ (1 - p)) := by ring
          _ = _ := by rw [e]
      rw [hg]
      dsimp only
      refine (mul_le_mul_left' (mul_le_mul_left' (pow_le_pow_left' h2 2) _) _).trans
        (le_of_eq ?_)
      rw [ENNReal.ofReal_pow hB0]
      calc ENNReal.ofReal ((‖w‖ ^ 2)⁻¹) * (ENNReal.ofReal (‖w‖ ^ (-2 * δ))
            * (ENNReal.ofReal B * M * ‖w‖ₑ) ^ 2)
          = (ENNReal.ofReal ((‖w‖ ^ 2)⁻¹) * ‖w‖ₑ ^ 2)
            * (ENNReal.ofReal B ^ 2 * M ^ 2 * ENNReal.ofReal (‖w‖ ^ (-2 * δ))) := by ring
        _ = _ := by rw [hinv w hw, one_mul]
    refine (lintegral_mono_ae hbound).trans ?_
    rw [lintegral_const_mul _ hweight, ← hI, mul_assoc, mul_assoc]
    refine mul_le_mul_left' ?_ _
    calc M ^ 2 * I ≤ (M ^ 2 + S) * (I + 1) := mul_le_mul' le_self_add le_self_add
      _ = (I + 1) * (M ^ 2 + S) := mul_comm _ _
  · have hp2 : 2 ≤ p := by omega
    have hbound : ∀ᵐ w ∂(volume.restrict bubbleDisc),
        ENNReal.ofReal ((‖w‖ ^ 2)⁻¹) * g w
          ≤ ENNReal.ofReal (B ^ 2) * ‖h τ.i τ.a τ.b w‖ₑ ^ 2 := by
      filter_upwards [hne, ae_restrict_mem measurableSet_ball] with w hw hwD
      have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
      have hw1 : ‖w‖ < 1 := by simpa [bubbleDisc] using hwD
      have h2 : ‖τ.c w‖ₑ ≤ ENNReal.ofReal B * ‖w‖ₑ ^ 2 := by
        refine (hcw w hw).trans (mul_le_mul_left' ?_ _)
        refine pow_le_pow_right_of_le_one' ?_ hp2
        rw [← ofReal_norm_eq_enorm w, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hw1.le
      have h3 : ENNReal.ofReal (‖w‖ ^ (-2 * δ)) * ‖w‖ₑ ^ 2 ≤ 1 := by
        rw [← ofReal_norm_eq_enorm w, ← ENNReal.ofReal_pow hwn.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hwn.le _), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_add hwn]
        refine Real.rpow_le_one hwn.le hw1.le ?_
        push_cast
        linarith
      rw [hg]
      dsimp only
      rw [enorm_mul, mul_pow]
      refine (mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_right'
        (pow_le_pow_left' h2 2) _) _) _).trans ?_
      rw [ENNReal.ofReal_pow hB0]
      calc ENNReal.ofReal ((‖w‖ ^ 2)⁻¹) * (ENNReal.ofReal (‖w‖ ^ (-2 * δ))
            * ((ENNReal.ofReal B * ‖w‖ₑ ^ 2) ^ 2 * ‖h τ.i τ.a τ.b w‖ₑ ^ 2))
          = (ENNReal.ofReal ((‖w‖ ^ 2)⁻¹) * ‖w‖ₑ ^ 2)
            * (ENNReal.ofReal (‖w‖ ^ (-2 * δ)) * ‖w‖ₑ ^ 2)
            * (ENNReal.ofReal B ^ 2 * ‖h τ.i τ.a τ.b w‖ₑ ^ 2) := by ring
        _ ≤ 1 * 1 * (ENNReal.ofReal B ^ 2 * ‖h τ.i τ.a τ.b w‖ₑ ^ 2) :=
          mul_le_mul_right' (mul_le_mul' (hinv w hw).le h3) _
        _ = _ := by rw [one_mul, one_mul]
    refine (lintegral_mono_ae hbound).trans ?_
    rw [lintegral_const_mul _ (show Measurable fun w => ‖h τ.i τ.a τ.b w‖ₑ ^ 2 from
      (hhm _ _ _).enorm.pow_const 2), mul_assoc]
    refine mul_le_mul_left' ?_ _
    refine (hb.2 τ.i τ.a τ.b (hn.trans hnK) hp2).trans ?_
    calc S ≤ (I + 1) * (M ^ 2 + S) := by
          calc S = 1 * S := (one_mul _).symm
            _ ≤ (I + 1) * (M ^ 2 + S) := mul_le_mul' le_add_self le_add_self

theorem asm_bound {δ : ℝ} (hδ : δ < 1) {m K n : ℕ} (hnK : n ≤ K) :
    ∀ E : List (Term ι), (∀ τ ∈ E, Good m n τ) →
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (dir : EndDirection) (N : ℝ)
      (h : ι → ℕ → ℕ → PlaneCoord → ℝ) (M S : ℝ≥0∞), (∀ i a b, Measurable (h i a b)) →
      Bounds m K h M S →
      ∫⁻ y in (dir.region N).period, ‖asm δ dir N h E y‖ₑ ^ 2 ≤ C * (M ^ 2 + S)
  | [], _ => ⟨0, ENNReal.zero_lt_top, fun dir N h M S _ _ => by simp [asm_nil]⟩
  | τ :: E, hE => by
    obtain ⟨C1, hC1, h1⟩ := tm_bound hδ (hE τ (List.mem_cons_self _ _)) hnK
    obtain ⟨C2, hC2, h2⟩ := asm_bound hδ hnK E fun σ hσ => hE σ (List.mem_cons_of_mem _ hσ)
    refine ⟨2 * (C1 + C2), ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.2 ⟨hC1, hC2⟩),
      fun dir N h M S hhm hb => ?_⟩
    have hmt : Measurable fun y => ‖tm δ dir N h τ y‖ₑ ^ 2 :=
      (measurable_tm (hE τ (List.mem_cons_self _ _)).1.continuous hhm).enorm.pow_const 2
    have hma : Measurable fun y => ‖asm δ dir N h E y‖ₑ ^ 2 :=
      (measurable_asm hhm E fun σ hσ =>
        (hE σ (List.mem_cons_of_mem _ hσ)).1.continuous).enorm.pow_const 2
    rw [asm_cons]
    refine (lintegral_mono fun y => enorm_add_sq _ _).trans ?_
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hmt, mul_assoc, add_mul]
    exact mul_le_mul_left' (add_le_add (h1 dir N h M S hhm hb) (h2 dir N h M S hhm hb)) _

theorem tm_periodic (δ : ℝ) (dir : EndDirection) (N : ℝ) (h : ι → ℕ → ℕ → PlaneCoord → ℝ)
    (τ : Term ι) (y : PlaneCoord) (q : ℤ) :
    tm δ dir N h τ (y + (q : ℝ) • planeDir 0) = tm δ dir N h τ y := by
  have h1 : (y + (q : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir]
  unfold tm
  rw [bubble_periodic, h1]

theorem asm_periodic (δ : ℝ) (dir : EndDirection) (N : ℝ) (h : ι → ℕ → ℕ → PlaneCoord → ℝ)
    (E : List (Term ι)) (y : PlaneCoord) (q : ℤ) :
    asm δ dir N h E (y + (q : ℝ) • planeDir 0) = asm δ dir N h E y := by
  unfold asm
  simp only [tm_periodic]

theorem good_flat {δ s : ℝ} {j : Fin 2} {m n : ℕ} {E : List (Term ι)}
    (hE : ∀ τ ∈ E, Good m n τ) : ∀ τ ∈ E.flatMap (step δ s j), Good m (n + 1) τ := by
  intro τ hτ
  obtain ⟨σ, hσ, hτσ⟩ := List.mem_flatMap.1 hτ
  exact good_step (hE σ hσ) τ hτσ

/-! ### The limit passage -/

theorem tendsto_of_sq_tendsto {a : ℕ → ℝ≥0∞} (h : Tendsto (fun n => a n ^ 2) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have h2 := h.ennrpow_const (1 / 2)
  have e : ∀ n, (a n ^ 2) ^ (1 / 2 : ℝ) = a n := fun n => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  simp only [e] at h2
  simpa using h2

/-- The data of a smooth approximating sequence. -/
structure Approximates (m K : ℕ) (u : ℕ → ι → PlaneCoord → ℝ)
    (h : ι → ℕ → ℕ → PlaneCoord → ℝ) (M S : ℝ≥0∞) : Prop where
  smooth : ∀ n i, Smooth (u n i)
  meas : ∀ i a b, Measurable (h i a b)
  Mfin : M < ⊤
  Sfin : S < ⊤
  bounds : Bounds m K h M S
  conv : ∃ Mn Sn : ℕ → ℝ≥0∞, Tendsto Mn atTop (𝓝 0) ∧ Tendsto Sn atTop (𝓝 0) ∧
    ∀ n, Bounds m K (fun i a b w => jetOf (u n) i a b w - h i a b w) (Mn n) (Sn n)

theorem measurable_jetOf {u : ι → PlaneCoord → ℝ} (hu : ∀ i, Smooth (u i)) (i : ι) (a b : ℕ) :
    Measurable (jetOf u i a b) :=
  ((hu i).mD a b).continuous.measurable

section Limit

variable {δ : ℝ} {m K n : ℕ} {u : ℕ → ι → PlaneCoord → ℝ} {h : ι → ℕ → ℕ → PlaneCoord → ℝ}
  {M S : ℝ≥0∞}

/-- Local square integrability and `L¹` convergence on compact subsets of the strip. -/
theorem compact_conv (hδ : δ < 1) (hA : Approximates m K u h M S) (hnK : n ≤ K)
    {E : List (Term ι)} (hE : ∀ τ ∈ E, Good m n τ) (dir : EndDirection) (N : ℝ)
    {Kc : Set PlaneCoord} (hK : IsCompact Kc) (hKs : Kc ⊆ (dir.region N).strip) :
    IntegrableOn (asm δ dir N h E) Kc ∧
      Tendsto (fun k => ∫⁻ y in Kc,
        ‖asm δ dir N (jetOf (u k)) E y - asm δ dir N h E y‖ₑ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hest⟩ := asm_bound hδ hnK E hE
  obtain ⟨q, hq⟩ := lintegral_compact_le dir N hK hKs
  have hc : ∀ τ ∈ E, Continuous τ.c := fun τ hτ => (hE τ hτ).1.continuous
  have hfin : volume Kc < ⊤ := hK.measure_lt_top
  have hsq : ∀ (h' : ι → ℕ → ℕ → PlaneCoord → ℝ) (M' S' : ℝ≥0∞),
      (∀ i a b, Measurable (h' i a b)) → Bounds m K h' M' S' →
      ∫⁻ y in Kc, ‖asm δ dir N h' E y‖ₑ ^ 2 ≤ q * (C * (M' ^ 2 + S')) := by
    intro h' M' S' hm hb
    refine (hq _ ((measurable_asm hm E hc).enorm.pow_const 2) fun y z => ?_).trans ?_
    · rw [asm_periodic]
    · exact mul_le_mul_left' (hest dir N h' M' S' hm hb) _
  constructor
  · have hmem : Memℒp (asm δ dir N h E) 2 (volume.restrict Kc) := by
      refine ⟨(measurable_asm hA.meas E hc).aestronglyMeasurable, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) (LT.lt.ne ?_)
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      refine (hsq h M S hA.meas hA.bounds).trans_lt ?_
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (ENNReal.mul_lt_top hC (ENNReal.add_lt_top.2
          ⟨ENNReal.pow_lt_top hA.Mfin 2, hA.Sfin⟩))
    have : IsFiniteMeasure (volume.restrict Kc) := ⟨by simpa using hfin⟩
    exact hmem.integrable (by norm_num)
  · obtain ⟨Mn, Sn, hMn, hSn, hb⟩ := hA.conv
    refine tendsto_of_sq_tendsto ?_
    have hle : ∀ k, (∫⁻ y in Kc, ‖asm δ dir N (jetOf (u k)) E y - asm δ dir N h E y‖ₑ) ^ 2
        ≤ volume Kc * (q * (C * (Mn k ^ 2 + Sn k))) := by
      intro k
      have hm : ∀ i a b, Measurable fun w => jetOf (u k) i a b w - h i a b w := fun i a b =>
        (measurable_jetOf (hA.smooth k) i a b).sub (hA.meas i a b)
      have e : (fun y => ‖asm δ dir N (jetOf (u k)) E y - asm δ dir N h E y‖ₑ)
          = fun y => ‖asm δ dir N (fun i a b w => jetOf (u k) i a b w - h i a b w) E y‖ₑ := by
        funext y
        rw [asm_sub]
      rw [e]
      refine (cauchy_schwarz _ (measurable_asm hm E hc).enorm.aemeasurable).trans ?_
      rw [Measure.restrict_apply_univ]
      exact mul_le_mul_left' (hsq _ _ _ hm (hb k)) _
    have h0 : Tendsto (fun k => volume Kc * (q * (C * (Mn k ^ 2 + Sn k)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => Mn k ^ 2 + Sn k) atTop (𝓝 0) := by
        have := (ENNReal.Tendsto.pow (n := 2) hMn).add hSn
        simpa using this
      have h2 := ENNReal.Tendsto.const_mul h1 (a := C) (Or.inr hC.ne)
      have h3 := ENNReal.Tendsto.const_mul h2 (a := (q : ℝ≥0∞))
        (Or.inr (ENNReal.natCast_ne_top q))
      have h4 := ENNReal.Tendsto.const_mul h3 (a := volume Kc) (Or.inr hfin.ne)
      simpa using h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => zero_le _) hle

theorem locally_int (hδ : δ < 1) (hA : Approximates m K u h M S) (hnK : n ≤ K)
    {E : List (Term ι)} (hE : ∀ τ ∈ E, Good m n τ) (dir : EndDirection) (N : ℝ) :
    LocallyIntegrableOn (asm δ dir N h E) (dir.region N).strip volume := by
  rw [locallyIntegrableOn_iff (isOpen_strip' dir N).isLocallyClosed]
  exact fun Kc hKs hK => (compact_conv hδ hA hnK hE dir N hK hKs).1

/-- The pairing with a test function passes to the limit. -/
theorem tendsto_pairing (hδ : δ < 1) (hA : Approximates m K u h M S) (hnK : n ≤ K)
    {E : List (Term ι)} (hE : ∀ τ ∈ E, Good m n τ) (dir : EndDirection) (N : ℝ)
    {ψ : PlaneCoord → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ (dir.region N).strip) :
    Tendsto (fun k => ∫ y in (dir.region N).strip, asm δ dir N (jetOf (u k)) E y * ψ y) atTop
      (𝓝 (∫ y in (dir.region N).strip, asm δ dir N h E y * ψ y)) := by
  set Ω := (dir.region N).strip with hΩ
  set Kc := tsupport ψ with hKc
  have hK : IsCompact Kc := hψc
  obtain ⟨Bψ, hBψ⟩ := hψ.bounded_above_of_compact_support hψc
  have hz : ∀ (F : PlaneCoord → ℝ) (y), y ∉ Kc → F y * ψ y = 0 := fun F y hy => by
    rw [image_eq_zero_of_nmem_tsupport hy, mul_zero]
  have hint : ∀ F : PlaneCoord → ℝ, IntegrableOn F Kc →
      Integrable (fun y => F y * ψ y) (volume.restrict Ω) := by
    intro F hF
    have h1 : IntegrableOn (fun y => F y * ψ y) Kc := hF.mul_continuousOn hψ.continuousOn hK
    have h2 : Integrable (fun y => F y * ψ y) volume := by
      refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
      intro y hy
      by_contra hc
      exact hy (hz F y hc)
    exact h2.restrict
  obtain ⟨h1, h2⟩ := compact_conv hδ hA hnK hE dir N hK hψs
  have hsm : ∀ k, Continuous (asm δ dir N (jetOf (u k)) E) := fun k =>
    (smooth_asm (hA.smooth k) E fun τ hτ => (hE τ hτ).1).continuous
  refine tendsto_integral_of_L1 _ (hint _ h1) (Eventually.of_forall fun k =>
    hint _ ((hsm k).continuousOn.integrableOn_compact hK)) ?_
  have hle : ∀ k, ∫⁻ y in Ω, ‖asm δ dir N (jetOf (u k)) E y * ψ y - asm δ dir N h E y * ψ y‖ₑ
      ≤ ENNReal.ofReal Bψ
        * ∫⁻ y in Kc, ‖asm δ dir N (jetOf (u k)) E y - asm δ dir N h E y‖ₑ := by
    intro k
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hK.measurableSet]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun y => ?_)
    by_cases hy : y ∈ Kc
    · rw [indicator_of_mem hy, ← sub_mul, enorm_mul, mul_comm]
      refine mul_le_mul_right' ?_ _
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hBψ y)
    · rw [indicator_of_not_mem hy, image_eq_zero_of_nmem_tsupport hy]
      simp
  have h0 := ENNReal.Tendsto.const_mul h2 (a := ENNReal.ofReal Bψ)
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ => zero_le _) hle

theorem weak_limit (hδ : δ < 1) (hA : Approximates m K u h M S) (hnK : n + 1 ≤ K)
    {E : List (Term ι)} (hE : ∀ τ ∈ E, Good m n τ) (dir : EndDirection) (N : ℝ) (j : Fin 2) :
    chartWeakDeriv (dir.region N).strip (planeDir j) (asm δ dir N h E)
      (asm δ dir N h (E.flatMap (step δ dir.outwardSign j))) := by
  have hn : n ≤ K := (Nat.le_succ n).trans hnK
  have hE' := good_flat (δ := δ) (s := dir.outwardSign) (j := j) hE
  refine ⟨locally_int hδ hA hn hE dir N, locally_int hδ hA hnK hE' dir N, fun φ hφ => ?_⟩
  set ψ : PlaneCoord → ℝ := fun y => fderiv ℝ φ y (planeDir j) with hψ
  have hφc : Continuous φ := (hφ.1 0).continuous
  have hψc : Continuous ψ :=
    (((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const)
  have hsupp : Function.support ψ ⊆ Function.support (fderiv ℝ φ) := by
    intro y hy h0
    exact hy (by simp only [hψ, h0, ContinuousLinearMap.zero_apply])
  have hψs : tsupport ψ ⊆ tsupport φ :=
    (closure_mono hsupp).trans (tsupport_fderiv_subset ℝ)
  have hψk : HasCompactSupport ψ := hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hψs
  have t1 := tendsto_pairing hδ hA hn hE dir N hψc hψk (hψs.trans hφ.2.2)
  have t2 := tendsto_pairing hδ hA hnK hE' dir N hφc hφ.2.1 hφ.2.2
  have heq : ∀ k, (∫ y in (dir.region N).strip, asm δ dir N (jetOf (u k)) E y * ψ y)
      = -(∫ y in (dir.region N).strip,
        asm δ dir N (jetOf (u k)) (E.flatMap (step δ dir.outwardSign j)) y * φ y) := by
    intro k
    set W := asm δ dir N (jetOf (u k)) E with hW
    have hWs : Smooth W := smooth_asm (hA.smooth k) E fun τ hτ => (hE τ hτ).1
    have hW' : ∀ y, asm δ dir N (jetOf (u k)) (E.flatMap (step δ dir.outwardSign j)) y
        = fderiv ℝ W y (planeDir j) := fun y =>
      (dd_asm (hA.smooth k) j y E fun τ hτ => (hE τ hτ).1).symm
    have hfull : ∀ (F g : PlaneCoord → ℝ), tsupport g ⊆ (dir.region N).strip →
        ∫ y in (dir.region N).strip, F y * g y = ∫ y, F y * g y := by
      intro F g hg
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      rw [image_eq_zero_of_nmem_tsupport fun h => hy (hg h), mul_zero]
    simp only [hW']
    rw [hfull _ _ (hψs.trans hφ.2.2), hfull _ _ hφ.2.2]
    have hdW : Continuous fun y => fderiv ℝ W y (planeDir j) :=
      ((hWs 1).continuous_fderiv le_rfl).clm_apply continuous_const
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hdW.mul hφc).integrable_of_hasCompactSupport hφ.2.1.mul_left)
      (((hWs 0).continuous.mul hψc).integrable_of_hasCompactSupport hψk.mul_left)
      (((hWs 0).continuous.mul hφc).integrable_of_hasCompactSupport hφ.2.1.mul_left)
      ((hWs 1).differentiable le_rfl) ((hφ.1 1).differentiable le_rfl)
  have t3 := t2.neg
  simp only [← heq] at t3
  exact tendsto_nhds_unique t1 t3

end Limit

/-! ### The jet on the end -/

def wordOf (ab : ℕ × ℕ) : List (Fin 2) := List.replicate ab.1 0 ++ List.replicate ab.2 1

theorem map_wordOf (ab : ℕ × ℕ) : (wordOf ab).map planeDir = chartDirectionWord ab := by
  simp [wordOf, chartDirectionWord]

theorem end_jet {δ : ℝ} (hδ : δ < 1) (m K : ℕ) (dir : EndDirection) (E0 : List (Term ι))
    (hE0 : ∀ τ ∈ E0, Good m 0 τ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (N : ℝ) (u : ℕ → ι → PlaneCoord → ℝ)
      (h : ι → ℕ → ℕ → PlaneCoord → ℝ) (M S : ℝ≥0∞), Approximates m K u h M S →
      ∀ f : PlaneCoord → ℝ, f =ᵐ[volume.restrict (dir.region N).strip] asm δ dir N h E0 →
      ∃ G, HasEndWeakJet (dir.region N) K f G ∧
        endJetNormPow (dir.region N) K G ≤ C * (M ^ 2 + S) := by
  set E := terms δ dir.outwardSign E0 with hE
  have hgood : ∀ w : List (Fin 2), ∀ τ ∈ E w, Good m w.length τ := good_terms hE0
  have hlen : ∀ ab ∈ chartMultiIndices K, (wordOf ab).length ≤ K := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    simpa [wordOf] using hab.2
  have hC : ∀ ab : ℕ × ℕ, ∃ C : ℝ≥0∞, C < ⊤ ∧ (ab ∈ chartMultiIndices K →
      ∀ (N : ℝ) (h : ι → ℕ → ℕ → PlaneCoord → ℝ) (M S : ℝ≥0∞), (∀ i a b, Measurable (h i a b)) →
      Bounds m K h M S →
      ∫⁻ y in (dir.region N).period, ‖asm δ dir N h (E (wordOf ab)) y‖ₑ ^ 2
        ≤ C * (M ^ 2 + S)) := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices K
    · obtain ⟨C, hC, hb⟩ := asm_bound hδ (hlen ab hab) _ (hgood (wordOf ab))
      exact ⟨C, hC, fun _ N h M S => hb dir N h M S⟩
    · exact ⟨0, ENNReal.zero_lt_top, fun h => absurd h hab⟩
  choose C hCt hCb using hC
  refine ⟨∑ ab ∈ chartMultiIndices K, C ab, ENNReal.sum_lt_top.2 fun ab _ => hCt ab,
    fun N u h M S hA f hf => ?_⟩
  have hword : ∀ w : List (Fin 2), w.length ≤ K →
      chartWeakDerivWord (dir.region N).strip (w.map planeDir) f (asm δ dir N h (E w)) := by
    intro w
    induction w with
    | nil => exact fun _ => hf
    | cons j w ih =>
      intro hw
      rw [List.length_cons] at hw
      refine ⟨_, ih (by omega), ?_⟩
      exact weak_limit hδ hA hw (hgood w) dir N j
  have hb : ∀ ab ∈ chartMultiIndices K,
      ∫⁻ y in (dir.region N).period,
        (‖asm δ dir N h (E (wordOf ab)) y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ C ab * (M ^ 2 + S) := by
    intro ab hab
    simp only [ENNReal.rpow_two]
    exact hCb ab hab N h M S hA.meas hA.bounds
  have hfin : M ^ 2 + S < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.pow_lt_top hA.Mfin 2, hA.Sfin⟩
  refine ⟨fun ab => asm δ dir N h (E (wordOf ab)), fun ab hab => ⟨?_, ?_⟩, ?_⟩
  · have := hword (wordOf ab) (hlen ab hab)
    rwa [map_wordOf] at this
  · exact (hb ab hab).trans_lt (ENNReal.mul_lt_top (hCt ab) hfin)
  · unfold endJetNormPow
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hb

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback
end
