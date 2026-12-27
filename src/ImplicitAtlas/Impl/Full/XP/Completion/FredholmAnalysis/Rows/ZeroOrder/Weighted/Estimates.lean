import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Far
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

/-!
# Quantitative estimates for multiplication by coefficients

The qualitative statements "multiplication by a smooth coefficient with bounded derivatives
preserves `W^{n,2}`" are made quantitative here: the norm of the product is bounded by an
explicit multiple of the uniform bound of the derivatives.  On an end the estimate also works
when the coefficient and all its derivatives vanish outside a set `P`, in which case only the
`L²` norms over `P` of the jet of the other factor enter.  Used for the compactness of the order
zero part on the weighted row (Pardon, arXiv:1309.2370v6, §B.5, §C.5).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (IsWordJet SmoothOnAll DerBdd DerBdd.uniform derBdd_exp endNorm_jet period_le_strip region_affine
    exponent_two null_line evalTerms termsXY)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
  (sobolev_zero sobolev_add endSobolev_zero endSobolev_add endNorm_add_le endNorm_zero
    endJet_memLp lintegral_sq_lt_top)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange (eval_le)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
  (cut cut_bound cut_zero cut_one cut_periodic cut_smooth lp_le_sum cnorm_le_sum le_cnorm)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Bound
  (mul_memLp mem_idx idx_mono chart_mul end_decay)
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra (chartNorm_add_le chartNorm_zero)
open scoped ENNReal Topology ContDiff Matrix

/-- The constant in the product estimate at order `n`. -/
def mulConst (n : ℕ) : ℝ := ((chartMultiIndices n).card : ℝ) ^ 2 * 2 ^ n

theorem mulConst_nonneg (n : ℕ) : 0 ≤ mulConst n := by
  unfold mulConst
  positivity

/-! ### Chart sets -/

theorem chart_mul_le {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ} (hn : 1 ≤ n)
    {α : PlaneCoord → ℝ} (hα : SmoothOnAll U α) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ m ≤ n, ∀ x ∈ U, ‖iteratedFDeriv ℝ m α x‖ ≤ C) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U n 2 f) :
    chartSobolevNorm U n 2 (fun x => α x * f x) ≤ mulConst n * C * chartSobolevNorm U n 2 f := by
  have hf' := hf
  obtain ⟨G, hG⟩ := hf'
  have hJ : IsWordJet U n f G := fun ab hab => (hG ab hab).1
  obtain ⟨h1, h2⟩ := mul_memLp (w := fun _ => (1 : ℝ)) hU le_rfl hn hα hC
    (fun m hm x hx => by rw [mul_one]; exact hb m hm x hx) (fun _ _ => zero_le_one) hJ
    (fun cd hcd => by
      simp only [one_mul]
      exact (hG cd hcd).2.norm)
  refine (cnorm_le_sum hU (fun ab hab => ⟨h1 ab hab, h2 ab hab⟩)).trans ?_
  set N := chartSobolevNorm U n 2 f with hN
  have N0 : 0 ≤ N := ENNReal.toReal_nonneg
  have each : ∀ ab ∈ chartMultiIndices n,
      (eLpNorm (evalTerms (termsXY α ab.2 ab.1) G) 2 (volume.restrict U)).toReal ≤
        (chartMultiIndices n).card * 2 ^ n * C * N := by
    intro ab hab
    have hae : ∀ᵐ x ∂volume.restrict U, |evalTerms (termsXY α ab.2 ab.1) G x| ≤
        (2 ^ n * C) * ∑ cd ∈ chartMultiIndices n, |G cd x| := by
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      exact eval_le hU hα (mem_idx.mp hab) hx hC (G := G) (fun _ m hm => hb m hm x hx)
    refine (lp_le_sum (chartMultiIndices n) G (volume.restrict U) (fun cd hcd => (hG cd hcd).2)
      (mul_nonneg (pow_nonneg zero_le_two _) hC) (h2 ab hab).1 hae).2.trans ?_
    have h3 : ∑ cd ∈ chartMultiIndices n, (eLpNorm (G cd) 2 (volume.restrict U)).toReal ≤
        (chartMultiIndices n).card * N := by
      refine (Finset.sum_le_sum fun cd hcd => (le_cnorm hU hf hJ hcd).2).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (pow_nonneg zero_le_two _) hC)).trans_eq ?_
    ring
  refine (Finset.sum_le_sum each).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold mulConst
  ring

theorem chart_sum_le {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ} {κ : Type*} (s : Finset κ)
    (g : κ → PlaneCoord → ℝ) (hg : ∀ j ∈ s, IsChartSobolev U n 2 (g j)) :
    IsChartSobolev U n 2 (fun x => ∑ j ∈ s, g j x) ∧
      chartSobolevNorm U n 2 (fun x => ∑ j ∈ s, g j x) ≤
        ∑ j ∈ s, chartSobolevNorm U n 2 (g j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨sobolev_zero, (chartNorm_zero U hU n 2 exponent_two).le⟩
  | @insert a t ha ih =>
    have h1 := hg a (Finset.mem_insert_self _ _)
    obtain ⟨h2, h3⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha]
    exact ⟨sobolev_add hU h1 h2,
      (chartNorm_add_le U hU n 2 exponent_two _ _ h1 h2).trans (add_le_add_left h3 _)⟩

variable {ι : Type} [Fintype ι]

theorem chartVec_mul_le {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ} (hn : 1 ≤ n)
    {M : PlaneCoord → Matrix ι ι ℝ} (hM : ∀ i j, SmoothOnAll U (fun x => M x i j))
    (hb : ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ m (fun y => M y i j) x‖ ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec U n 2 f →
      chartSobolevNormVec U n 2 (fun x => M x *ᵥ f x) ≤ K * chartSobolevNormVec U n 2 f := by
  choose C hC hCb using hb
  refine ⟨∑ i, ∑ j, mulConst n * C i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg
    fun j _ => mul_nonneg (mulConst_nonneg n) (hC i j), fun f hf => ?_⟩
  have fj : ∀ j, chartSobolevNorm U n 2 (fun x => f x j) ≤ chartSobolevNormVec U n 2 f :=
    fun j => Finset.single_le_sum (f := fun j => chartSobolevNorm U n 2 (fun x => f x j))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : (fun x => (M x *ᵥ f x) i) = fun x => ∑ j, M x i j * f x j := rfl
  rw [e]
  refine (chart_sum_le hU Finset.univ (fun j x => M x i j * f x j)
    (fun j _ => chart_mul hU hn (hM i j) (hC i j) (hCb i j) (hf j))).2.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (chart_mul_le hU hn (hM i j) (hC i j) (hCb i j) (hf j)).trans ?_
  exact mul_le_mul_of_nonneg_left (fj j) (mul_nonneg (mulConst_nonneg n) (hC i j))

/-! ### Ends -/

theorem end_mul_est {dir : EndDirection} {N : ℝ} {n : ℕ} (hn : 1 ≤ n) {α : PlaneCoord → ℝ}
    (hα : SmoothOnAll (dir.region N).strip α) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ m ≤ n, ∀ x ∈ (dir.region N).strip, ‖iteratedFDeriv ℝ m α x‖ ≤ C)
    {h : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasEndWeakJet (dir.region N) n h G) (P : Set PlaneCoord) (hPm : MeasurableSet P)
    (hP : ∀ x ∈ (dir.region N).strip, x ∉ P → ∀ m ≤ n, ‖iteratedFDeriv ℝ m α x‖ ≤ 0)
    {B : ℝ} (hB : ∀ cd ∈ chartMultiIndices n,
      (eLpNorm (G cd) 2 (volume.restrict (P ∩ (dir.region N).period))).toReal ≤ B) :
    endSobolevNorm (dir.region N) n (fun x => α x * h x) ≤ mulConst n * C * B := by
  have hU := (dir.region N).isOpen_strip
  have hJ : IsWordJet (dir.region N).strip n h G := fun ab hab => (hG ab hab).1
  have hGp : ∀ cd ∈ chartMultiIndices n, Memℒp (G cd) 2 (volume.restrict (dir.region N).period) :=
    fun cd hcd => endJet_memLp hn hG hcd
  obtain ⟨h1, h2⟩ := mul_memLp (w := fun _ => (1 : ℝ)) hU (period_le_strip dir N) hn hα hC
    (fun m hm x hx => by rw [mul_one]; exact hb m hm x hx) (fun _ _ => zero_le_one) hJ
    (fun cd hcd => by
      simp only [one_mul]
      exact (hGp cd hcd).norm)
  have hH : HasEndWeakJet (dir.region N) n (fun x => α x * h x)
      (fun ab => evalTerms (termsXY α ab.2 ab.1) G) :=
    fun ab hab => ⟨h1 ab hab, lintegral_sq_lt_top (h2 ab hab)⟩
  refine ((endNorm_jet hH fun ab hab => (h2 ab hab).1).2).trans ?_
  have each : ∀ ab ∈ chartMultiIndices n,
      (eLpNorm (evalTerms (termsXY α ab.2 ab.1) G) 2
        (volume.restrict (dir.region N).period)).toReal ≤
          (chartMultiIndices n).card * 2 ^ n * C * B := by
    intro ab hab
    have hae : ∀ᵐ x ∂volume.restrict (dir.region N).period,
        |evalTerms (termsXY α ab.2 ab.1) G x| ≤
          (2 ^ n * C) * ∑ cd ∈ chartMultiIndices n, |P.indicator (G cd) x| := by
      have hmem : ∀ᵐ x ∂volume.restrict (dir.region N).period, x ∈ (dir.region N).strip :=
        ae_mono (period_le_strip dir N) (ae_restrict_mem hU.measurableSet)
      filter_upwards [hmem] with x hx
      by_cases hxP : x ∈ P
      · have e : ∀ cd, P.indicator (G cd) x = G cd x := fun cd => indicator_of_mem hxP _
        simp only [e]
        exact eval_le hU hα (mem_idx.mp hab) hx hC (G := G) (fun _ m hm => hb m hm x hx)
      · have z := eval_le hU hα (mem_idx.mp hab) hx le_rfl (G := G)
          (fun _ m hm => hP x hx hxP m hm)
        rw [mul_zero, zero_mul] at z
        exact z.trans (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) hC)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    refine (lp_le_sum (chartMultiIndices n) (fun cd => P.indicator (G cd)) _
      (fun cd hcd => (hGp cd hcd).indicator hPm) (mul_nonneg (pow_nonneg zero_le_two _) hC)
      (h2 ab hab).1 hae).2.trans ?_
    have h3 : ∑ cd ∈ chartMultiIndices n,
        (eLpNorm (P.indicator (G cd)) 2 (volume.restrict (dir.region N).period)).toReal ≤
          (chartMultiIndices n).card * B := by
      refine (Finset.sum_le_sum fun cd hcd => ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hPm, Measure.restrict_restrict hPm]
      exact hB cd hcd
    refine (mul_le_mul_of_nonneg_left h3 (mul_nonneg (pow_nonneg zero_le_two _) hC)).trans_eq ?_
    ring
  refine (Finset.sum_le_sum each).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold mulConst
  ring

theorem end_mul_le {dir : EndDirection} {N : ℝ} {n : ℕ} (hn : 1 ≤ n) {α : PlaneCoord → ℝ}
    (hα : SmoothOnAll (dir.region N).strip α) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ m ≤ n, ∀ x ∈ (dir.region N).strip, ‖iteratedFDeriv ℝ m α x‖ ≤ C)
    {h : PlaneCoord → ℝ} (hh : IsEndSobolev (dir.region N) n h) :
    endSobolevNorm (dir.region N) n (fun x => α x * h x) ≤
      mulConst n * C * endSobolevNorm (dir.region N) n h := by
  obtain ⟨-, G, hG⟩ := hh
  refine end_mul_est hn hα hC hb hG univ MeasurableSet.univ
    (fun x _ hx => absurd (mem_univ x) hx) (fun cd hcd => ?_)
  rw [univ_inter]
  exact (endNorm_jet hG fun ab hab => (endJet_memLp hn hG hab).1).1 cd hcd

/-- The norm of a lower order is controlled by the norm of a higher order. -/
theorem end_order_le {dir : EndDirection} {N : ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {h : PlaneCoord → ℝ} (hh : IsEndSobolev (dir.region N) n h) :
    endSobolevNorm (dir.region N) m h ≤
      (chartMultiIndices m).card * endSobolevNorm (dir.region N) n h := by
  obtain ⟨-, G, hG⟩ := hh
  have hn : 1 ≤ n := hm.trans hmn
  have hG' : HasEndWeakJet (dir.region N) m h G := fun ab hab => hG ab (idx_mono hmn hab)
  refine ((endNorm_jet hG' fun ab hab => (endJet_memLp hm hG' hab).1).2).trans ?_
  refine (Finset.sum_le_sum fun ab hab => (endNorm_jet hG fun ab hab =>
    (endJet_memLp hn hG hab).1).1 ab (idx_mono hmn hab)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

theorem end_sum_le {dir : EndDirection} {N : ℝ} {n : ℕ} (hn : 1 ≤ n) {κ : Type*} (s : Finset κ)
    (g : κ → PlaneCoord → ℝ) (hg : ∀ j ∈ s, IsEndSobolev (dir.region N) n (g j)) :
    IsEndSobolev (dir.region N) n (fun x => ∑ j ∈ s, g j x) ∧
      endSobolevNorm (dir.region N) n (fun x => ∑ j ∈ s, g j x) ≤
        ∑ j ∈ s, endSobolevNorm (dir.region N) n (g j) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨endSobolev_zero, (endNorm_zero hn).le⟩
  | @insert a t ha ih =>
    have h1 := hg a (Finset.mem_insert_self _ _)
    obtain ⟨h2, h3⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha]
    exact ⟨endSobolev_add hn h1 h2,
      (endNorm_add_le hn h1 h2).trans (add_le_add_left h3 _)⟩

/-! ### The norm on a finite piece dominates the jet -/

theorem finite_period_le_strip (a b : ℝ) :
    volume.restrict (CylinderRegion.finite a b).period ≤
      volume.restrict (CylinderRegion.finite a b).strip := by
  refine Measure.restrict_mono_ae ?_
  have h1 : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 1 ≠ a := by
    rw [ae_iff]
    simpa using null_line a
  have h2 : ∀ᵐ y ∂(volume : Measure PlaneCoord), y 1 ≠ b := by
    rw [ae_iff]
    simpa using null_line b
  filter_upwards [h1, h2] with y ha hb hy
  obtain ⟨-, -, hya, hyb⟩ := hy
  exact ⟨lt_of_le_of_ne hya (Ne.symm ha), lt_of_le_of_ne hyb hb⟩

theorem jet_le_finite {a b : ℝ} {n : ℕ} {g : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasEndWeakJet (CylinderRegion.finite a b) n g G) {ab : ℕ × ℕ}
    (hab : ab ∈ chartMultiIndices n) :
    Memℒp (G ab) 2 (volume.restrict (CylinderRegion.finite a b).period) →
      (eLpNorm (G ab) 2 (volume.restrict (CylinderRegion.finite a b).period)).toReal ≤
        endSobolevNorm (CylinderRegion.finite a b) n g := by
  intro _
  have e : (⨅ (G' : ℕ × ℕ → PlaneCoord → ℝ)
      (_ : HasEndWeakJet (CylinderRegion.finite a b) n g G'),
        endJetNormPow (CylinderRegion.finite a b) n G') =
      endJetNormPow (CylinderRegion.finite a b) n G := by
    refine le_antisymm (iInf₂_le G hG) (le_iInf₂ fun G' hG' => le_of_eq ?_)
    refine Finset.sum_congr rfl fun cd hcd => lintegral_congr_ae ?_
    have e : G cd =ᵐ[volume.restrict (CylinderRegion.finite a b).strip] G' cd :=
      weakWordUnique_ae _ (CylinderRegion.isOpen_strip _) _ _ _ _ _ EventuallyEq.rfl
        (hG cd hcd).1 (hG' cd hcd).1
    filter_upwards [e.filter_mono (ae_mono (finite_period_le_strip a b))] with x hx
    rw [hx]
  have h1 : eLpNorm (G ab) 2 (volume.restrict (CylinderRegion.finite a b).period) =
      (∫⁻ y in (CylinderRegion.finite a b).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num [enorm_eq_nnnorm]
  unfold endSobolevNorm
  rw [e, h1]
  refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_)
    (ENNReal.rpow_le_rpow ?_ (by norm_num))
  · exact (ENNReal.sum_lt_top.2 fun cd hcd => (hG cd hcd).2).ne
  · exact Finset.single_le_sum (f := fun cd =>
      ∫⁻ y in (CylinderRegion.finite a b).period, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ))
      (fun _ _ => zero_le _) hab

/-! ### Derivative bounds -/

theorem deriv_zero_of_open {O : Set PlaneCoord} (hO : IsOpen O) {f : PlaneCoord → ℝ}
    (h : EqOn f 0 O) {x : PlaneCoord} (hx : x ∈ O) (m : ℕ) : iteratedFDeriv ℝ m f x = 0 := by
  rw [← iteratedFDerivWithin_of_isOpen m hO hx, iteratedFDerivWithin_congr h hx m,
    iteratedFDerivWithin_of_isOpen m hO hx]
  have h0 : (0 : PlaneCoord → ℝ) = fun _ => 0 := rfl
  rw [h0, iteratedFDeriv_zero_fun, Pi.zero_apply]

theorem prod_bound {U : Set PlaneCoord} (hU : IsOpen U) {f g : PlaneCoord → ℝ}
    (hf : SmoothOnAll U f) (hg : SmoothOnAll U g) {m : ℕ} {x : PlaneCoord} (hx : x ∈ U)
    {A B : ℝ} (hA : 0 ≤ A) (hfb : ∀ l ≤ m, ‖iteratedFDeriv ℝ l f x‖ ≤ A)
    (hgb : ∀ l ≤ m, ‖iteratedFDeriv ℝ l g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun y => f y * g y) x‖ ≤ 2 ^ m * A * B := by
  rw [← iteratedFDerivWithin_of_isOpen m hU hx]
  refine (norm_iteratedFDerivWithin_mul_le (hf m) (hg m) hU.uniqueDiffOn hx le_rfl).trans ?_
  have h : ∀ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f U x‖ *
      ‖iteratedFDerivWithin ℝ (m - i) g U x‖ ≤ (m.choose i : ℝ) * (A * B) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (m - i) hU hx,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hfb i hi') (hgb (m - i) (Nat.sub_le _ _)) (norm_nonneg _) hA)
      (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  ring

theorem distance_pos (dir : EndDirection) (N : ℝ) {x : PlaneCoord}
    (hx : x ∈ (dir.region N).strip) : 0 < (dir.region N).distance x := by
  obtain ⟨σ, -, hdist, hstrip, -, -⟩ := region_affine dir N
  have h1 : x ∈ {y : PlaneCoord | 0 < σ * (y 1 - N)} := hstrip ▸ hx
  exact lt_of_lt_of_eq h1 (hdist x).symm

/-- The derivatives of an exponential weight are bounded by multiples of the weight. -/
theorem exp_bound (dir : EndDirection) (N W : ℝ) (k : ℕ) :
    SmoothOnAll (dir.region N).strip
        (fun y => Real.exp (W * (dir.region N).distance y)) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m ≤ k, ∀ x ∈ (dir.region N).strip,
        ‖iteratedFDeriv ℝ m (fun y => Real.exp (W * (dir.region N).distance y)) x‖ ≤
          K * Real.exp (W * (dir.region N).distance x) := by
  obtain ⟨σ, -, hdist, -, -, -⟩ := region_affine dir N
  set Lc : PlaneCoord →L[ℝ] ℝ := (W * σ) • EuclideanSpace.proj (1 : Fin 2) with hLc
  have hexp : (fun y => Real.exp (W * (dir.region N).distance y)) =
      fun y => Real.exp (Lc y + -(W * σ * N)) := by
    funext y
    have h2 : Lc y = W * σ * y 1 := by simp [hLc]
    rw [hdist y, h2]
    congr 1
    ring
  have hes : SmoothOnAll (dir.region N).strip
      (fun y => Real.exp (W * (dir.region N).distance y)) := fun m => by
    rw [hexp]
    exact (Real.contDiff_exp.comp (Lc.contDiff.add contDiff_const)).contDiffOn
  have heb : DerBdd (dir.region N).strip (fun y => Real.exp (W * (dir.region N).distance y)) k
      (fun y => Real.exp (W * (dir.region N).distance y)) := by
    rw [hexp]
    exact derBdd_exp _ Lc _ k
  obtain ⟨K, hK, hKb⟩ := heb.uniform (fun _ => (Real.exp_pos _).le)
  exact ⟨hes, K, hK, hKb⟩

/-! ### Cut offs on the ends -/

variable [DecidableEq ι] (D : CylindricalEllipticData ι)

/-- `1` up to distance `T`, `0` from distance `T + 1` on. -/
def chi (e : D.E) (T : ℝ) (y : PlaneCoord) : ℝ := 1 - cut D e T y

theorem chi_smooth (e : D.E) (T : ℝ) (U : Set PlaneCoord) : SmoothOnAll U (chi D e T) := fun m =>
  contDiffOn_const.sub (cut_smooth (D := D) e T U m)

theorem chi_one (e : D.E) {T : ℝ} {y : PlaneCoord} (h : (D.endData e).region.distance y ≤ T) :
    chi D e T y = 1 := by
  rw [chi, cut_zero (D := D) e h, sub_zero]

theorem chi_zero (e : D.E) {T : ℝ} {y : PlaneCoord}
    (h : T + 1 ≤ (D.endData e).region.distance y) : chi D e T y = 0 := by
  rw [chi, cut_one (D := D) e h, sub_self]

theorem chi_periodic (e : D.E) (T : ℝ) (y : PlaneCoord) :
    chi D e T (y + planeDir 0) = chi D e T y := by
  unfold chi
  rw [cut_periodic (D := D) e T y]

theorem chi_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (e : D.E) (T : ℝ), ∀ m ≤ n, ∀ x,
    ‖iteratedFDeriv ℝ m (chi D e T) x‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := cut_bound (D := D) n
  refine ⟨K + 1, by linarith, fun e T m hm x => ?_⟩
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have h0 : 0 ≤ cut D e T x := Real.smoothTransition.nonneg _
    have h1 : cut D e T x ≤ 1 := Real.smoothTransition.le_one _
    rw [chi, abs_le]
    constructor <;> linarith
  | succ m =>
    rw [← norm_iteratedFDeriv_fderiv]
    have e1 : fderiv ℝ (chi D e T) = -fderiv ℝ (cut D e T) := by
      funext y
      exact fderiv_const_sub _
    rw [e1, iteratedFDeriv_neg_apply, norm_neg, norm_iteratedFDeriv_fderiv]
    exact (hb e T (m + 1) hm x).trans (by linarith)

/-- The cut off lies in `W^{n,2}` of its end. -/
theorem chi_sobolev {n : ℕ} (hn : 1 ≤ n) (e : D.E) (T : ℝ) :
    IsEndSobolev (D.endData e).region n (chi D e T) := by
  obtain ⟨K, hK, hb⟩ := chi_bound D n
  have hd : Continuous (D.endData e).region.distance :=
    (D.endData e).region.continuous_distance
  refine end_decay (dir := (D.endData e).direction) (N := (D.endData e).start) hn
    (chi_smooth D e T _) (C := K * Real.exp (T + 2)) (mul_nonneg hK (Real.exp_pos _).le)
    (ν := 1) one_pos (fun m hm x _ => ?_) (fun y _ => chi_periodic D e T y)
  change ‖iteratedFDeriv ℝ m (chi D e T) x‖ ≤
    K * Real.exp (T + 2) * Real.exp (-1 * (D.endData e).region.distance x)
  by_cases h : (D.endData e).region.distance x ≤ T + 2
  · refine (hb e T m hm x).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right hK (Real.one_le_exp (by linarith))
  · have hO : IsOpen {y | T + 1 < (D.endData e).region.distance y} :=
      isOpen_lt continuous_const hd
    have hx : x ∈ {y | T + 1 < (D.endData e).region.distance y} := by
      show T + 1 < (D.endData e).region.distance x
      linarith [not_le.1 h]
    have hz : EqOn (chi D e T) 0 {y | T + 1 < (D.endData e).region.distance y} :=
      fun y hy => chi_zero D e (le_of_lt hy)
    rw [deriv_zero_of_open hO hz hx, norm_zero]
    exact mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (Real.exp_pos _).le

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.ZeroOrder.Weighted
