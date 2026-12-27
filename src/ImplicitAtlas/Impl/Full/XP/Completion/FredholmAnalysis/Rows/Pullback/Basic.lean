import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback.Approx
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback.Limit

/-!
# The disc-to-cylinder pull back estimates (Pardon, remark after (B.5.7))

`‖z‖^(-2δ)` is integrable on the unit disc exactly for `δ < 1`, and `W^{k,2}` functions and
one-forms on the disc pull back to weighted `W^{k,2}` data on a cylindrical end, with a constant
independent of the sign and of the start of the end.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel

theorem sqD_eq (g : PlaneCoord → ℝ) :
    sqD g = eLpNorm g 2 (volume.restrict bubbleDisc) ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num [sqD]

theorem sqD_sub_le {x y z : PlaneCoord → ℝ}
    (hx : AEStronglyMeasurable x (volume.restrict bubbleDisc))
    (hz : AEStronglyMeasurable z (volume.restrict bubbleDisc)) :
    sqD (fun w => x w - y w)
      ≤ 2 * sqD (fun w => x w - z w) + 2 * sqD (fun w => y w - z w) := by
  have hpt : ∀ w, ‖x w - y w‖ₑ ^ 2 ≤ 2 * ‖x w - z w‖ₑ ^ 2 + 2 * ‖y w - z w‖ₑ ^ 2 := by
    intro w
    have h := enorm_add_sq (x w - z w) (z w - y w)
    rw [sub_add_sub_cancel] at h
    rwa [← enorm_neg (z w - y w), neg_sub, mul_add] at h
  have hm : AEMeasurable (fun w => ‖x w - z w‖ₑ ^ 2) (volume.restrict bubbleDisc) :=
    (hx.sub hz).enorm.pow_const 2
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left' (hm.const_mul _), lintegral_const_mul' _ _ (by norm_num),
    lintegral_const_mul' _ _ (by norm_num)]
  rfl

theorem sqD_neg (g : PlaneCoord → ℝ) : sqD (fun w => 0 - g w) = sqD g := by
  unfold sqD
  simp only [zero_sub, enorm_neg]

/-! ### Linearity of the derivatives on smooth functions -/

theorem Smooth.sub {u v : PlaneCoord → ℝ} (hu : Smooth u) (hv : Smooth v) :
    Smooth (fun z => u z - v z) := fun m => (hu m).sub (hv m)

theorem Smooth.sub_const {u : PlaneCoord → ℝ} (hu : Smooth u) (c : ℝ) :
    Smooth (fun z => u z - c) := fun m => (hu m).sub contDiff_const

theorem dd_sub {u v : PlaneCoord → ℝ} (hu : Smooth u) (hv : Smooth v) (j : Fin 2) :
    dd j (fun z => u z - v z) = fun z => dd j u z - dd j v z := by
  funext x
  unfold dd
  rw [fderiv_sub ((hu 1).differentiable le_rfl x) ((hv 1).differentiable le_rfl x)]
  rfl

theorem iterate_dd_sub (j : Fin 2) :
    ∀ (n : ℕ) {u v : PlaneCoord → ℝ}, Smooth u → Smooth v →
      (dd j)^[n] (fun z => u z - v z) = fun z => (dd j)^[n] u z - (dd j)^[n] v z
  | 0, _, _, _, _ => rfl
  | n + 1, u, v, hu, hv => by
    simp only [Function.iterate_succ_apply]
    rw [dd_sub hu hv, iterate_dd_sub j n (hu.dd j) (hv.dd j)]

theorem mD_sub {u v : PlaneCoord → ℝ} (hu : Smooth u) (hv : Smooth v) (a b : ℕ) :
    mD a b (fun z => u z - v z) = fun z => mD a b u z - mD a b v z := by
  unfold mD
  rw [iterate_dd_sub 1 b hu hv,
    iterate_dd_sub 0 a (Smooth.iterate hu 1 b) (Smooth.iterate hv 1 b)]

theorem dd_sub_const (u : PlaneCoord → ℝ) (c : ℝ) (j : Fin 2) :
    dd j (fun z => u z - c) = dd j u := by
  funext x
  unfold dd
  rw [fderiv_sub_const]

theorem iterate_dd_sub_const (j : Fin 2) (u : PlaneCoord → ℝ) (c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (dd j)^[n] (fun z => u z - c) = (dd j)^[n] u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  simp only [Function.iterate_succ_apply, dd_sub_const]

theorem mD_sub_const (u : PlaneCoord → ℝ) (c : ℝ) {a b : ℕ} (h : a + b ≠ 0) :
    mD a b (fun z => u z - c) = mD a b u := by
  unfold mD
  by_cases hb : b = 0
  · subst hb
    exact iterate_dd_sub_const 0 u c (by omega)
  · rw [iterate_dd_sub_const 1 u c hb]

theorem mem_multi (k a b : ℕ) : (a, b) ∈ chartMultiIndices k ↔ a + b ≤ k := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Real form of the sup estimate. -/
theorem sup_bound : ∃ K : ℝ, 0 < K ∧ ∀ F : PlaneCoord → ℝ, Smooth F → ∀ (a b : ℕ) (β : ℝ),
    0 ≤ β → (∀ a' b', a' + b' ≤ a + b + 2 → sqD (mD a' b' F) ≤ ENNReal.ofReal (β ^ 2)) →
    ∀ x ∈ bubbleDisc, |mD a b F x| ≤ K * β := by
  obtain ⟨C, hC, hest⟩ := sup_estimate
  refine ⟨Real.sqrt (7 * C.toReal) + 1, by positivity, fun F hF a b β hβ hsq x hx => ?_⟩
  have step : ∀ (a b : ℕ) (j : Fin 2), ∃ a' b', a' + b' = a + b + 1 ∧
      dd j (mD a b F) = mD a' b' F := by
    intro a b j
    fin_cases j
    · exact ⟨a + 1, b, by omega, dd0_mD a b F⟩
    · exact ⟨a, b + 1, by omega, dd1_mD hF a b⟩
  set B := ENNReal.ofReal (β ^ 2) with hB
  have h0 : sqD (mD a b F) ≤ B := hsq a b (by omega)
  have h1 : ∀ j, sqD (dd j (mD a b F)) ≤ B := by
    intro j
    obtain ⟨a', b', hab, e⟩ := step a b j
    rw [e]
    exact hsq a' b' (by omega)
  have h2 : ∀ i j, sqD (dd i (dd j (mD a b F))) ≤ B := by
    intro i j
    obtain ⟨a', b', hab, e⟩ := step a b j
    obtain ⟨a'', b'', hab', e'⟩ := step a' b' i
    rw [e, e']
    exact hsq a'' b'' (by omega)
  have h3 := hest (mD a b F) (hF.mD a b) x hx
  have h4 : ‖mD a b F x‖ₑ ^ 2 ≤ C * (7 * B) := by
    refine h3.trans (mul_le_mul_left' ?_ _)
    simp only [Fin.sum_univ_two]
    refine (add_le_add (add_le_add h0 (add_le_add (h1 0) (h1 1)))
      (add_le_add (add_le_add (h2 0 0) (h2 0 1)) (add_le_add (h2 1 0) (h2 1 1)))).trans
      (le_of_eq ?_)
    ring
  have h5 : |mD a b F x| ^ 2 ≤ 7 * C.toReal * β ^ 2 := by
    have e : C * (7 * B) = ENNReal.ofReal (7 * C.toReal * β ^ 2) := by
      rw [hB, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_toReal hC.ne, ENNReal.ofReal_ofNat]
      ring
    rw [e, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)] at h4
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  have h6 : |mD a b F x| ≤ Real.sqrt (7 * C.toReal) * β := by
    have h7 := Real.sqrt_le_sqrt h5
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hβ] at h7
  exact h6.trans (mul_le_mul_of_nonneg_right (by linarith) hβ)

def eps (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem eps_pos (n : ℕ) : 0 < eps n := by
  unfold eps
  positivity

theorem tendsto_eps : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem eps_anti {N n : ℕ} (h : N ≤ n) : eps n ≤ eps N := by
  unfold eps
  have : (N : ℝ) ≤ n := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem approx_seq {k : ℕ} {F : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet bubbleDisc k 2 F G) :
    ∃ Fn : ℕ → PlaneCoord → ℝ, (∀ n, Smooth (Fn n)) ∧ ∀ n a b, a + b ≤ k →
      sqD (fun x => mD a b (Fn n) x - G (a, b) x) ≤ ENNReal.ofReal (eps n ^ 2) := by
  choose Fn hs hb using fun n => smooth_approx hG (eps n) (eps_pos n)
  refine ⟨Fn, hs, fun n a b hab => ?_⟩
  rw [sqD_eq, ENNReal.ofReal_pow (eps_pos n).le]
  exact pow_le_pow_left' (hb n (a, b) ((mem_multi k a b).2 hab)) 2

theorem norm_jet {k : ℕ} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet bubbleDisc k 2 f G) {a b : ℕ} (hab : a + b ≤ k) :
    sqD (G (a, b)) ≤ ENNReal.ofReal (chartSobolevNorm bubbleDisc k 2 f ^ 2) := by
  have hsum : chartJetNormPow bubbleDisc k 2 G = ∑ ab ∈ chartMultiIndices k, sqD (G ab) := by
    unfold chartJetNormPow sqD
    refine Finset.sum_congr rfl fun ab _ => lintegral_congr fun x => ?_
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    rfl
  have hfin : chartJetNormPow bubbleDisc k 2 G ≠ ⊤ := by
    rw [hsum]
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    rw [sqD_eq]
    exact ENNReal.pow_lt_top (hG ab hab).2.eLpNorm_lt_top 2
  have e : chartSobolevNorm bubbleDisc k 2 f ^ 2 = (chartJetNormPow bubbleDisc k 2 G).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae bubbleDisc isOpen_bubbleDisc k 2 f G hG, ← ENNReal.toReal_pow,
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [e, ENNReal.ofReal_toReal hfin, hsum]
  exact Finset.single_le_sum (f := fun ab => sqD (G ab)) (fun _ _ => zero_le _)
    ((mem_multi k a b).2 hab)

/-- The uniform limit of a low order derivative of the approximants. -/
theorem limit_rep {K : ℝ} (hK : 0 < K)
    (hsup : ∀ F : PlaneCoord → ℝ, Smooth F → ∀ (a b : ℕ) (β : ℝ),
      0 ≤ β → (∀ a' b', a' + b' ≤ a + b + 2 → sqD (mD a' b' F) ≤ ENNReal.ofReal (β ^ 2)) →
      ∀ x ∈ bubbleDisc, |mD a b F x| ≤ K * β)
    {k : ℕ} {F : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet bubbleDisc k 2 F G) {Fn : ℕ → PlaneCoord → ℝ}
    (hFs : ∀ n, Smooth (Fn n))
    (happ : ∀ n a b, a + b ≤ k →
      sqD (fun x => mD a b (Fn n) x - G (a, b) x) ≤ ENNReal.ofReal (eps n ^ 2))
    (a b : ℕ) (hab : a + b + 2 ≤ k) :
    ∃ L : PlaneCoord → ℝ, Measurable L ∧ ContinuousOn L bubbleDisc ∧
      (∀ n, ∀ x ∈ bubbleDisc, |mD a b (Fn n) x - L x| ≤ 2 * K * eps n) ∧
      L =ᵐ[volume.restrict bubbleDisc] G (a, b) := by
  have hGm : ∀ a' b', a' + b' ≤ k →
      AEStronglyMeasurable (G (a', b')) (volume.restrict bubbleDisc) := fun a' b' h =>
    (hG (a', b') ((mem_multi k a' b').2 h)).2.aestronglyMeasurable
  have hFc : ∀ n a' b', Continuous (mD a' b' (Fn n)) := fun n a' b' => ((hFs n).mD a' b').continuous
  have hdiff : ∀ n q, ∀ x ∈ bubbleDisc,
      |mD a b (Fn n) x - mD a b (Fn q) x| ≤ K * (2 * (eps n + eps q)) := by
    intro n q x hx
    have h := hsup (fun z => Fn n z - Fn q z) ((hFs n).sub (hFs q)) a b (2 * (eps n + eps q))
      (by have := eps_pos n; have := eps_pos q; positivity) (fun a' b' h' => ?_) x hx
    · rwa [mD_sub (hFs n) (hFs q)] at h
    · have h'' : a' + b' ≤ k := h'.trans hab
      rw [mD_sub (hFs n) (hFs q)]
      refine (sqD_sub_le (hFc n a' b').aestronglyMeasurable (hGm a' b' h'')).trans ?_
      refine (add_le_add (mul_le_mul_left' (happ n a' b' h'') _)
        (mul_le_mul_left' (happ q a' b' h'') _)).trans ?_
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := eps_pos n
      have := eps_pos q
      nlinarith [sq_nonneg (eps n - eps q), mul_pos (eps_pos n) (eps_pos q)]
  have hcau : ∀ x ∈ bubbleDisc, CauchySeq fun n => mD a b (Fn n) x := by
    intro x hx
    refine cauchySeq_of_le_tendsto_0 (fun N => K * (2 * (eps N + eps N)))
      (fun n q N hn hq => ?_) ?_
    · rw [Real.dist_eq]
      refine (hdiff n q x hx).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
      have := eps_anti hn
      have := eps_anti hq
      linarith
    · have := ((tendsto_eps.add tendsto_eps).const_mul 2).const_mul K
      simpa using this
  set L : PlaneCoord → ℝ :=
    bubbleDisc.indicator fun x => limUnder atTop fun n => mD a b (Fn n) x with hL
  have htend : ∀ x ∈ bubbleDisc, Tendsto (fun n => mD a b (Fn n) x) atTop (𝓝 (L x)) := by
    intro x hx
    rw [hL, indicator_of_mem hx]
    exact (hcau x hx).tendsto_limUnder
  have hLm : Measurable L := by
    refine measurable_of_tendsto_metrizable
      (f := fun n => bubbleDisc.indicator (mD a b (Fn n)))
      (fun n => (hFc n a b).measurable.indicator measurableSet_bubbleDisc)
      (tendsto_pi_nhds.2 fun x => ?_)
    by_cases hx : x ∈ bubbleDisc
    · simp only [indicator_of_mem hx]
      exact htend x hx
    · simp only [hL, indicator_of_not_mem hx]
      exact tendsto_const_nhds
  have hbound : ∀ n, ∀ x ∈ bubbleDisc, |mD a b (Fn n) x - L x| ≤ 2 * K * eps n := by
    intro n x hx
    have h1 : Tendsto (fun q => |mD a b (Fn n) x - mD a b (Fn q) x|) atTop
        (𝓝 |mD a b (Fn n) x - L x|) := (tendsto_const_nhds.sub (htend x hx)).abs
    have h2 : Tendsto (fun q => K * (2 * (eps n + eps q))) atTop (𝓝 (2 * K * eps n)) := by
      have h3 := ((tendsto_eps.const_add (eps n)).const_mul 2).const_mul K
      have e : K * (2 * (eps n + 0)) = 2 * K * eps n := by ring
      rwa [e] at h3
    exact le_of_tendsto_of_tendsto' h1 h2 fun q => hdiff n q x hx
  have hunif : TendstoUniformlyOn (fun n => mD a b (Fn n)) L atTop bubbleDisc := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro e he
    have h1 : Tendsto (fun n => 2 * K * eps n) atTop (𝓝 0) := by
      simpa using tendsto_eps.const_mul (2 * K)
    filter_upwards [h1.eventually (gt_mem_nhds he)] with n hn x hx
    rw [dist_comm, Real.dist_eq]
    exact (hbound n x hx).trans_lt hn
  refine ⟨L, hLm, hunif.continuousOn (Eventually.of_forall fun n => (hFc n a b).continuousOn),
    hbound, ?_⟩
  have hab' : a + b ≤ k := by omega
  have hzero : sqD (fun x => L x - G (a, b) x) = 0 := by
    have hle : ∀ n, sqD (fun x => L x - G (a, b) x)
        ≤ 2 * (ENNReal.ofReal ((2 * K * eps n) ^ 2) * volume bubbleDisc)
          + 2 * ENNReal.ofReal (eps n ^ 2) := by
      intro n
      refine (sqD_sub_le (z := mD a b (Fn n)) hLm.aestronglyMeasurable
        (hFc n a b).aestronglyMeasurable).trans (add_le_add (mul_le_mul_left' ?_ _)
        (mul_le_mul_left' ?_ _))
      · rw [← setLIntegral_const]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_bubbleDisc] with x hx
        have h1 := hbound n x hx
        rw [abs_sub_comm] at h1
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) h1 2)
      · refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (happ n a b hab')
        rw [← enorm_neg, neg_sub]
    have h0 : Tendsto (fun n => 2 * (ENNReal.ofReal ((2 * K * eps n) ^ 2) * volume bubbleDisc)
        + 2 * ENNReal.ofReal (eps n ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal ((2 * K * eps n) ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal ((tendsto_eps.const_mul (2 * K)).pow 2)
        simpa using this
      have h2 : Tendsto (fun n => ENNReal.ofReal (eps n ^ 2)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal (tendsto_eps.pow 2)
        simpa using this
      have h3 := ENNReal.Tendsto.mul_const h1 (b := volume bubbleDisc)
        (Or.inr (measure_ball_lt_top (μ := volume)).ne)
      have h4 := ENNReal.Tendsto.const_mul h3 (a := 2) (Or.inr (by norm_num))
      have h5 := ENNReal.Tendsto.const_mul h2 (a := 2) (Or.inr (by norm_num))
      simpa using h4.add h5
    exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds h0 hle) (zero_le _)
  have hm : AEMeasurable (fun x => ‖L x - G (a, b) x‖ₑ ^ 2) (volume.restrict bubbleDisc) :=
    (hLm.aestronglyMeasurable.sub (hGm a b hab')).enorm.pow_const 2
  have h := (lintegral_eq_zero_iff' hm).1 hzero
  filter_upwards [h] with x hx
  have h1 : ‖L x - G (a, b) x‖ₑ = 0 := pow_eq_zero_iff two_ne_zero |>.1 hx
  exact sub_eq_zero.1 (enorm_eq_zero.1 h1)

theorem lipschitz_zero {u : PlaneCoord → ℝ} (hu : Smooth u) {B : ℝ}
    (h0 : ∀ x ∈ bubbleDisc, |dd 0 u x| ≤ B) (h1 : ∀ x ∈ bubbleDisc, |dd 1 u x| ≤ B)
    {w : PlaneCoord} (hw : w ∈ bubbleDisc) : |u w - u 0| ≤ 2 * B * ‖w‖ := by
  have h00 : (0 : PlaneCoord) ∈ bubbleDisc := by simp [bubbleDisc]
  have hB : 0 ≤ B := (abs_nonneg _).trans (h0 0 h00)
  have hder : ∀ x ∈ bubbleDisc, ‖fderiv ℝ u x‖ ≤ 2 * B := by
    intro x hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have e : fderiv ℝ u x v = v 0 * dd 0 u x + v 1 * dd 1 u x := by
      conv_lhs => rw [eq_sum_planeDir v]
      rw [map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
      rfl
    rw [Real.norm_eq_abs, e]
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul]
    have c0 := mul_le_mul (coord_le_norm v 0) (h0 x hx) (abs_nonneg _) (norm_nonneg _)
    have c1 := mul_le_mul (coord_le_norm v 1) (h1 x hx) (abs_nonneg _) (norm_nonneg _)
    linarith
  have h := (convex_ball (0 : PlaneCoord) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hu 1).differentiable le_rfl x) hder h00 hw
  rwa [sub_zero, Real.norm_eq_abs] at h

theorem endNorm_le {r : CylinderRegion} {K : ℕ} {f : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasEndWeakJet r K f G) {C : ℝ≥0∞} (hC : C < ⊤)
    {A : ℝ} (hA : 0 ≤ A) (h : endJetNormPow r K G ≤ C * ENNReal.ofReal (A ^ 2)) :
    endSobolevNorm r K f ≤ Real.sqrt C.toReal * A := by
  have h1 : (⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r K f G), endJetNormPow r K G)
      ≤ ENNReal.ofReal (C.toReal * A ^ 2) := by
    refine (iInf₂_le G hG).trans (h.trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC.ne]
  have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.sqrt_eq_rpow] at h2
  have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq hA] at h3
  exact h3

def funE : List (Term Unit) := [⟨fun _ => 1, (), 0, 0⟩]

def formE (s : ℝ) (j : Fin 2) : List (Term (Fin 2)) :=
  [⟨fun w => rot s j w 0, 0, 0, 0⟩, ⟨fun w => rot s j w 1, 1, 0, 0⟩]

theorem good_funE : ∀ τ ∈ funE, Good 0 0 τ := by
  intro τ hτ
  rw [funE, List.mem_singleton] at hτ
  subst hτ
  exact ⟨fun _ => contDiff_const, fun t w => by simp, le_rfl⟩

theorem good_formE (s : ℝ) (j : Fin 2) : ∀ τ ∈ formE s j, Good 1 0 τ := by
  intro τ hτ
  simp only [formE, List.mem_cons, List.not_mem_nil, or_false] at hτ
  have key : ∀ (l i : Fin 2), Good 1 0 (⟨fun w => rot s j w l, i, 0, 0⟩ : Term (Fin 2)) := by
    intro l i
    refine ⟨fun _ => ((pr l).comp (rot s j)).contDiff, fun t w => ?_, le_rfl⟩
    show rot s j (t • w) l = t ^ (0 + 0 + 1) * rot s j w l
    rw [ContinuousLinearMap.map_smul, PiLp.smul_apply, smul_eq_mul]
    norm_num
  rcases hτ with rfl | rfl
  · exact key 0 0
  · exact key 1 1

theorem bubble_mem (dir : EndDirection) (N : ℝ) {y : PlaneCoord}
    (hy : y ∈ (dir.region N).strip) : bubbleParam dir N y ∈ bubbleDisc := by
  rw [bubbleDisc, mem_ball_zero_iff, norm_bubble, Real.exp_lt_one_iff, neg_lt_zero]
  exact (mem_strip_iff dir N y).1 hy

/-- **B.5.7, remark**: the weighted pull back estimates from the disc to a cylindrical end. -/
theorem proved : PullbackNormBound := by
  refine ⟨integrableOn_weight, fun k hk δ _hδ0 hδ1 => ?_⟩
  have hk6 : 6 ≤ k := hk
  obtain ⟨K, hK, hsup⟩ := sup_bound
  choose Cf hCft hCf using fun dir => end_jet hδ1 0 k dir funE good_funE
  choose Cg hCgt hCg using fun (dir : EndDirection) (j : Fin 2) =>
    end_jet hδ1 1 (k - 1) dir (formE dir.outwardSign j) (good_formE _ j)
  set CF : ℝ≥0∞ := Cf .positive + Cf .negative with hCF
  set CG : ℝ≥0∞ := ∑ j : Fin 2, (Cg .positive j + Cg .negative j) with hCG
  have hCFt : CF < ⊤ := ENNReal.add_lt_top.2 ⟨hCft _, hCft _⟩
  have hCGt : CG < ⊤ := ENNReal.sum_lt_top.2 fun j _ =>
    ENNReal.add_lt_top.2 ⟨hCgt _ j, hCgt _ j⟩
  have hCfle : ∀ dir, Cf dir ≤ CF := fun dir => by
    cases dir
    · exact le_self_add
    · exact le_add_self
  have hCgle : ∀ dir j, Cg dir j ≤ CG := fun dir j => by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => Cg .positive j + Cg .negative j) (fun _ _ => zero_le _) (Finset.mem_univ j))
    cases dir
    · exact le_self_add
    · exact le_add_self
  set a1 := Real.sqrt CF.toReal * Real.sqrt (16 * K ^ 2 + 1) with ha1
  set a2 := Real.sqrt CG.toReal * Real.sqrt (4 * K ^ 2 + 1) with ha2
  have ha10 : 0 ≤ a1 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ha20 : 0 ≤ a2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨4 * K + a1 + 2 * a2 + 1, by positivity, fun dir N => ?_⟩
  intro r
  have hstrip : MeasurableSet (dir.region N).strip := (isOpen_strip' dir N).measurableSet
  have hdist : ∀ y, r.distance y = dir.outwardSign * (y 1 - N) := dist_region dir N
  have hper1 : ∀ y : PlaneCoord, bubbleParam dir N (y + planeDir 0) = bubbleParam dir N y := by
    intro y
    simpa using bubble_periodic dir N y 1
  have hy1 : ∀ y : PlaneCoord, (y + planeDir 0) 1 = y 1 := fun y => by simp [planeDir]
  have h00 : (0 : PlaneCoord) ∈ bubbleDisc := by simp [bubbleDisc]
  constructor
  · intro f hfc hf
    obtain ⟨G, hG⟩ := hf
    set ν := chartSobolevNorm bubbleDisc k 2 f with hν
    have hν0 : 0 ≤ ν := ENNReal.toReal_nonneg
    have hGn : ∀ a b, a + b ≤ k → sqD (G (a, b)) ≤ ENNReal.ofReal (ν ^ 2) := fun a b h =>
      norm_jet hG h
    have hGm : ∀ a b, a + b ≤ k →
        AEStronglyMeasurable (G (a, b)) (volume.restrict bubbleDisc) := fun a b h =>
      (hG (a, b) ((mem_multi k a b).2 h)).2.aestronglyMeasurable
    obtain ⟨Fn, hFs, happ⟩ := approx_seq hG
    obtain ⟨L00, hm00, hc00, hb00, hae00⟩ :=
      limit_rep hK hsup hG hFs happ 0 0 (by omega)
    obtain ⟨L10, hm10, _, hb10, _⟩ := limit_rep hK hsup hG hFs happ 1 0 (by omega)
    obtain ⟨L01, hm01, _, hb01, _⟩ := limit_rep hK hsup hG hFs happ 0 1 (by omega)
    have hfG : f =ᵐ[volume.restrict bubbleDisc] G (0, 0) :=
      (hG (0, 0) ((mem_multi k 0 0).2 (by omega))).1
    have hfL : EqOn f L00 bubbleDisc :=
      Measure.eqOn_open_of_ae_eq (hfG.trans hae00.symm) isOpen_bubbleDisc hfc hc00
    have hFsq : ∀ n a b, a + b ≤ k →
        sqD (mD a b (Fn n)) ≤ ENNReal.ofReal ((2 * (ν + eps n)) ^ 2) := by
      intro n a b hab
      have h := sqD_sub_le (x := mD a b (Fn n)) (y := fun _ => 0) (z := G (a, b))
        ((hFs n).mD a b).continuous.aestronglyMeasurable (hGm a b hab)
      simp only [sub_zero, sqD_neg] at h
      refine h.trans ((add_le_add (mul_le_mul_left' (happ n a b hab) _)
        (mul_le_mul_left' (hGn a b hab) _)).trans ?_)
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := eps_pos n
      nlinarith [sq_nonneg (ν - eps n), mul_nonneg hν0 this.le]
    have hFv : ∀ n a b, a + b ≤ 1 → ∀ x ∈ bubbleDisc,
        |mD a b (Fn n) x| ≤ K * (2 * (ν + eps n)) := by
      intro n a b hab x hx
      have := eps_pos n
      exact hsup (Fn n) (hFs n) a b _ (by positivity)
        (fun a' b' h' => hFsq n a' b' (by omega)) x hx
    have hlim : ∀ (a b : ℕ) (L : PlaneCoord → ℝ),
        (∀ n, ∀ x ∈ bubbleDisc, |mD a b (Fn n) x - L x| ≤ 2 * K * eps n) →
        ∀ x ∈ bubbleDisc, Tendsto (fun n => mD a b (Fn n) x) atTop (𝓝 (L x)) := by
      intro a b L hb x hx
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun n => 2 * K * eps n) atTop (𝓝 0) := by
        simpa using tendsto_eps.const_mul (2 * K)
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hb n x hx) h1
    have h2ν : Tendsto (fun n => K * (2 * (ν + eps n))) atTop (𝓝 (2 * K * ν)) := by
      have h := ((tendsto_eps.const_add ν).const_mul 2).const_mul K
      have e : K * (2 * (ν + 0)) = 2 * K * ν := by ring
      rwa [e] at h
    have hLv : ∀ (a b : ℕ) (L : PlaneCoord → ℝ), a + b ≤ 1 →
        (∀ n, ∀ x ∈ bubbleDisc, |mD a b (Fn n) x - L x| ≤ 2 * K * eps n) →
        ∀ x ∈ bubbleDisc, |L x| ≤ 2 * K * ν := by
      intro a b L hab hb x hx
      exact le_of_tendsto_of_tendsto' (hlim a b L hb x hx).abs h2ν
        fun n => hFv n a b hab x hx
    have hf0 : |f 0| ≤ 2 * K * ν := by
      rw [hfL h00]
      exact hLv 0 0 L00 (by omega) hb00 0 h00
    have hlip : ∀ z ∈ bubbleDisc, |f z - f 0| ≤ 4 * K * ν * ‖z‖ := by
      intro z hz
      rw [hfL hz, hfL h00]
      have h1 : Tendsto (fun n => |Fn n z - Fn n 0|) atTop (𝓝 |L00 z - L00 0|) :=
        ((hlim 0 0 L00 hb00 z hz).sub (hlim 0 0 L00 hb00 0 h00)).abs
      have h2 : Tendsto (fun n => 2 * (K * (2 * (ν + eps n))) * ‖z‖) atTop
          (𝓝 (4 * K * ν * ‖z‖)) := by
        have h := (h2ν.const_mul 2).mul_const ‖z‖
        have e : 2 * (2 * K * ν) * ‖z‖ = 4 * K * ν * ‖z‖ := by ring
        rwa [e] at h
      exact le_of_tendsto_of_tendsto' h1 h2 fun n =>
        lipschitz_zero (hFs n) (hFv n 1 0 (by omega)) (hFv n 0 1 (by omega)) hz
    set H : ℕ → ℕ → PlaneCoord → ℝ := fun a b =>
      if h : a + b ≤ k then (hGm a b h).mk _ else fun _ => 0 with hH
    have hHm : ∀ a b, Measurable (H a b) := by
      intro a b
      rw [hH]
      dsimp only
      split
      · rename_i hab
        exact (hGm a b hab).stronglyMeasurable_mk.measurable
      · exact measurable_const
    have hHae : ∀ a b, a + b ≤ k → G (a, b) =ᵐ[volume.restrict bubbleDisc] H a b := by
      intro a b h
      simp only [hH, dif_pos h]
      exact (hGm a b h).ae_eq_mk
    set h : Unit → ℕ → ℕ → PlaneCoord → ℝ := fun _ a b =>
      if a + b = 0 then bubbleDisc.indicator (fun w => L00 w - L00 0)
      else if a = 1 ∧ b = 0 then L10 else if a = 0 ∧ b = 1 then L01 else H a b with hh
    have hh0 : ∀ a b, a + b = 0 → ∀ w ∈ bubbleDisc, h () a b w = L00 w - L00 0 := by
      intro a b hab w hw
      simp only [hh, if_pos hab, indicator_of_mem hw]
    have hh1 : ∀ a b, a + b = 1 → ∃ L : PlaneCoord → ℝ, h () a b = L ∧
        ∀ n, ∀ x ∈ bubbleDisc, |mD a b (Fn n) x - L x| ≤ 2 * K * eps n := by
      intro a b hab
      have hc : a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 := by omega
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨L10, by simp [hh], hb10⟩
      · exact ⟨L01, by simp [hh], hb01⟩
    have hh2 : ∀ a b, 2 ≤ a + b → h () a b = H a b := by
      intro a b hab
      simp only [hh, if_neg (show ¬a + b = 0 by omega),
        if_neg (show ¬(a = 1 ∧ b = 0) by omega), if_neg (show ¬(a = 0 ∧ b = 1) by omega)]
    have hhm : ∀ i a b, Measurable (h i a b) := by
      intro i a b
      rw [hh]
      dsimp only
      split
      · exact (hm00.sub measurable_const).indicator measurableSet_bubbleDisc
      · split
        · exact hm10
        · split
          · exact hm01
          · exact hHm a b
    have hA : Approximates 0 k (fun n (_ : Unit) z => Fn n z - Fn n 0) h
        (ENNReal.ofReal (4 * K * ν)) (ENNReal.ofReal (ν ^ 2)) := by
      refine ⟨fun n _ => (hFs n).sub_const _, hhm, ENNReal.ofReal_lt_top,
        ENNReal.ofReal_lt_top, ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨⟩ a b _ hab w hw _
        have hc : a + b = 0 ∨ a + b = 1 := by omega
        rcases hc with hc | hc
        · rw [hh0 a b hc w hw, show 1 - (a + b + 0) = 1 by omega, pow_one,
            Real.enorm_eq_ofReal_abs, ← ofReal_norm_eq_enorm w,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← hfL hw, ← hfL h00]
          exact hlip w hw
        · obtain ⟨L, hL, hLb⟩ := hh1 a b hc
          rw [hL, show 1 - (a + b + 0) = 0 by omega, pow_zero, mul_one,
            Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ((hLv a b L (by omega) hLb w hw).trans ?_)
          have := mul_nonneg hK.le hν0
          linarith
      · rintro ⟨⟩ a b hab hab2
        have h2 : 2 ≤ a + b := by omega
        rw [hh2 a b h2]
        refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hGn a b hab)
        filter_upwards [hHae a b hab] with x hx
        rw [hx]
      · refine ⟨fun n => ENNReal.ofReal (4 * K * eps n), fun n => ENNReal.ofReal (eps n ^ 2),
          ?_, ?_, fun n => ⟨?_, ?_⟩⟩
        · have := ENNReal.tendsto_ofReal (tendsto_eps.const_mul (4 * K))
          simpa using this
        · have := ENNReal.tendsto_ofReal (tendsto_eps.pow 2)
          simpa using this
        · rintro ⟨⟩ a b _ hab w hw _
          have hc : a + b = 0 ∨ a + b = 1 := by omega
          have hen := eps_pos n
          rcases hc with hc | hc
          · have ha : a = 0 := by omega
            have hb' : b = 0 := by omega
            subst ha hb'
            have e : jetOf (fun (_ : Unit) z => Fn n z - Fn n 0) () 0 0 w = Fn n w - Fn n 0 := rfl
            simp only [e, hh0 0 0 rfl w hw]
            rw [show 1 - (0 + 0 + 0) = 1 by omega, pow_one, Real.enorm_eq_ofReal_abs,
              ← ofReal_norm_eq_enorm w, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hq : ∀ q, |(Fn n w - Fn q w) - (Fn n 0 - Fn q 0)|
                ≤ 2 * (2 * K * (eps n + eps q)) * ‖w‖ := by
              intro q
              have hd : ∀ a b : ℕ, (L : PlaneCoord → ℝ) →
                  (∀ n, ∀ x ∈ bubbleDisc, |mD a b (Fn n) x - L x| ≤ 2 * K * eps n) →
                  ∀ x ∈ bubbleDisc, |mD a b (Fn n) x - mD a b (Fn q) x|
                    ≤ 2 * K * (eps n + eps q) := by
                intro a b L hL x hx
                have h1 := hL n x hx
                have h2 := hL q x hx
                rw [abs_sub_comm] at h2
                have h3 := abs_sub_le (mD a b (Fn n) x) (L x) (mD a b (Fn q) x)
                linarith
              have e10 : dd 0 (fun z => Fn n z - Fn q z)
                  = fun x => mD 1 0 (Fn n) x - mD 1 0 (Fn q) x := by
                rw [dd_sub (hFs n) (hFs q)]
                rfl
              have e01 : dd 1 (fun z => Fn n z - Fn q z)
                  = fun x => mD 0 1 (Fn n) x - mD 0 1 (Fn q) x := by
                rw [dd_sub (hFs n) (hFs q)]
                rfl
              exact lipschitz_zero ((hFs n).sub (hFs q))
                (fun x hx => by rw [e10]; exact hd 1 0 L10 hb10 x hx)
                (fun x hx => by rw [e01]; exact hd 0 1 L01 hb01 x hx) hw
            have h1 : Tendsto (fun q => |(Fn n w - Fn q w) - (Fn n 0 - Fn q 0)|) atTop
                (𝓝 |(Fn n w - L00 w) - (Fn n 0 - L00 0)|) :=
              ((tendsto_const_nhds.sub (hlim 0 0 L00 hb00 w hw)).sub
                (tendsto_const_nhds.sub (hlim 0 0 L00 hb00 0 h00))).abs
            have h2 : Tendsto (fun q => 2 * (2 * K * (eps n + eps q)) * ‖w‖) atTop
                (𝓝 (4 * K * eps n * ‖w‖)) := by
              have h := (((tendsto_eps.const_add (eps n)).const_mul (2 * K)).const_mul
                2).mul_const ‖w‖
              have e : 2 * (2 * K * (eps n + 0)) * ‖w‖ = 4 * K * eps n * ‖w‖ := by ring
              rwa [e] at h
            have h3 := le_of_tendsto_of_tendsto' h1 h2 hq
            have e3 : Fn n w - Fn n 0 - (L00 w - L00 0)
                = (Fn n w - L00 w) - (Fn n 0 - L00 0) := by ring
            rw [e3]
            exact h3
          · obtain ⟨L, hL, hLb⟩ := hh1 a b hc
            have e : jetOf (fun (_ : Unit) z => Fn n z - Fn n 0) () a b = mD a b (Fn n) :=
              mD_sub_const (Fn n) _ (by omega)
            simp only [e, hL]
            rw [show 1 - (a + b + 0) = 0 by omega, pow_zero, mul_one, Real.enorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ((hLb n w hw).trans ?_)
            have := mul_nonneg hK.le hen.le
            linarith
        · rintro ⟨⟩ a b hab hab2
          have h2 : 2 ≤ a + b := by omega
          have e : jetOf (fun (_ : Unit) z => Fn n z - Fn n 0) () a b = mD a b (Fn n) :=
            mD_sub_const (Fn n) _ (by omega)
          simp only [e, hh2 a b h2]
          refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (happ n a b hab)
          filter_upwards [hHae a b hab] with x hx
          rw [hx]
    have hae : discRemainder dir N δ f
        =ᵐ[volume.restrict (dir.region N).strip] asm δ dir N h funE := by
      filter_upwards [ae_restrict_mem hstrip] with y hy
      have hz := bubble_mem dir N hy
      have e : asm δ dir N h funE y = Real.exp (δ * (dir.outwardSign * (y 1 - N)))
          * (1 * h () 0 0 (bubbleParam dir N y)) := by
        simp [asm, funE, tm]
      rw [e, one_mul, hh0 0 0 rfl _ hz]
      unfold discRemainder
      rw [hfL hz, hfL h00, hdist]
    obtain ⟨Gj, hGj, hnorm⟩ := hCf dir N _ h _ _ hA (discRemainder dir N δ f) hae
    have hperf : IsEndPeriodic (dir.region N) (discRemainder dir N δ f) := by
      refine Eventually.of_forall fun y => ?_
      unfold discRemainder
      rw [hper1]
      congr 2
      rw [dist_region, dist_region, hy1]
    refine ⟨⟨hperf, Gj, hGj⟩, ?_, fun z hz => ?_⟩
    · set A := Real.sqrt (16 * K ^ 2 + 1) * ν with hA'
      have hA0 : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hν0
      have hMS : ENNReal.ofReal (4 * K * ν) ^ 2 + ENNReal.ofReal (ν ^ 2)
          = ENNReal.ofReal (A ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), hA',
          mul_pow (Real.sqrt (16 * K ^ 2 + 1)) ν, Real.sq_sqrt (by positivity)]
        congr 1
        ring
      have h1 := endNorm_le hGj hCFt hA0
        (hnorm.trans (by rw [hMS]; exact mul_le_mul_right' (hCfle dir) _))
      have e : Real.sqrt CF.toReal * A = a1 * ν := by
        rw [hA', ha1]
        ring
      rw [e] at h1
      refine (add_le_add hf0 h1).trans ?_
      have h2 : 2 * K * ν + a1 * ν = (2 * K + a1) * ν := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (by linarith) hν0
    · refine (hlip z hz).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hν0) (norm_nonneg _))
  · intro ω hω g
    choose G hG using hω
    set ν : Fin 2 → ℝ := fun i => chartSobolevNorm bubbleDisc (k - 1) 2 (ω i) with hν
    have hν0 : ∀ i, 0 ≤ ν i := fun i => ENNReal.toReal_nonneg
    set T := ν 0 + ν 1 with hT
    have hT0 : 0 ≤ T := add_nonneg (hν0 0) (hν0 1)
    have hνT : ∀ i, ν i ≤ T := by
      intro i
      fin_cases i
      · exact le_add_of_nonneg_right (hν0 1)
      · exact le_add_of_nonneg_left (hν0 0)
    have hGn : ∀ i a b, a + b ≤ k - 1 → sqD (G i (a, b)) ≤ ENNReal.ofReal (T ^ 2) := by
      intro i a b h
      exact (norm_jet (hG i) h).trans
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hν0 i) (hνT i) 2))
    have hGm : ∀ i a b, a + b ≤ k - 1 →
        AEStronglyMeasurable (G i (a, b)) (volume.restrict bubbleDisc) := fun i a b h =>
      (hG i (a, b) ((mem_multi _ a b).2 h)).2.aestronglyMeasurable
    choose Fn hFs happ using fun i => approx_seq (hG i)
    choose L hLm _hLc hLb hLae using fun i =>
      limit_rep hK hsup (hG i) (hFs i) (happ i) 0 0 (by omega)
    have hlim : ∀ i, ∀ x ∈ bubbleDisc, Tendsto (fun n => mD 0 0 (Fn i n) x) atTop (𝓝 (L i x)) := by
      intro i x hx
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 : Tendsto (fun n => 2 * K * eps n) atTop (𝓝 0) := by
        simpa using tendsto_eps.const_mul (2 * K)
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hLb i n x hx) h1
    have hLv : ∀ i, ∀ x ∈ bubbleDisc, |L i x| ≤ 2 * K * T := by
      intro i x hx
      have hFsq : ∀ n a b, a + b ≤ k - 1 →
          sqD (mD a b (Fn i n)) ≤ ENNReal.ofReal ((2 * (T + eps n)) ^ 2) := by
        intro n a b hab
        have h := sqD_sub_le (x := mD a b (Fn i n)) (y := fun _ => 0) (z := G i (a, b))
          ((hFs i n).mD a b).continuous.aestronglyMeasurable (hGm i a b hab)
        simp only [sub_zero, sqD_neg] at h
        refine h.trans ((add_le_add (mul_le_mul_left' (happ i n a b hab) _)
          (mul_le_mul_left' (hGn i a b hab) _)).trans ?_)
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := eps_pos n
        nlinarith [sq_nonneg (T - eps n), mul_nonneg hT0 this.le]
      have h2 : Tendsto (fun n => K * (2 * (T + eps n))) atTop (𝓝 (2 * K * T)) := by
        have h := ((tendsto_eps.const_add T).const_mul 2).const_mul K
        have e : K * (2 * (T + 0)) = 2 * K * T := by ring
        rwa [e] at h
      refine le_of_tendsto_of_tendsto' (hlim i x hx).abs h2 fun n => ?_
      have := eps_pos n
      exact hsup (Fn i n) (hFs i n) 0 0 _ (by positivity)
        (fun a' b' h' => hFsq n a' b' (by omega)) x hx
    set H : Fin 2 → ℕ → ℕ → PlaneCoord → ℝ := fun i a b =>
      if h : a + b ≤ k - 1 then (hGm i a b h).mk _ else fun _ => 0 with hH
    have hHm : ∀ i a b, Measurable (H i a b) := by
      intro i a b
      rw [hH]
      dsimp only
      split
      · rename_i hab
        exact (hGm i a b hab).stronglyMeasurable_mk.measurable
      · exact measurable_const
    have hHae : ∀ i a b, a + b ≤ k - 1 →
        G i (a, b) =ᵐ[volume.restrict bubbleDisc] H i a b := by
      intro i a b h
      simp only [hH, dif_pos h]
      exact (hGm i a b h).ae_eq_mk
    set h : Fin 2 → ℕ → ℕ → PlaneCoord → ℝ := fun i a b =>
      if a + b = 0 then bubbleDisc.indicator (L i) else H i a b with hh
    have hh0 : ∀ i a b, a + b = 0 → ∀ w ∈ bubbleDisc, h i a b w = L i w := by
      intro i a b hab w hw
      simp only [hh, if_pos hab, indicator_of_mem hw]
    have hh1 : ∀ i a b, a + b ≠ 0 → h i a b = H i a b := by
      intro i a b hab
      simp only [hh, if_neg hab]
    have hhm : ∀ i a b, Measurable (h i a b) := by
      intro i a b
      rw [hh]
      dsimp only
      split
      · exact (hLm i).indicator measurableSet_bubbleDisc
      · exact hHm i a b
    have hA : Approximates 1 (k - 1) (fun n i => Fn i n) h
        (ENNReal.ofReal (2 * K * T)) (ENNReal.ofReal (T ^ 2)) := by
      refine ⟨fun n i => hFs i n, hhm, ENNReal.ofReal_lt_top,
        ENNReal.ofReal_lt_top, ⟨?_, ?_⟩, ?_⟩
      · intro i a b _ hab w hw _
        have hc : a + b = 0 := by omega
        rw [hh0 i a b hc w hw, show 1 - (a + b + 1) = 0 by omega, pow_zero, mul_one,
          Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hLv i w hw)
      · intro i a b hab hab2
        rw [hh1 i a b (by omega)]
        refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hGn i a b hab)
        filter_upwards [hHae i a b hab] with x hx
        rw [hx]
      · refine ⟨fun n => ENNReal.ofReal (2 * K * eps n), fun n => ENNReal.ofReal (eps n ^ 2),
          ?_, ?_, fun n => ⟨?_, ?_⟩⟩
        · have := ENNReal.tendsto_ofReal (tendsto_eps.const_mul (2 * K))
          simpa using this
        · have := ENNReal.tendsto_ofReal (tendsto_eps.pow 2)
          simpa using this
        · intro i a b _ hab w hw _
          have ha : a = 0 := by omega
          have hb' : b = 0 := by omega
          subst ha hb'
          have e : jetOf (fun i => Fn i n) i 0 0 w = mD 0 0 (Fn i n) w := rfl
          simp only [e, hh0 i 0 0 rfl w hw]
          rw [show 1 - (0 + 0 + 1) = 0 by omega, pow_zero, mul_one, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hLb i n w hw)
        · intro i a b hab hab2
          have e : jetOf (fun i => Fn i n) i a b = mD a b (Fn i n) := rfl
          simp only [e, hh1 i a b (by omega)]
          refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (happ i n a b hab)
          filter_upwards [hHae i a b hab] with x hx
          rw [hx]
    have hωL : ∀ i, ω i =ᵐ[volume.restrict bubbleDisc] L i := by
      intro i
      have h1 : ω i =ᵐ[volume.restrict bubbleDisc] G i (0, 0) :=
        (hG i (0, 0) ((mem_multi _ 0 0).2 (by omega))).1
      exact h1.trans (hLae i).symm
    have hfd : ∀ (y : PlaneCoord) (j : Fin 2), discFormPull dir N ω j y
        = ∑ i, rot dir.outwardSign j (bubbleParam dir N y) i * ω i (bubbleParam dir N y) := by
      intro y j
      unfold discFormPull
      rw [fderiv_bubble]
    have hae : ∀ j, g j =ᵐ[volume.restrict (dir.region N).strip]
        asm δ dir N h (formE dir.outwardSign j) := by
      intro j
      filter_upwards [ae_restrict_mem hstrip, ae_bubble dir N (hωL 0),
        ae_bubble dir N (hωL 1)] with y hy h0 h1
      have hz := bubble_mem dir N hy
      have e : asm δ dir N h (formE dir.outwardSign j) y
          = Real.exp (δ * (dir.outwardSign * (y 1 - N)))
            * (rot dir.outwardSign j (bubbleParam dir N y) 0 * h 0 0 0 (bubbleParam dir N y))
          + Real.exp (δ * (dir.outwardSign * (y 1 - N)))
            * (rot dir.outwardSign j (bubbleParam dir N y) 1
              * h 1 0 0 (bubbleParam dir N y)) := by
        simp [asm, formE, tm]
      rw [e, hh0 0 0 0 rfl _ hz, hh0 1 0 0 rfl _ hz, ← h0, ← h1]
      show Real.exp (δ * r.distance y) * discFormPull dir N ω j y = _
      rw [hdist, hfd, Fin.sum_univ_two]
      ring
    have hperg : ∀ j, IsEndPeriodic (dir.region N) (g j) := by
      intro j
      refine Eventually.of_forall fun y => ?_
      show Real.exp (δ * r.distance (y + planeDir 0)) * discFormPull dir N ω j (y + planeDir 0)
        = Real.exp (δ * r.distance y) * discFormPull dir N ω j y
      rw [hfd, hfd, hper1, hdist, hdist, hy1]
    set A := Real.sqrt (4 * K ^ 2 + 1) * T with hA'
    have hA0 : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) hT0
    have hMS : ENNReal.ofReal (2 * K * T) ^ 2 + ENNReal.ofReal (T ^ 2)
        = ENNReal.ofReal (A ^ 2) := by
      rw [← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), hA',
        mul_pow (Real.sqrt (4 * K ^ 2 + 1)) T, Real.sq_sqrt (by positivity)]
      congr 1
      ring
    have key : ∀ j, IsEndSobolev r (k - 1) (g j)
        ∧ endSobolevNorm r (k - 1) (g j) ≤ a2 * T := by
      intro j
      obtain ⟨Gj, hGj, hnorm⟩ := hCg dir j N _ h _ _ hA (g j) (hae j)
      refine ⟨⟨hperg j, Gj, hGj⟩, ?_⟩
      have h1 := endNorm_le hGj hCGt hA0
        (hnorm.trans (by rw [hMS]; exact mul_le_mul_right' (hCgle dir j) _))
      refine h1.trans (le_of_eq ?_)
      rw [hA', ha2]
      ring
    refine ⟨fun j => (key j).1, ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    refine (add_le_add (key 0).2 (key 1).2).trans ?_
    have h2 : a2 * T + a2 * T = 2 * a2 * T := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (by linarith) hT0

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback
end
