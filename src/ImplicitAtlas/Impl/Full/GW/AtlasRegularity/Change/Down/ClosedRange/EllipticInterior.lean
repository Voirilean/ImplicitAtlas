import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.EllipticVarJ

/-!
Interior `L^p(ℝ²)` a priori estimate for `∂₁ v + J(x) ∂₂ v` on relatively compact subsets
`V ⋐ W ⋐ U`, obtained by covering `closure V` with finitely many small balls from
`varJ_ball_lp_le` and multiplying by smooth product bump cutoffs.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

private lemma abs_rpow_add_le' {p : ℝ} (hp1 : 1 < p) (a b : ℝ) :
    |a + b| ^ p ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
  have h1 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have hm : |a| + |b| ≤ 2 * max |a| |b| := by linarith [le_max_left |a| |b|, le_max_right |a| |b|]
  calc |a + b| ^ p ≤ (2 * max |a| |b|) ^ p := rpow_le_rpow (abs_nonneg _) (h1.trans hm) (by linarith)
    _ = 2 ^ p * (max |a| |b|) ^ p := mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))
    _ ≤ 2 ^ p * (|a| ^ p + |b| ^ p) := by
        gcongr; rcases max_choice |a| |b| with h | h <;> rw [h]
        · linarith [rpow_nonneg (abs_nonneg b) p]
        · linarith [rpow_nonneg (abs_nonneg a) p]

private lemma setIntegral_biUnion_le_of_nonneg {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [DecidableEq ι] (S : Finset ι) {t : ι → Set α} (ht_m : ∀ i ∈ S, MeasurableSet (t i))
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hint : ∀ i ∈ S, IntegrableOn f (t i) μ) :
    ∫ x in ⋃ i ∈ S, t i, f x ∂μ ≤ ∑ i ∈ S, ∫ x in t i, f x ∂μ := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hmeas_s : MeasurableSet (⋃ i ∈ s, t i) :=
      Finset.measurableSet_biUnion s fun i hi => ht_m i (Finset.mem_insert_of_mem hi)
    have hint_s : IntegrableOn f (⋃ i ∈ s, t i) μ :=
      integrableOn_finset_iUnion.mpr fun i hi => hint i (Finset.mem_insert_of_mem hi)
    have hint_a : IntegrableOn f (t a) μ := hint a (Finset.mem_insert_self a s)
    have hma : MeasurableSet (t a) := ht_m a (Finset.mem_insert_self a s)
    have hunion : (⋃ i ∈ insert a s, t i) = t a ∪ ((⋃ i ∈ s, t i) \ t a) := by
      rw [Finset.set_biUnion_insert, union_diff_self]
    rw [hunion, setIntegral_union disjoint_sdiff_self_right (hmeas_s.diff hma) hint_a
      (hint_s.mono_set diff_subset), Finset.sum_insert ha]
    have hle1 : ∫ x in (⋃ i ∈ s, t i) \ t a, f x ∂μ ≤ ∫ x in ⋃ i ∈ s, t i, f x ∂μ :=
      setIntegral_mono_set hint_s (Eventually.of_forall hf) diff_subset.eventuallyLE
    have hle2 := ih (fun i hi => ht_m i (Finset.mem_insert_of_mem hi))
      (fun i hi => hint i (Finset.mem_insert_of_mem hi))
    linarith

/-- Single-ball cutoff estimate on `ball x₀ (r/2)` inside `W ⋐ U`. -/
private lemma varJ_cutoff_ball_le {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {U W : Set (ℝ × ℝ)} (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWU : closure W ⊆ U)
    {J : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hJ_cont : ContinuousOn J U) (hJ_sq : ∀ x ∈ U, J x * J x = -1)
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ∈ W) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Metric.ball x₀ r ⊆ W ∧
      ∀ {v : ℝ × ℝ → (Fin d → ℝ)}, ContDiff ℝ 5 v →
        (∑ j : Fin d, ((∫ x in Metric.ball x₀ (r / 2), |d1R v x j| ^ p) +
          (∫ x in Metric.ball x₀ (r / 2), |d2R v x j| ^ p))) ≤
        C * ((∑ j : Fin d, ∫ x in W, |crOp J v x j| ^ p) +
          (∑ j : Fin d, ∫ x in W, |v x j| ^ p)) := by
  obtain ⟨r, C₀, hr, hC₀, hballW, hballEst⟩ := varJ_ball_lp_le hp1 hW
    (hJ_cont.mono (subset_closure.trans hWU)) (fun x hx => hJ_sq x (hWU (subset_closure hx))) hx₀
  let φ₁ : ContDiffBump x₀.1 := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let φ₂ : ContDiffBump x₀.2 := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  let χ : ℝ × ℝ → ℝ := fun x => φ₁ x.1 * φ₂ x.2
  have hφ₁_cd : ContDiff ℝ 5 φ₁ := φ₁.contDiff (n := 5)
  have hφ₂_cd : ContDiff ℝ 5 φ₂ := φ₂.contDiff (n := 5)
  have hχ_cd : ContDiff ℝ 5 χ := (hφ₁_cd.comp contDiff_fst).mul (hφ₂_cd.comp contDiff_snd)
  have hχ_tsupp : tsupport χ ⊆ Metric.closedBall x₀ (3 * r / 4) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_ball
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨(Metric.mem_ball.mp (φ₁.support_eq.subset fun h0 => hx (by simp [χ, h0]))).le,
      (Metric.mem_ball.mp (φ₂.support_eq.subset fun h0 => hx (by simp [χ, h0]))).le⟩
  have hχ_ball : tsupport χ ⊆ Metric.ball x₀ r :=
    hχ_tsupp.trans (Metric.closedBall_subset_ball (by linarith))
  have hχ_supp : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 * r / 4))
      ((subset_tsupport χ).trans hχ_tsupp)
  have hχ_one : ∀ x ∈ Metric.ball x₀ (r / 2), χ x = 1 := fun x hx => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
    simp [χ, φ₁.one_of_mem_closedBall (Metric.mem_closedBall.mpr hx.1.le),
      φ₂.one_of_mem_closedBall (Metric.mem_closedBall.mpr hx.2.le)]
  have hdφ₁_c : Continuous (deriv φ₁) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (φ₁.contDiff (n := 2))).2.2.continuous
  have hdφ₂_c : Continuous (deriv φ₂) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (φ₂.contDiff (n := 2))).2.2.continuous
  have hM_ex : ∃ M : ℝ, 1 ≤ M ∧
      (∀ x ∈ closure W, |χ x| ≤ M) ∧
      (∀ x ∈ closure W, |deriv φ₁ x.1 * φ₂ x.2| ≤ M) ∧
      (∀ x ∈ closure W, ∀ j k : Fin d, |φ₁ x.1 * deriv φ₂ x.2 * J x j k| ≤ M) := by
    obtain ⟨M1, hM1⟩ := hWc.exists_bound_of_continuousOn hχ_cd.continuous.continuousOn
    obtain ⟨M2, hM2⟩ := hWc.exists_bound_of_continuousOn
      ((hdφ₁_c.comp continuous_fst).mul (hφ₂_cd.continuous.comp continuous_snd)).continuousOn
    have hJ_bd : ∀ j k : Fin d, ∃ Mjk : ℝ, ∀ x ∈ closure W, |φ₁ x.1 * deriv φ₂ x.2 * J x j k| ≤ Mjk := fun j k => by
      have hJjk : ContinuousOn (fun x => J x j k) (closure W) :=
        ((continuous_apply k).comp (continuous_apply j : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => A j)).comp_continuousOn
          (hJ_cont.mono hWU)
      have hc : ContinuousOn (fun x => φ₁ x.1 * deriv φ₂ x.2 * J x j k) (closure W) :=
        ((hφ₁_cd.continuous.comp continuous_fst).mul (hdφ₂_c.comp continuous_snd)).continuousOn.mul hJjk
      obtain ⟨Mjk, hMjk⟩ := hWc.exists_bound_of_continuousOn hc
      exact ⟨Mjk, fun x hx => by simpa only [Real.norm_eq_abs] using hMjk x hx⟩
    choose Mjk hMjk using hJ_bd
    let S : ℝ := ∑ j' : Fin d, ∑ k' : Fin d, max (Mjk j' k') 0
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hsum_nn : ∀ j k : Fin d, Mjk j k ≤ S := fun j k =>
      (le_max_left _ _).trans <|
        (Finset.single_le_sum (f := fun k' => max (Mjk j k') 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ k)).trans <|
        Finset.single_le_sum (f := fun j' => ∑ k' : Fin d, max (Mjk j' k') 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ j)
    let M' : ℝ := 1 + max M1 0 + max M2 0 + S
    refine ⟨M', by dsimp only [M']; linarith [le_max_right M1 0, le_max_right M2 0],
      fun x hx => ?_, fun x hx => ?_, fun x hx j k => ?_⟩
    · have := hM1 x hx; rw [Real.norm_eq_abs] at this; dsimp only [M']; linarith [le_max_left M1 0, le_max_right M2 0]
    · have := hM2 x hx; simp only [Function.comp_apply, Real.norm_eq_abs] at this; dsimp only [M']; linarith [le_max_right M1 0, le_max_left M2 0]
    · have := hMjk j k x hx; dsimp only [M']; linarith [le_max_right M1 0, le_max_right M2 0, hsum_nn j k]
  obtain ⟨M, hM1, hMχ, hMd1, hMd2⟩ := hM_ex
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
  let K : ℝ := C₀ * (2 ^ p * M ^ p + 2 ^ p * (2 ^ p * M ^ p + 2 ^ p * (M * (d : ℝ)) ^ p * (d : ℝ))) + 1
  refine ⟨r, K, hr, by positivity, hballW, fun {v} hv => ?_⟩
  let w : ℝ × ℝ → (Fin d → ℝ) := fun x j => χ x * v x j
  have hw_cd : ContDiff ℝ 5 w := by rw [contDiff_pi]; intro j; exact hχ_cd.mul ((contDiff_apply ℝ ℝ j).comp hv)
  have hw_supp_sub : Function.support w ⊆ tsupport χ := fun x hx => by
    rw [Function.mem_support] at hx
    exact subset_tsupport χ fun h0 => hx (by funext j; simp [w, h0])
  have hw_tsupp : tsupport w ⊆ Metric.ball x₀ r :=
    (closure_minimal hw_supp_sub (isClosed_tsupport χ)).trans hχ_ball
  have hw_supp : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact hχ_supp.isCompact hw_supp_sub
  have hw_d1 : ∀ x j, d1R w x j = χ x * d1R v x j + (deriv φ₁ x.1 * φ₂ x.2) * v x j := fun x j => by
    have h1 : HasDerivAt (fun s => φ₁ s * φ₂ x.2) (deriv φ₁ x.1 * φ₂ x.2) x.1 :=
      ((hφ₁_cd.differentiable (by norm_num) x.1).hasDerivAt).mul_const (φ₂ x.2)
    have h2 : HasDerivAt (fun s => v (s, x.2) j) (d1R v x j) x.1 :=
      (((contDiff_apply ℝ ℝ j).comp hv).comp (contDiff_id.prod contDiff_const) |>.differentiable (by norm_num) x.1).hasDerivAt
    have h4 : deriv (fun s => w (s, x.2) j) x.1 = (deriv φ₁ x.1 * φ₂ x.2) * v x j + χ x * d1R v x j := (h1.mul h2).deriv
    change deriv (fun s => w (s, x.2) j) x.1 = _; rw [h4]; ring
  have hw_d2 : ∀ x j, d2R w x j = χ x * d2R v x j + (φ₁ x.1 * deriv φ₂ x.2) * v x j := fun x j => by
    have h1 : HasDerivAt (fun t => φ₁ x.1 * φ₂ t) (φ₁ x.1 * deriv φ₂ x.2) x.2 :=
      ((hφ₂_cd.differentiable (by norm_num) x.2).hasDerivAt).const_mul (φ₁ x.1)
    have h2 : HasDerivAt (fun t => v (x.1, t) j) (d2R v x j) x.2 :=
      (((contDiff_apply ℝ ℝ j).comp hv).comp (contDiff_const.prod contDiff_id) |>.differentiable (by norm_num) x.2).hasDerivAt
    have h4 : deriv (fun t => w (x.1, t) j) x.2 = (φ₁ x.1 * deriv φ₂ x.2) * v x j + χ x * d2R v x j := (h1.mul h2).deriv
    change deriv (fun t => w (x.1, t) j) x.2 = _; rw [h4]; ring
  have hw_cr : ∀ x j, crOp J w x j =
      χ x * crOp J v x j + ((deriv φ₁ x.1 * φ₂ x.2) * v x j +
        ∑ k : Fin d, (φ₁ x.1 * deriv φ₂ x.2 * J x j k) * v x k) := fun x j => by
    unfold crOp; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, hw_d1, hw_d2, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ k : Fin d, J x j k * (χ x * d2R v x k) = χ x * ∑ k : Fin d, J x j k * d2R v x k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ k : Fin d, J x j k * (φ₁ x.1 * deriv φ₂ x.2 * v x k) =
        ∑ k : Fin d, (φ₁ x.1 * deriv φ₂ x.2 * J x j k) * v x k :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2]; ring
  have hlow : ∑ j : Fin d, ((∫ x in Metric.ball x₀ (r / 2), |d1R v x j| ^ p) +
      (∫ x in Metric.ball x₀ (r / 2), |d2R v x j| ^ p)) ≤
      ∑ j : Fin d, ((∫ x : ℝ × ℝ, |d1R w x j| ^ p) + (∫ x : ℝ × ℝ, |d2R w x j| ^ p)) := by
    refine Finset.sum_le_sum fun j _ => add_le_add ?_ ?_
    · have heq : Set.EqOn (fun x => |d1R v x j| ^ p) (fun x => |d1R w x j| ^ p) (Metric.ball x₀ (r / 2)) := fun x hx => by
        have hopen : IsOpen ((fun s : ℝ => (s, x.2)) ⁻¹' Metric.ball x₀ (r / 2)) :=
          Metric.isOpen_ball.preimage (continuous_id.prod_mk continuous_const)
        have h0 : (fun s => w (s, x.2) j) =ᶠ[𝓝 x.1] (fun s => v (s, x.2) j) := by
          filter_upwards [hopen.mem_nhds hx] with s hs; simp [w, hχ_one (s, x.2) hs]
        have hd : d1R w x j = d1R v x j := h0.deriv_eq
        dsimp only; rw [hd]
      rw [setIntegral_congr_fun measurableSet_ball heq]
      exact setIntegral_le_integral
        (integrable_abs_rpow_of_compact hp1 (contDiff_d1R (n := 4) hw_cd j).continuous (hasCompactSupport_d1R hw_supp j))
        (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _)
    · have heq : Set.EqOn (fun x => |d2R v x j| ^ p) (fun x => |d2R w x j| ^ p) (Metric.ball x₀ (r / 2)) := fun x hx => by
        have hopen : IsOpen ((fun t : ℝ => (x.1, t)) ⁻¹' Metric.ball x₀ (r / 2)) :=
          Metric.isOpen_ball.preimage (continuous_const.prod_mk continuous_id)
        have h0 : (fun t => w (x.1, t) j) =ᶠ[𝓝 x.2] (fun t => v (x.1, t) j) := by
          filter_upwards [hopen.mem_nhds hx] with t ht; simp [w, hχ_one (x.1, t) ht]
        have hd : d2R w x j = d2R v x j := h0.deriv_eq
        dsimp only; rw [hd]
      rw [setIntegral_congr_fun measurableSet_ball heq]
      exact setIntegral_le_integral
        (integrable_abs_rpow_of_compact hp1 (contDiff_d2R (n := 4) hw_cd j).continuous (hasCompactSupport_d2R hw_supp j))
        (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _)
  have hv_int : ∀ k : Fin d, IntegrableOn (fun x => |v x k| ^ p) W volume := fun k =>
    (((contDiff_apply ℝ ℝ k).comp hv).continuous.abs.rpow_const (fun _ => Or.inr (by linarith))).continuousOn.integrableOn_compact
      hWc |>.mono_set subset_closure
  have hcrv_int : ∀ j : Fin d, IntegrableOn (fun x => |crOp J v x j| ^ p) W volume := fun j => by
    have hc : ContinuousOn (fun x => crOp J v x j) (closure W) := by
      unfold crOp; simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (contDiff_d1R (n := 4) hv j).continuous.continuousOn.add
        (continuousOn_finset_sum _ fun k _ =>
          (((continuous_apply k).comp (continuous_apply j)).comp_continuousOn (hJ_cont.mono hWU)).mul
            (contDiff_d2R (n := 4) hv k).continuous.continuousOn)
    exact (hc.abs.rpow_const (fun _ _ => Or.inr (by linarith))).integrableOn_compact hWc |>.mono_set subset_closure
  have hcrw_zero : ∀ j x, x ∉ W → crOp J w x j = 0 := fun j x hx => by
    have hnot : x ∉ tsupport w := fun hm => hx (hballW (hw_tsupp hm))
    have h10 : d1R w x j = 0 := by
      have h0 : (fun s => w (s, x.2) j) =ᶠ[𝓝 x.1] fun _ => 0 := by
        filter_upwards [((isClosed_tsupport w).isOpen_compl.preimage (continuous_id.prod_mk continuous_const)).mem_nhds hnot]
          with s hs; exact congr_fun (image_eq_zero_of_nmem_tsupport hs) _
      unfold d1R; rw [h0.deriv_eq, deriv_const]
    have h20 : ∀ m, d2R w x m = 0 := fun m => by
      have h0 : (fun t => w (x.1, t) m) =ᶠ[𝓝 x.2] fun _ => 0 := by
        filter_upwards [((isClosed_tsupport w).isOpen_compl.preimage (continuous_const.prod_mk continuous_id)).mem_nhds hnot]
          with t ht; exact congr_fun (image_eq_zero_of_nmem_tsupport ht) _
      unfold d2R; rw [h0.deriv_eq, deriv_const]
    unfold crOp; simp [Matrix.mulVec, dotProduct, h10, h20]
  have hcrw_le : ∀ j : Fin d, ∫ x : ℝ × ℝ, |crOp J w x j| ^ p ≤
      2 ^ p * M ^ p * (∫ x in W, |crOp J v x j| ^ p) +
      2 ^ p * (2 ^ p * M ^ p) * (∫ x in W, |v x j| ^ p) +
      2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p) * ∑ k : Fin d, ∫ x in W, |v x k| ^ p := fun j => by
    have hEqW : ∫ x : ℝ × ℝ, |crOp J w x j| ^ p = ∫ x in W, |crOp J w x j| ^ p := by
      rw [← integral_indicator hW.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ W
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_not_mem hx]; dsimp only
        rw [hcrw_zero j x hx, abs_zero, Real.zero_rpow (by linarith : p ≠ 0)]
    rw [hEqW]
    have hcrw_intW : IntegrableOn (fun x => |crOp J w x j| ^ p) W volume := by
      have hc : ContinuousOn (fun x => crOp J w x j) (closure W) := by
        unfold crOp; simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        exact (contDiff_d1R (n := 4) hw_cd j).continuous.continuousOn.add
          (continuousOn_finset_sum _ fun k _ =>
            (((continuous_apply k).comp (continuous_apply j)).comp_continuousOn (hJ_cont.mono hWU)).mul
              (contDiff_d2R (n := 4) hw_cd k).continuous.continuousOn)
      exact (hc.abs.rpow_const (fun _ _ => Or.inr (by linarith))).integrableOn_compact hWc |>.mono_set subset_closure
    have hpt : ∀ x ∈ W, |crOp J w x j| ^ p ≤
        2 ^ p * M ^ p * |crOp J v x j| ^ p +
        2 ^ p * (2 ^ p * M ^ p) * |v x j| ^ p +
        2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p) * ∑ k : Fin d, |v x k| ^ p := fun x hx => by
      have hxW : x ∈ closure W := subset_closure hx
      rw [hw_cr x j]
      have h1 := abs_rpow_add_le' hp1 (χ x * crOp J v x j)
        ((deriv φ₁ x.1 * φ₂ x.2) * v x j + ∑ k : Fin d, (φ₁ x.1 * deriv φ₂ x.2 * J x j k) * v x k)
      have h2 := abs_rpow_add_le' hp1 ((deriv φ₁ x.1 * φ₂ x.2) * v x j)
        (∑ k : Fin d, (φ₁ x.1 * deriv φ₂ x.2 * J x j k) * v x k)
      have ha : |χ x * crOp J v x j| ^ p ≤ M ^ p * |crOp J v x j| ^ p := by
        rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) (hMχ x hxW) (by linarith)) (rpow_nonneg (abs_nonneg _) _)
      have hb : |(deriv φ₁ x.1 * φ₂ x.2) * v x j| ^ p ≤ M ^ p * |v x j| ^ p := by
        rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_right (rpow_le_rpow (abs_nonneg _) (hMd1 x hxW) (by linarith)) (rpow_nonneg (abs_nonneg _) _)
      have hc : |∑ k : Fin d, (φ₁ x.1 * deriv φ₂ x.2 * J x j k) * v x k| ^ p ≤
          (M * (d : ℝ)) ^ p * ∑ k : Fin d, |v x k| ^ p := by
        have hle : |∑ k : Fin d, (φ₁ x.1 * deriv φ₂ x.2 * J x j k) * v x k| ≤ M * ∑ k : Fin d, |v x k| := by
          calc |∑ k : Fin d, (φ₁ x.1 * deriv φ₂ x.2 * J x j k) * v x k|
              ≤ ∑ k : Fin d, |(φ₁ x.1 * deriv φ₂ x.2 * J x j k) * v x k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin d, M * |v x k| := Finset.sum_le_sum fun k _ => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMd2 x hxW j k) (abs_nonneg _)
            _ = M * ∑ k : Fin d, |v x k| := (Finset.mul_sum _ _ _).symm
        calc |∑ k : Fin d, (φ₁ x.1 * deriv φ₂ x.2 * J x j k) * v x k| ^ p
            ≤ (M * ∑ k : Fin d, |v x k|) ^ p := rpow_le_rpow (abs_nonneg _) hle (by linarith)
          _ = M ^ p * (∑ k : Fin d, |v x k|) ^ p := mul_rpow hM_pos.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ M ^ p * ((d : ℝ) ^ p * ∑ k : Fin d, |v x k| ^ p) := by
              gcongr; simpa only [Finset.card_univ, Fintype.card_fin] using
                rpow_finset_sum_le Finset.univ hp1 (fun k _ => abs_nonneg (v x k))
          _ = (M * (d : ℝ)) ^ p * ∑ k : Fin d, |v x k| ^ p := by
              rw [mul_rpow hM_pos.le (Nat.cast_nonneg d), mul_assoc]
      have h2p : (0 : ℝ) ≤ 2 ^ p := rpow_nonneg (by norm_num) p
      have h2p2 : (0 : ℝ) ≤ 2 ^ p * 2 ^ p := mul_nonneg h2p h2p
      nlinarith
    have hi1 : IntegrableOn (fun x => 2 ^ p * M ^ p * |crOp J v x j| ^ p) W volume := (hcrv_int j).const_mul _
    have hi2 : IntegrableOn (fun x => 2 ^ p * (2 ^ p * M ^ p) * |v x j| ^ p) W volume := (hv_int j).const_mul _
    have hi3 : IntegrableOn (fun x => 2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p) * ∑ k : Fin d, |v x k| ^ p) W volume :=
      (integrable_finset_sum _ fun k _ => hv_int k).const_mul _
    calc ∫ x in W, |crOp J w x j| ^ p
        ≤ ∫ x in W, ((2 ^ p * M ^ p * |crOp J v x j| ^ p + 2 ^ p * (2 ^ p * M ^ p) * |v x j| ^ p) +
            2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p) * ∑ k : Fin d, |v x k| ^ p) :=
          setIntegral_mono_on hcrw_intW ((hi1.add hi2).add hi3) hW.measurableSet hpt
      _ = (∫ x in W, (2 ^ p * M ^ p * |crOp J v x j| ^ p + 2 ^ p * (2 ^ p * M ^ p) * |v x j| ^ p)) +
          ∫ x in W, 2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p) * ∑ k : Fin d, |v x k| ^ p :=
          integral_add (hi1.add hi2) hi3
      _ = 2 ^ p * M ^ p * (∫ x in W, |crOp J v x j| ^ p) +
          2 ^ p * (2 ^ p * M ^ p) * (∫ x in W, |v x j| ^ p) +
          2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p) * ∑ k : Fin d, ∫ x in W, |v x k| ^ p := by
          rw [integral_add hi1 hi2, integral_mul_left, integral_mul_left, integral_mul_left,
              integral_finset_sum _ fun k _ => hv_int k]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcrw_le j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmain := hlow.trans ((hballEst hw_cd hw_supp hw_tsupp).trans (mul_le_mul_of_nonneg_left hsum hC₀.le))
  have hS1_nn : 0 ≤ ∑ j : Fin d, ∫ x in W, |crOp J v x j| ^ p :=
    Finset.sum_nonneg fun _ _ => setIntegral_nonneg hW.measurableSet fun _ _ => rpow_nonneg (abs_nonneg _) _
  have hS2_nn : 0 ≤ ∑ j : Fin d, ∫ x in W, |v x j| ^ p :=
    Finset.sum_nonneg fun _ _ => setIntegral_nonneg hW.measurableSet fun _ _ => rpow_nonneg (abs_nonneg _) _
  have hK1 : C₀ * (2 ^ p * M ^ p) ≤ K := by
    dsimp only [K]; nlinarith [show (0 : ℝ) ≤ 2 ^ p * (2 ^ p * M ^ p + 2 ^ p * (M * (d : ℝ)) ^ p * (d : ℝ)) by positivity]
  have hK2 : C₀ * (2 ^ p * (2 ^ p * M ^ p) + (d : ℝ) * (2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p))) ≤ K := by
    dsimp only [K]
    have : C₀ * (2 ^ p * (2 ^ p * M ^ p) + (d : ℝ) * (2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p))) =
        C₀ * (2 ^ p * (2 ^ p * M ^ p + 2 ^ p * (M * (d : ℝ)) ^ p * (d : ℝ))) := by ring
    nlinarith [show (0 : ℝ) ≤ C₀ * (2 ^ p * M ^ p) by positivity]
  calc ∑ j : Fin d, ((∫ x in Metric.ball x₀ (r / 2), |d1R v x j| ^ p) +
        (∫ x in Metric.ball x₀ (r / 2), |d2R v x j| ^ p))
      ≤ C₀ * (2 ^ p * M ^ p * (∑ j : Fin d, ∫ x in W, |crOp J v x j| ^ p) +
          2 ^ p * (2 ^ p * M ^ p) * (∑ j : Fin d, ∫ x in W, |v x j| ^ p) +
          (d : ℝ) * (2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p) * ∑ k : Fin d, ∫ x in W, |v x k| ^ p)) := hmain
    _ = C₀ * (2 ^ p * M ^ p) * (∑ j : Fin d, ∫ x in W, |crOp J v x j| ^ p) +
        C₀ * (2 ^ p * (2 ^ p * M ^ p) + (d : ℝ) * (2 ^ p * (2 ^ p * (M * (d : ℝ)) ^ p))) *
          (∑ j : Fin d, ∫ x in W, |v x j| ^ p) := by ring
    _ ≤ K * ((∑ j : Fin d, ∫ x in W, |crOp J v x j| ^ p) + (∑ j : Fin d, ∫ x in W, |v x j| ^ p)) := by nlinarith

/-- Smooth interior `L^p(ℝ²)` a priori estimate for `∂₁ v + J(x) ∂₂ v` on `V ⋐ W ⋐ U`. -/
theorem varJ_interior_smooth_lp_le {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {U V W : Set (ℝ × ℝ)} (_hV : IsOpen V) (hVc : IsCompact (closure V)) (hVW : closure V ⊆ W)
    (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWU : closure W ⊆ U)
    {J : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hJ_cont : ContinuousOn J U) (hJ_sq : ∀ x ∈ U, J x * J x = -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v : ℝ × ℝ → (Fin d → ℝ)}, ContDiff ℝ 5 v →
      (∑ j : Fin d, ((∫ x in V, |d1R v x j| ^ p) + (∫ x in V, |d2R v x j| ^ p))) ≤
        C * ((∑ j : Fin d, ∫ x in W, |crOp J v x j| ^ p) +
          (∑ j : Fin d, ∫ x in W, |v x j| ^ p)) := by
  have hcov : ∀ x ∈ closure V, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ Metric.ball x r ⊆ W ∧
      ∀ {v : ℝ × ℝ → (Fin d → ℝ)}, ContDiff ℝ 5 v →
        (∑ j : Fin d, ((∫ y in Metric.ball x (r / 2), |d1R v y j| ^ p) +
          (∫ y in Metric.ball x (r / 2), |d2R v y j| ^ p))) ≤
        C * ((∑ j : Fin d, ∫ y in W, |crOp J v y j| ^ p) +
          (∑ j : Fin d, ∫ y in W, |v y j| ^ p)) :=
    fun x hx => varJ_cutoff_ball_le hp1 hW hWc hWU hJ_cont hJ_sq (hVW hx)
  choose r C hr hC hballW hballEst using hcov
  have hopen_cov : closure V ⊆ ⋃ x : closure V, Metric.ball x.1 (r x.1 x.2 / 2) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr x hx))⟩
  obtain ⟨S, hS⟩ := hVc.elim_finite_subcover (fun x : closure V => Metric.ball x.1 (r x.1 x.2 / 2)) (fun _ => Metric.isOpen_ball) hopen_cov
  refine ⟨(∑ x ∈ S, C x.1 x.2) + 1, by have : 0 ≤ ∑ x ∈ S, C x.1 x.2 := Finset.sum_nonneg fun x _ => (hC x.1 x.2).le; linarith, fun {v} hv => ?_⟩
  have hVsub : V ⊆ ⋃ x ∈ S, Metric.ball x.1 (r x.1 x.2 / 2) := subset_closure.trans hS
  have hd1_int : ∀ j : Fin d, ∀ x ∈ S, IntegrableOn (fun y => |d1R v y j| ^ p) (Metric.ball x.1 (r x.1 x.2 / 2)) volume :=
    fun j x _ => ((contDiff_d1R (n := 4) hv j).continuous.abs.rpow_const (fun _ => Or.inr (by linarith))).continuousOn.integrableOn_compact (isCompact_closedBall x.1 (r x.1 x.2 / 2)) |>.mono_set Metric.ball_subset_closedBall
  have hd2_int : ∀ j : Fin d, ∀ x ∈ S, IntegrableOn (fun y => |d2R v y j| ^ p) (Metric.ball x.1 (r x.1 x.2 / 2)) volume :=
    fun j x _ => ((contDiff_d2R (n := 4) hv j).continuous.abs.rpow_const (fun _ => Or.inr (by linarith))).continuousOn.integrableOn_compact (isCompact_closedBall x.1 (r x.1 x.2 / 2)) |>.mono_set Metric.ball_subset_closedBall
  have hmono : ∑ j : Fin d, ((∫ y in V, |d1R v y j| ^ p) + (∫ y in V, |d2R v y j| ^ p)) ≤
      ∑ x ∈ S, ∑ j : Fin d, ((∫ y in Metric.ball x.1 (r x.1 x.2 / 2), |d1R v y j| ^ p) + (∫ y in Metric.ball x.1 (r x.1 x.2 / 2), |d2R v y j| ^ p)) := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ => ?_; rw [Finset.sum_add_distrib]; refine add_le_add ?_ ?_
    · exact (setIntegral_mono_set (integrableOn_finset_iUnion.mpr fun x hx => hd1_int j x hx) (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _) hVsub.eventuallyLE).trans (setIntegral_biUnion_le_of_nonneg S (fun _ _ => measurableSet_ball) (fun _ => rpow_nonneg (abs_nonneg _) _) (hd1_int j))
    · exact (setIntegral_mono_set (integrableOn_finset_iUnion.mpr fun x hx => hd2_int j x hx) (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _) hVsub.eventuallyLE).trans (setIntegral_biUnion_le_of_nonneg S (fun _ _ => measurableSet_ball) (fun _ => rpow_nonneg (abs_nonneg _) _) (hd2_int j))
  have hsum_est : ∑ x ∈ S, ∑ j : Fin d, ((∫ y in Metric.ball x.1 (r x.1 x.2 / 2), |d1R v y j| ^ p) + (∫ y in Metric.ball x.1 (r x.1 x.2 / 2), |d2R v y j| ^ p)) ≤
      (∑ x ∈ S, C x.1 x.2) * ((∑ j : Fin d, ∫ y in W, |crOp J v y j| ^ p) + (∑ j : Fin d, ∫ y in W, |v y j| ^ p)) := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun x _ => hballEst x.1 x.2 hv
  have hrhs_nn : 0 ≤ (∑ j : Fin d, ∫ y in W, |crOp J v y j| ^ p) + (∑ j : Fin d, ∫ y in W, |v y j| ^ p) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => setIntegral_nonneg hW.measurableSet fun _ _ => rpow_nonneg (abs_nonneg _) _) (Finset.sum_nonneg fun _ _ => setIntegral_nonneg hW.measurableSet fun _ _ => rpow_nonneg (abs_nonneg _) _)
  nlinarith
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
end
