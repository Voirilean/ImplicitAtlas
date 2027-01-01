import ImplicitAtlas.Impl.Full.GW.CokernelComparison.BanachSpaces

/-!
# Bounded CLM extension `sobolevOp` and `IsSobolevValue` characterization

Wraps `Source H k p hp` and `FormSpace H k p hp` as Banach spaces `SourceBanach` and `FormBanach`,
extends `linearizedDbar c` uniquely from smooth directions to a bounded linear operator
`sobolevOp : SourceBanach H k p hadm →L[ℝ] FormBanach H k p hp`, characterizes `IsSobolevValue`,
and proves parts 1 and 2 of `SobolevFredholm`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Unique limit of `linearizedDbar c` along smooth approximating sequences in `SourceBanach`. -/
theorem exists_sobolevOp_limit {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p)
    (v : SourceBanach H k p hadm) :
    ∃! y : FormBanach H k p (admissible_isSobolevExponent hadm),
      ∀ (w : ℕ → Directions a) (hw : ∀ m, SmoothDirection a (w m)),
        Tendsto (fun m => directionNorm H k p (w m - sourceBanachVal H k p hadm v)) atTop (𝓝 0) →
        Tendsto (fun m => toFormBanach H k (admissible_isSobolevExponent hadm) (linearizedDbar c (w m))
          (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) H k hadm.2.1)) atTop (𝓝 y) := by
  set hp := admissible_isSobolevExponent hadm
  obtain ⟨C, hC, hbd⟩ := linearizedDbar_bound M c H k hadm.1 hadm.2.1
  have hdiff_le : ∀ {w₁ w₂ : Directions a} (h₁ : SmoothDirection a w₁) (h₂ : SmoothDirection a w₂),
      ‖toFormBanach H k hp (linearizedDbar c w₁) (smoothForm_sobolev (linearizedDbar_smoothForm M c h₁) H k hadm.2.1) -
        toFormBanach H k hp (linearizedDbar c w₂) (smoothForm_sobolev (linearizedDbar_smoothForm M c h₂) H k hadm.2.1)‖ ≤
        C * directionNorm H k p (w₁ - w₂) := by
    intro w₁ w₂ h₁ h₂
    have hs12 : SmoothDirection a (w₁ - w₂) := smoothDirection_sub H h₁ h₂
    have hsub_eq : linearizedDbar c w₁ - linearizedDbar c w₂ = linearizedDbar c (w₁ - w₂) :=
      (linearizedDbar_sub M c h₁ h₂).symm
    have hsub_sob : SobolevForm H k p (linearizedDbar c w₁ - linearizedDbar c w₂) := by
      rw [hsub_eq]; exact smoothForm_sobolev (linearizedDbar_smoothForm M c hs12) H k hadm.2.1
    rw [← toFormBanach_sub H k hp _ _ hsub_sob]
    refine (norm_toFormBanach_le H k hp _ hsub_sob).trans ?_
    rw [hsub_eq]; exact hbd (w₁ - w₂) hs12
  have hdir_tri : ∀ {w₁ w₂ : Directions a} (h₁ : SobolevDirection H k p w₁) (h₂ : SobolevDirection H k p w₂),
      directionNorm H k p (w₁ - w₂) ≤
        directionNorm H k p (w₁ - sourceBanachVal H k p hadm v) +
        directionNorm H k p (w₂ - sourceBanachVal H k p hadm v) := by
    intro w₁ w₂ h₁ h₂
    let u₁ : SourceBanach H k p hadm := sourceBanachMk H k p hadm w₁ h₁
    let u₂ : SourceBanach H k p hadm := sourceBanachMk H k p hadm w₂ h₂
    have h1 : directionNorm H k p (w₁ - w₂) = ‖u₁ - u₂‖ := by rw [norm_sourceBanach, map_sub]; rfl
    have h2 : directionNorm H k p (w₁ - sourceBanachVal H k p hadm v) = ‖u₁ - v‖ := by rw [norm_sourceBanach, map_sub]; rfl
    have h3 : directionNorm H k p (w₂ - sourceBanachVal H k p hadm v) = ‖u₂ - v‖ := by rw [norm_sourceBanach, map_sub]; rfl
    rw [h1, h2, h3]
    calc ‖u₁ - u₂‖ = ‖(u₁ - v) - (u₂ - v)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖u₁ - v‖ + ‖u₂ - v‖ := norm_sub_le _ _
  have happrox : ∀ m : ℕ, ∃ w : Directions a, SmoothDirection a w ∧
      directionNorm H k p (w - sourceBanachVal H k p hadm v) < 1 / ((m : ℝ) + 1) := fun m =>
    smooth_dense_direction H k hadm (sourceBanachVal_mem H k p hadm v) (by positivity)
  choose w₀ hw₀ hdist₀ using happrox
  have hlim₀ : Tendsto (fun m => directionNorm H k p (w₀ m - sourceBanachVal H k p hadm v)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (fun m => (hdist₀ m).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let yseq : ℕ → FormBanach H k p hp := fun m =>
    toFormBanach H k hp (linearizedDbar c (w₀ m))
      (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw₀ m)) H k hadm.2.1)
  have hcauchy : CauchySeq yseq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim₀) (ε / (2 * C)) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have hi' : directionNorm H k p (w₀ i - sourceBanachVal H k p hadm v) < ε / (2 * C) := by
      have h := hN i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)] at h
      exact h
    have hj' : directionNorm H k p (w₀ j - sourceBanachVal H k p hadm v) < ε / (2 * C) := by
      have h := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)] at h
      exact h
    have htri := hdir_tri (smoothDirection_sobolev (hw₀ i) H k hadm.2.1) (smoothDirection_sobolev (hw₀ j) H k hadm.2.1)
    calc ‖yseq i - yseq j‖ ≤ C * directionNorm H k p (w₀ i - w₀ j) := hdiff_le (hw₀ i) (hw₀ j)
      _ ≤ C * (directionNorm H k p (w₀ i - sourceBanachVal H k p hadm v) +
               directionNorm H k p (w₀ j - sourceBanachVal H k p hadm v)) := mul_le_mul_of_nonneg_left htri hC.le
      _ < C * (ε / (2 * C) + ε / (2 * C)) := mul_lt_mul_of_pos_left (add_lt_add hi' hj') hC
      _ = ε := by field_simp; ring
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y, fun w hw hw_lim => ?_, fun y' hy' => tendsto_nhds_unique (hy' w₀ hw₀ hlim₀) hy⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hy) (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 (hlim₀.add hw_lim)) (ε / (2 * C)) (by positivity)
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  have h1 : dist (yseq m) y < ε / 2 := hN₁ m ((le_max_left N₁ N₂).trans hm)
  have h2 : directionNorm H k p (w₀ m - sourceBanachVal H k p hadm v) +
      directionNorm H k p (w m - sourceBanachVal H k p hadm v) < ε / (2 * C) := by
    have h := hN₂ m ((le_max_right N₁ N₂).trans hm)
    rw [add_zero, Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
      (by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))] at h
    exact h
  have h3 : dist (toFormBanach H k hp (linearizedDbar c (w m))
      (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) H k hadm.2.1)) (yseq m) < ε / 2 := by
    rw [dist_eq_norm]
    have htri := hdir_tri (smoothDirection_sobolev (hw m) H k hadm.2.1) (smoothDirection_sobolev (hw₀ m) H k hadm.2.1)
    calc ‖_ - yseq m‖ ≤ C * directionNorm H k p (w m - w₀ m) := hdiff_le (hw m) (hw₀ m)
      _ ≤ C * (directionNorm H k p (w m - sourceBanachVal H k p hadm v) +
               directionNorm H k p (w₀ m - sourceBanachVal H k p hadm v)) := mul_le_mul_of_nonneg_left htri hC.le
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left (by linarith) hC
      _ = ε / 2 := by field_simp [hC.ne']; ring
  exact (dist_triangle _ (yseq m) y).trans_lt (by linarith)

set_option maxHeartbeats 600000 in
/-- The bounded Sobolev extension `D∂̄ : W^{k,p} → W^{k-1,p}`. -/
def sobolevOp {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (H : Cover a) (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) :
    SourceBanach H k p hadm →L[ℝ] FormBanach H k p (admissible_isSobolevExponent hadm) :=
  let hp := admissible_isSobolevExponent hadm
  let f : SourceBanach H k p hadm → FormBanach H k p hp :=
    fun v => (exists_sobolevOp_limit M c H k p hadm v).choose
  have hf : ∀ v (w : ℕ → Directions a) (hw : ∀ m, SmoothDirection a (w m)),
      Tendsto (fun m => directionNorm H k p (w m - sourceBanachVal H k p hadm v)) atTop (𝓝 0) →
      Tendsto (fun m => toFormBanach H k hp (linearizedDbar c (w m))
        (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) H k hadm.2.1)) atTop (𝓝 (f v)) :=
    fun v => (exists_sobolevOp_limit M c H k p hadm v).choose_spec.1
  have hseq : ∀ v : SourceBanach H k p hadm, ∃ w : ℕ → Directions a, (∀ m, SmoothDirection a (w m)) ∧
      Tendsto (fun m => directionNorm H k p (w m - sourceBanachVal H k p hadm v)) atTop (𝓝 0) := fun v => by
    have h : ∀ m : ℕ, ∃ w, SmoothDirection a w ∧
        directionNorm H k p (w - sourceBanachVal H k p hadm v) < 1 / ((m : ℝ) + 1) := fun m =>
      smooth_dense_direction H k hadm (sourceBanachVal_mem H k p hadm v) (by positivity)
    choose w hw hlt using h
    exact ⟨w, hw, squeeze_zero (fun _ => by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (fun m => (hlt m).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩
  LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v => by
        obtain ⟨wu, hwu, hlu⟩ := hseq u
        obtain ⟨wv, hwv, hlv⟩ := hseq v
        have hsum_sm : ∀ m, SmoothDirection a (wu m + wv m) := fun m => smoothDirection_add H (hwu m) (hwv m)
        have hsum_lim : Tendsto (fun m => directionNorm H k p ((wu m + wv m) - sourceBanachVal H k p hadm (u + v))) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (fun m => ?_)
            (by simpa using hlu.add hlv)
          let du := sourceBanachMk H k p hadm (wu m) (smoothDirection_sobolev (hwu m) H k hadm.2.1) - u
          let dv := sourceBanachMk H k p hadm (wv m) (smoothDirection_sobolev (hwv m) H k hadm.2.1) - v
          have h1 : directionNorm H k p ((wu m + wv m) - sourceBanachVal H k p hadm (u + v)) = ‖du + dv‖ := by
            rw [norm_sourceBanach]; congr 1
            simp only [du, dv, map_add, map_sub]; show _ = (wu m - sourceBanachVal H k p hadm u) + (wv m - sourceBanachVal H k p hadm v)
            abel
          have h2 : directionNorm H k p (wu m - sourceBanachVal H k p hadm u) = ‖du‖ := by
            rw [norm_sourceBanach, map_sub]; rfl
          have h3 : directionNorm H k p (wv m - sourceBanachVal H k p hadm v) = ‖dv‖ := by
            rw [norm_sourceBanach, map_sub]; rfl
          rw [h1, h2, h3]; exact norm_add_le du dv
        have h1 := hf (u + v) (fun m => wu m + wv m) hsum_sm hsum_lim
        have h2 := (hf u wu hwu hlu).add (hf v wv hwv hlv)
        have heq : (fun m => toFormBanach H k hp (linearizedDbar c (wu m + wv m))
            (smoothForm_sobolev (linearizedDbar_smoothForm M c (hsum_sm m)) H k hadm.2.1)) =
            fun m => toFormBanach H k hp (linearizedDbar c (wu m))
              (smoothForm_sobolev (linearizedDbar_smoothForm M c (hwu m)) H k hadm.2.1) +
            toFormBanach H k hp (linearizedDbar c (wv m))
              (smoothForm_sobolev (linearizedDbar_smoothForm M c (hwv m)) H k hadm.2.1) := funext fun m => by
          have hadd := linearizedDbar_add M c (hwu m) (hwv m)
          have hsob_add : SobolevForm H k p (linearizedDbar c (wu m) + linearizedDbar c (wv m)) :=
            hadd ▸ smoothForm_sobolev (linearizedDbar_smoothForm M c (hsum_sm m)) H k hadm.2.1
          rw [← toFormBanach_add H k hp _ _ hsob_add]
          congr 1
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      map_smul' := fun r v => by
        obtain ⟨wv, hwv, hlv⟩ := hseq v
        have hsm : ∀ m, SmoothDirection a (r • wv m) := fun m => smoothDirection_smul H r (hwv m)
        have hlim : Tendsto (fun m => directionNorm H k p (r • wv m - sourceBanachVal H k p hadm (r • v))) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (fun m => ?_)
            (by simpa using hlv.const_mul |r|)
          let dv := sourceBanachMk H k p hadm (wv m) (smoothDirection_sobolev (hwv m) H k hadm.2.1) - v
          have h1 : directionNorm H k p (r • wv m - sourceBanachVal H k p hadm (r • v)) = ‖r • dv‖ := by
            rw [norm_sourceBanach]; congr 1
            simp only [dv, _root_.map_smul, map_sub]; show _ = r • (wv m - sourceBanachVal H k p hadm v); exact (smul_sub r _ _).symm
          have h2 : directionNorm H k p (wv m - sourceBanachVal H k p hadm v) = ‖dv‖ := by
            rw [norm_sourceBanach, map_sub]; rfl
          rw [h1, h2, norm_smul, Real.norm_eq_abs]
        have h1 := hf (r • v) (fun m => r • wv m) hsm hlim
        have h2 := (hf v wv hwv hlv).const_smul r
        have heq : (fun m => toFormBanach H k hp (linearizedDbar c (r • wv m))
            (smoothForm_sobolev (linearizedDbar_smoothForm M c (hsm m)) H k hadm.2.1)) =
            fun m => r • toFormBanach H k hp (linearizedDbar c (wv m))
              (smoothForm_sobolev (linearizedDbar_smoothForm M c (hwv m)) H k hadm.2.1) := funext fun m => by
          have hlin := linearizedDbar_smul M c r (hwv m)
          have hsob_r : SobolevForm H k p (r • linearizedDbar c (wv m)) :=
            hlin ▸ smoothForm_sobolev (linearizedDbar_smoothForm M c (hsm m)) H k hadm.2.1
          rw [← toFormBanach_smul H k hp r _ hsob_r]
          congr 1
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2 }
    (linearizedDbar_bound M c H k hadm.1 hadm.2.1).choose
    (fun v => by
      set C := (linearizedDbar_bound M c H k hadm.1 hadm.2.1).choose
      have hC := (linearizedDbar_bound M c H k hadm.1 hadm.2.1).choose_spec.1
      have hbd := (linearizedDbar_bound M c H k hadm.1 hadm.2.1).choose_spec.2
      obtain ⟨w, hw, hlim⟩ := hseq v
      have hconv := (hf v w hw hlim).norm
      have hbound_m : ∀ m, ‖toFormBanach H k hp (linearizedDbar c (w m))
          (smoothForm_sobolev (linearizedDbar_smoothForm M c (hw m)) H k hadm.2.1)‖ ≤
          C * (directionNorm H k p (w m - sourceBanachVal H k p hadm v) + ‖v‖) := fun m => by
        refine (norm_toFormBanach_le H k hp _ _).trans ((hbd (w m) (hw m)).trans (mul_le_mul_of_nonneg_left ?_ hC.le))
        let wm := sourceBanachMk H k p hadm (w m) (smoothDirection_sobolev (hw m) H k hadm.2.1)
        have h1 : directionNorm H k p (w m) = ‖wm‖ := (norm_sourceBanach H k p hadm wm).symm
        have h2 : directionNorm H k p (w m - sourceBanachVal H k p hadm v) = ‖wm - v‖ := by
          rw [norm_sourceBanach, map_sub]; rfl
        rw [h1, h2]
        calc ‖wm‖ = ‖(wm - v) + v‖ := by rw [sub_add_cancel]
          _ ≤ ‖wm - v‖ + ‖v‖ := norm_add_le _ _
      have hrhs : Tendsto (fun m => C * (directionNorm H k p (w m - sourceBanachVal H k p hadm v) + ‖v‖))
          atTop (𝓝 (C * ‖v‖)) := by simpa using (hlim.add tendsto_const_nhds).const_mul C
      exact le_of_tendsto_of_tendsto hconv hrhs (Eventually.of_forall hbound_m))

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
