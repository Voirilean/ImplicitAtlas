import ImplicitAtlas.Impl.Full.GW.CokernelComparison.EllipticCover

/-!
# Global `W^{k, p}` elliptic a priori estimate and relatively compact cover reduction

Glues `holo_local_wkp_smooth` over any relatively compact open subset `V' ⋐ M.H.core ic`,
proves a general `W^{m, p}` reduction from `H.core i` to finitely many relatively compact
sub-cores `V' l ⋐ H.core (ic l)`, and derives the global `W^{k, p}` elliptic a priori estimate
for `sobolevOp M c M.H k p hadm`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- Global `W^{k, p}` elliptic a priori estimate on `SourceBanach M.H k p hadm`. -/
theorem elliptic_apriori_model {k₀ : ℕ} {p₀ : ℝ} (M : Model a k₀ p₀) (c : Coordinates M)
    (k : ℕ) (p : ℝ) (hadm : AdmissibleExponents k p) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SourceBanach M.H k p hadm,
      ‖v‖ ≤ C * (M.H.norm (k - 1) p (M.H.source (sourceBanachVal M.H k p hadm v)) +
        ‖sobolevOp M c M.H k p hadm v‖) := by
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp : IsSobolevExponent p' := admissible_isSobolevExponent hadm
  have hchart : ∀ i : Fin M.H.count, ∃ C_i : ℝ, 0 < C_i ∧ ∀ w : Directions a, SmoothDirection a w →
      chartSobolevNormVec (M.H.core i) k p' (fun x j => M.H.source w i j x) ≤
        C_i * (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w)) := by
    intro i
    obtain ⟨κ, hκ, C_cov, ic, V', hCcov, hV', hred⟩ := cover_relCompact_reduction M.H i k hadm.2.1
    letI : Fintype κ := hκ
    choose C_l hCl hbd_l using fun l : κ =>
      local_relCompact_wkp_smooth M c k hadm.1 hadm.2.1 (ic l) (hV' l).1 (hV' l).2
    refine ⟨C_cov * (∑ l : κ, C_l l) + 1,
      add_pos_of_nonneg_of_pos (mul_nonneg hCcov.le (Finset.sum_nonneg fun l _ => (hCl l).le)) zero_lt_one,
      fun w hw => ?_⟩
    have hsum : ∑ l : κ, chartSobolevNormVec (V' l) k p' (fun x j => M.H.source w (ic l) j x) ≤
        (∑ l : κ, C_l l) * (M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w)) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun l _ => hbd_l l w hw
    have h1 := (hred w fun i' j => (smoothDirection_sobolev hw M.H k hadm.2.1 i' j).1).trans
      (mul_le_mul_of_nonneg_left hsum hCcov.le)
    have hnn : 0 ≤ M.H.norm (k - 1) p (M.H.source w) + formNorm M.H k p (linearizedDbar c w) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (by unfold formNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    nlinarith
  choose C_i hCi hbd_i using hchart
  let C_sm : ℝ := (∑ i : Fin M.H.count, C_i i) + 1
  have hCsm : 0 < C_sm := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hCi i).le) zero_lt_one
  let C_tot : ℝ := C_sm * (2 * M.H.count * M.H.dim + 1)
  have hCtot : 0 < C_tot := by positivity
  refine ⟨C_tot, hCtot, fun v => ?_⟩
  have happrox : ∀ m : ℕ, ∃ w : Directions a, SmoothDirection a w ∧
      directionNorm M.H k p (w - sourceBanachVal M.H k p hadm v) < 1 / ((m : ℝ) + 1) := fun m =>
    smooth_dense_direction M.H k hadm (sourceBanachVal_mem M.H k p hadm v) (by positivity)
  choose w hw hlt using happrox
  have hdir_lim : Tendsto (fun m => directionNorm M.H k p (w m - sourceBanachVal M.H k p hadm v)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (fun m => (hlt m).le) tendsto_one_div_add_atTop_nhds_zero_nat
  let wm : ℕ → SourceBanach M.H k p hadm := fun m =>
    sourceBanachMk M.H k p hadm (w m) (smoothDirection_sobolev (hw m) M.H k hadm.2.1)
  have hwm_lim : Tendsto wm atTop (𝓝 v) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hdir_lim.congr fun m => ?_
    rw [norm_sourceBanach, map_sub]; rfl
  have hop_lim : Tendsto (fun m => ‖sobolevOp M c M.H k p hadm (wm m)‖) atTop
      (𝓝 ‖sobolevOp M c M.H k p hadm v‖) :=
    ((sobolevOp M c M.H k p hadm).continuous.tendsto v |>.comp hwm_lim).norm
  have hlow_lim : Tendsto (fun m => M.H.norm (k - 1) p (M.H.source (w m))) atTop
      (𝓝 (M.H.norm (k - 1) p (M.H.source (sourceBanachVal M.H k p hadm v)))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hdir_lim) ε hε
    refine ⟨N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have hdiff_le : |M.H.norm (k - 1) p (M.H.source (w m)) -
        M.H.norm (k - 1) p (M.H.source (sourceBanachVal M.H k p hadm v))| ≤
        directionNorm M.H k p (w m - sourceBanachVal M.H k p hadm v) := by
      have htri : ∀ u₁ u₂ : Directions a, SobolevDirection M.H k p u₁ → SobolevDirection M.H k p u₂ →
          M.H.norm (k - 1) p (M.H.source u₁) - M.H.norm (k - 1) p (M.H.source u₂) ≤
            directionNorm M.H k p (u₁ - u₂) := fun u₁ u₂ h₁ h₂ => by
        have h1 : M.H.norm (k - 1) p (M.H.source u₁) ≤
            M.H.norm (k - 1) p (M.H.source (u₁ - u₂)) + M.H.norm (k - 1) p (M.H.source u₂) := by
          unfold Cover.norm; simp only [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have heq : M.H.source u₁ i j = fun y => M.H.source (u₁ - u₂) i j y + M.H.source u₂ i j y := funext fun y => by
            rw [source_sub]; ring
          rw [heq]
          exact chartNorm_add_le (M.H.core i) (M.H.isOpen i) (k - 1) p' hp _ _
            (chartSobolevNorm_le_of_order_le (M.H.isOpen i) (Nat.sub_le k 1) hp (sobolevDirection_sub M.H k hadm.2.1 h₁ h₂ i j).1).1
            (chartSobolevNorm_le_of_order_le (M.H.isOpen i) (Nat.sub_le k 1) hp (h₂ i j).1).1
        have h2 : M.H.norm (k - 1) p (M.H.source (u₁ - u₂)) ≤ directionNorm M.H k p (u₁ - u₂) := by
          unfold directionNorm Cover.norm
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (chartSobolevNorm_le_of_order_le (M.H.isOpen i) (Nat.sub_le k 1) hp
              (sobolevDirection_sub M.H k hadm.2.1 h₁ h₂ i j).1).2
        linarith
      have hsymm : directionNorm M.H k p (sourceBanachVal M.H k p hadm v - w m) =
          directionNorm M.H k p (w m - sourceBanachVal M.H k p hadm v) := by
        have h1 : directionNorm M.H k p (sourceBanachVal M.H k p hadm v - w m) = ‖v - wm m‖ := by
          rw [norm_sourceBanach, map_sub]; rfl
        have h2 : directionNorm M.H k p (w m - sourceBanachVal M.H k p hadm v) = ‖wm m - v‖ := by
          rw [norm_sourceBanach, map_sub]; rfl
        rw [h1, h2, norm_sub_rev]
      rw [abs_le]
      exact ⟨by linarith [htri _ _ (sourceBanachVal_mem M.H k p hadm v) (smoothDirection_sobolev (hw m) M.H k hadm.2.1), hsymm],
             htri _ _ (smoothDirection_sobolev (hw m) M.H k hadm.2.1) (sourceBanachVal_mem M.H k p hadm v)⟩
    have hlt' := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold directionNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)] at hlt'
    exact hdiff_le.trans_lt hlt'
  have hbound_m : ∀ m, ‖wm m‖ ≤ C_tot * (M.H.norm (k - 1) p (M.H.source (w m)) + ‖sobolevOp M c M.H k p hadm (wm m)‖) := by
    intro m
    rw [norm_sourceBanach]
    have hsum_i : directionNorm M.H k p (w m) ≤
        C_sm * (M.H.norm (k - 1) p (M.H.source (w m)) + formNorm M.H k p (linearizedDbar c (w m))) := by
      have h1 : directionNorm M.H k p (w m) ≤
          (∑ i : Fin M.H.count, C_i i) * (M.H.norm (k - 1) p (M.H.source (w m)) + formNorm M.H k p (linearizedDbar c (w m))) := by
        rw [Finset.sum_mul]; unfold directionNorm Cover.norm
        exact Finset.sum_le_sum fun i _ => hbd_i i (w m) (hw m)
      have hnn : 0 ≤ M.H.norm (k - 1) p (M.H.source (w m)) + formNorm M.H k p (linearizedDbar c (w m)) :=
        add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (by unfold formNorm Cover.norm; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      dsimp only [C_sm]; nlinarith
    have hfn : formNorm M.H k p (linearizedDbar c (w m)) ≤
        (2 * M.H.count * M.H.dim : ℝ) * ‖sobolevOp M c M.H k p hadm (wm m)‖ := by
      have hsm := sobolevOp_smooth M c M.H k p hadm (hw m)
      rw [hsm]
      exact formNorm_le_norm_toFormBanach M.H k hp _ _
    have hN_nn : 0 ≤ M.H.norm (k - 1) p (M.H.source (w m)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hO_nn : 0 ≤ ‖sobolevOp M c M.H k p hadm (wm m)‖ := norm_nonneg _
    have hM_nn : (0 : ℝ) ≤ 2 * M.H.count * M.H.dim := by positivity
    change directionNorm M.H k p (w m) ≤ _
    dsimp only [C_tot]
    nlinarith [mul_nonneg hCsm.le (mul_nonneg hM_nn hN_nn), mul_nonneg hCsm.le hO_nn]
  exact le_of_tendsto_of_tendsto hwm_lim.norm ((hlow_lim.add hop_lim).const_mul C_tot) (Eventually.of_forall hbound_m)

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
