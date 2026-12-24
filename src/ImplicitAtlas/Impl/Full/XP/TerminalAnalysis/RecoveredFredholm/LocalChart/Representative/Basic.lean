import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Morrey.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Compact.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.SmoothEstimate

/-!
# `C^ℓ` representatives of chart Sobolev functions

Pardon, arXiv:1309.2370v6, (B.1.7)/(B.1.8) and (C.1.10): if `2 < (k - ℓ) p`, every
`f ∈ W^{k,p}(U)` agrees almost everywhere with a `C^ℓ` function on `U`.

The mollifications of `f` at one sequence of radii are uniformly bounded in `C^{ℓ,α}` on every
member of an exhaustion of `U`, so a subsequence converges in `C^ℓ` there. The limit equals `f`
almost everywhere, hence the limits on different members agree pointwise on overlaps and glue;
no diagonal subsequence is needed.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified
  (mollifiedApproximants)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Morrey
  (smoothHolderEstimate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Compact
  (compactLimit)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate (smoothInteriorEstimate)

theorem representativeEmbedding : ImplicitAtlas.Full.EL.ChartRepresentativeEmbedding := by
  intro U hU k ℓ p hp hkℓ f hf
  obtain ⟨G, hG⟩ := hf
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  have hpt : p ≠ ∞ := hp.2.ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hfG : f =ᵐ[volume.restrict U] G (0, 0) := (hG _ h00).1
  have hloc : ∀ ab ∈ chartMultiIndices k, LocallyIntegrableOn (G ab) U volume := fun ab hab =>
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hG ab hab).2.locallyIntegrable hp.1.le)
  -- the exhaustion of `U`
  set V : ℕ → Set PlaneCoord := fun n =>
    ball 0 ((n : ℝ) + 1) \ cthickening (1 / ((n : ℝ) + 1)) Uᶜ with hVdef
  have hVo : ∀ n, IsOpen (V n) := fun n => isOpen_ball.sdiff isClosed_cthickening
  have hVmono : ∀ m n, m ≤ n → V m ⊆ V n := by
    intro m n hmn x hx
    have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    exact ⟨ball_subset_ball h1 hx.1, fun h =>
      hx.2 (cthickening_mono (one_div_le_one_div_of_le (by positivity) h1) _ h)⟩
  have hVsub : ∀ n, closure (V n) ⊆
      closedBall 0 ((n : ℝ) + 1) ∩ (thickening (1 / ((n : ℝ) + 1)) Uᶜ)ᶜ := by
    intro n
    refine closure_minimal (fun x hx => ?_) (isClosed_ball.inter isOpen_thickening.isClosed_compl)
    exact ⟨ball_subset_closedBall hx.1, fun h => hx.2 (thickening_subset_cthickening _ _ h)⟩
  have hVc : ∀ n, IsCompact (closure (V n)) := fun n =>
    (isCompact_closedBall (0 : PlaneCoord) ((n : ℝ) + 1)).of_isClosed_subset isClosed_closure
      ((hVsub n).trans inter_subset_left)
  have hVU : ∀ n, closure (V n) ⊆ U := by
    intro n x hx
    by_contra h
    exact (hVsub n hx).2 (self_subset_thickening (by positivity) _ h)
  have hcover : U = ⋃ n, V n := by
    refine Subset.antisymm (fun x hx => ?_)
      (iUnion_subset fun n => subset_closure.trans (hVU n))
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨N₁, h1⟩ := exists_nat_one_div_lt hr
    obtain ⟨N₂, h2⟩ := exists_nat_gt ‖x‖
    set n := max N₁ N₂
    have h3 : 1 / ((n : ℝ) + 1) < r := by
      refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) h1
      exact_mod_cast Nat.succ_le_succ (le_max_left N₁ N₂)
    have h4 : ‖x‖ < (n : ℝ) + 1 := by
      have : (N₂ : ℝ) ≤ n := by exact_mod_cast le_max_right N₁ N₂
      linarith
    refine mem_iUnion.2 ⟨n, mem_ball_zero_iff.2 h4, fun h => ?_⟩
    obtain ⟨z, hz, hd⟩ := mem_thickening_iff.1 (cthickening_subset_thickening' hr h3 Uᶜ h)
    exact hz (hrU (by rw [mem_ball, dist_comm]; exact hd))
  -- intermediate open sets
  have hmid : ∀ n, ∃ W : Set PlaneCoord, IsOpen W ∧ IsChartRelCompact (V n) W ∧
      IsChartRelCompact W U := by
    intro n
    obtain ⟨δ, hδ, hsub⟩ := (hVc n).exists_cthickening_subset_open hU (hVU n)
    refine ⟨thickening (δ / 2) (closure (V n)), isOpen_thickening,
      ⟨hVc n, self_subset_thickening (half_pos hδ) _⟩, ?_, ?_⟩
    · exact ((hVc n).cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure
        (closure_thickening_subset_cthickening _ _)
    · exact (closure_thickening_subset_cthickening _ _).trans
        ((cthickening_mono (half_le_self hδ.le) _).trans hsub)
  choose W hWo hVW hWU using hmid
  -- one sequence of mollifications serving all members of the exhaustion
  choose e₀ he₀ hmol using fun n =>
    mollifiedApproximants U (W n) hU (hWo n) (hWU n) k p hp f G hG
  set ε : ℕ → ℝ := fun m =>
    min ((Finset.range (m + 1)).inf' ⟨0, Finset.mem_range.2 m.succ_pos⟩ e₀ / 2)
      (1 / ((m : ℝ) + 1)) with hεdef
  have hεpos : ∀ m, 0 < ε m := fun m =>
    lt_min (half_pos ((Finset.lt_inf'_iff _).2 fun i _ => he₀ i)) (by positivity)
  have hεlt : ∀ n m, n ≤ m → ε m ∈ Set.Ioo 0 (e₀ n) := fun n m h =>
    ⟨hεpos m, lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt
      (div_le_div_of_nonneg_right
        (Finset.inf'_le e₀ (Finset.mem_range.2 (Nat.lt_succ_of_le h))) zero_le_two)
      (half_lt_self (he₀ n)))⟩
  have hε0 : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun m => (hεpos m).le) (fun m => min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hεpos⟩
  have hmolG : ∀ m, mollify U (ε m) f = mollify U (ε m) (G (0, 0)) := by
    intro m
    funext x
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (goodSet_subset (U := U) (hεpos m)) le_rfl)
      hfG] with y hy
    rw [hy]
  have key : ∀ (μ : Measure PlaneCoord) (g : PlaneCoord → ℝ),
      ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ p.toReal ∂μ = eLpNorm g p μ ^ p.toReal := by
    intro μ g
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hpr.ne', ENNReal.rpow_one]
    rfl
  have hfin : chartJetNormPow U k p G ≠ ⊤ := by
    unfold chartJetNormPow
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    rw [key]
    exact ENNReal.rpow_lt_top_of_nonneg hpr.le (hG ab hab).2.eLpNorm_lt_top.ne
  set K : ℝ := (chartJetNormPow U k p G ^ (1 / p.toReal)).toReal with hKdef
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  -- the limit on each member of the exhaustion
  have hlim : ∀ n, ∃ F : PlaneCoord → ℝ, ContDiffOn ℝ ℓ F (V n) ∧
      F =ᵐ[volume.restrict (V n)] G (0, 0) := by
    intro n
    set u : ℕ → PlaneCoord → ℝ := fun m => mollify U (ε (m + n)) f with hudef
    have hidx : ∀ m, ε (m + n) ∈ Set.Ioo 0 (e₀ n) := fun m =>
      hεlt n (m + n) (Nat.le_add_left n m)
    have hsm : ∀ m j : ℕ, ContDiff ℝ j (u m) := fun m => (hmol n _ (hidx m)).1
    have hmem : ∀ m, ∀ ab ∈ chartMultiIndices k,
        Memℒp (chartWordDeriv (chartDirectionWord ab) (u m)) p (volume.restrict (W n)) := by
      intro m ab hab
      obtain ⟨-, hword, hLp, -⟩ := hmol n _ (hidx m)
      refine ⟨?_, (hLp ab hab).trans_lt (hG ab hab).2.eLpNorm_lt_top⟩
      have hc : Continuous (mollify U (ε (m + n)) (G ab)) :=
        (mollify_contDiff U hU _ (hεpos _) _ (hloc ab hab) 0).continuous
      exact hc.aestronglyMeasurable.congr
        (ae_restrict_of_forall_mem (hWo n).measurableSet fun x hx => (hword ab hab x hx).symm)
    have hjet : ∀ m, (chartJetNormPow (W n) k p
        (fun ab => chartWordDeriv (chartDirectionWord ab) (u m)) ^ (1 / p.toReal)).toReal ≤ K :=
      fun m => ENNReal.toReal_mono
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin).ne
        (ENNReal.rpow_le_rpow (hmol n _ (hidx m)).2.2.2 (by positivity))
    obtain ⟨C₁, hC₁, h1⟩ :=
      smoothInteriorEstimate (W n) (V n) (hWo n) (hVo n) (hVW n) k ℓ p hp hkℓ
    obtain ⟨C₂, α, hC₂, hα, -, h2⟩ :=
      smoothHolderEstimate (W n) (V n) (hWo n) (hVo n) (hVW n) k ℓ p hp hkℓ
    set C : ℝ := C₁ * K + C₂ * K with hCdef
    have hbound : ∀ m : ℕ, ∀ j : ℕ, j ≤ ℓ → ∀ x ∈ closure (V n),
        ‖iteratedFDeriv ℝ j (u m) x‖ ≤ C := by
      intro m j hj x hx
      have h := h1 (u m) (fun a => (hsm m a).contDiffOn) (hmem m) x hx j hj
      refine h.trans ((mul_le_mul_of_nonneg_left (hjet m) hC₁.le).trans ?_)
      exact le_add_of_nonneg_right (mul_nonneg hC₂.le hK)
    have hholder : ∀ m : ℕ, ∀ j : ℕ, j ≤ ℓ → ∀ x ∈ closure (V n), ∀ y ∈ closure (V n),
        ‖iteratedFDeriv ℝ j (u m) x - iteratedFDeriv ℝ j (u m) y‖ ≤ C * ‖x - y‖ ^ α := by
      intro m j hj x hx y hy
      have h := h2 (u m) (fun a => (hsm m a).contDiffOn) (hmem m) x hx y hy j hj
      have hn : 0 ≤ ‖x - y‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
      refine h.trans ((mul_le_mul_of_nonneg_left (hjet m) (mul_nonneg hC₂.le hn)).trans ?_)
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hC₁.le hK)) hn
    obtain ⟨φ, hφ, F, hF, hconv⟩ :=
      compactLimit (V n) ℓ (hVo n) (hVc n) u hsm C α hα hbound hholder
    refine ⟨F, hF, ?_⟩
    have hsubU : V n ⊆ U := subset_closure.trans (hVU n)
    have hgmem := (hG (0, 0) h00).2
    have hpoint : ∀ x ∈ V n, Tendsto (fun m => u (φ m) x) atTop (𝓝 (F x)) := by
      intro x hx
      have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => PlaneCoord) ℝ
        0).continuous.tendsto _).comp ((hconv 0 (Nat.zero_le _)).tendsto_at hx)
      simpa [Function.comp_def, iteratedFDeriv_zero_apply] using h
    have hLpU : Tendsto (fun m => eLpNorm (fun x => mollify U (ε (φ m + n)) (G (0, 0)) x
        - G (0, 0) x) p (volume.restrict U)) atTop (𝓝 0) := by
      have hidx' : Tendsto (fun m => φ m + n) atTop atTop :=
        tendsto_atTop_mono (fun m => (hφ.id_le m).trans (Nat.le_add_right _ _)) tendsto_id
      exact (mollify_tendsto_eLpNorm U hU p hp (G (0, 0)) hgmem).comp (hε0.comp hidx')
    have hLpV : Tendsto (fun m => eLpNorm (u (φ m) - G (0, 0)) p (volume.restrict (V n)))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLpU
        (fun _ => zero_le _) fun m => ?_
      have e : u (φ m) - G (0, 0) =
          fun x => mollify U (ε (φ m + n)) (G (0, 0)) x - G (0, 0) x := by
        rw [hudef]
        dsimp only
        rw [hmolG]
        rfl
      change eLpNorm (u (φ m) - G (0, 0)) p (volume.restrict (V n)) ≤ _
      rw [e]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hsubU le_rfl)
    have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (μ := volume.restrict (V n)) hp0
      (fun m => ((hsm (φ m) 0).continuous).aestronglyMeasurable)
      (hgmem.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsubU le_rfl)) hLpV
    obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
    filter_upwards [hae, ae_restrict_mem (hVo n).measurableSet] with x hx hxV
    exact tendsto_nhds_unique ((hpoint x hxV).comp hns.tendsto_atTop) hx
  choose Fn hFn hae using hlim
  -- gluing
  set F : PlaneCoord → ℝ := fun x => if h : ∃ n, x ∈ V n then Fn (Nat.find h) x else 0
    with hFdef
  have hglue : ∀ n, EqOn F (Fn n) (V n) := by
    intro n x hx
    have h : ∃ n, x ∈ V n := ⟨n, hx⟩
    have hsub : V (Nat.find h) ⊆ V n := hVmono _ _ (Nat.find_min' h hx)
    have heq : Fn (Nat.find h) =ᵐ[volume.restrict (V (Nat.find h))] Fn n :=
      (hae _).trans (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub (hae n)))
    have h' := Measure.eqOn_open_of_ae_eq heq (hVo _) (hFn _).continuousOn
      ((hFn n).continuousOn.mono hsub)
    change (if h : ∃ n, x ∈ V n then Fn (Nat.find h) x else 0) = Fn n x
    rw [dif_pos h]
    exact h' (Nat.find_spec h)
  refine ⟨F, fun x hx => ?_, ?_⟩
  · rw [hcover] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    have hc : ContDiffAt ℝ ℓ (Fn n) x := (hFn n).contDiffAt ((hVo n).mem_nhds hn)
    exact (hc.congr_of_eventuallyEq
      ((hglue n).eventuallyEq_of_mem ((hVo n).mem_nhds hn))).contDiffWithinAt
  · have h : ∀ n, f =ᵐ[volume.restrict (V n)] F := by
      intro n
      have h1 : f =ᵐ[volume.restrict (V n)] G (0, 0) :=
        ae_restrict_of_ae_restrict_of_subset (subset_closure.trans (hVU n)) hfG
      refine h1.trans ((hae n).symm.trans ?_)
      exact ae_restrict_of_forall_mem (hVo n).measurableSet fun x hx => (hglue n hx).symm
    have hu : f =ᵐ[volume.restrict (⋃ n, V n)] F := (ae_restrict_iUnion_iff _ _).2 h
    rwa [← hcover] at hu

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
