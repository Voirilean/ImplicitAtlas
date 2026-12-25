import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Extend
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Mollify
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Closed

/-! Pardon, arXiv:1309.2370, C.4: the Sobolev bound for `y ↦ Φ (y 0, f y)` with a smooth `Φ`
and a continuous Sobolev map `f` whose graph stays in a compact set. -/

noncomputable section

open ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp

theorem compositionGeneralBound (n m k : ℕ) (hk : 4 ≤ k) (U V : Set PlaneCoord) (hU : IsOpen U)
    (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (W K : Set (ℝ × (Fin n → ℝ))) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    (Φ : ℝ × (Fin n → ℝ) → Fin m → ℝ) (hΦ : ContDiffOn ℝ ∞ Φ W)
    (R : ℝ≥0∞) (hR : R ≠ ⊤) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : PlaneCoord → Fin n → ℝ,
      ContinuousOn f U → (∀ y ∈ U, (y 0, f y) ∈ K) →
        (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R →
      (∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) j)) ∧
      (∑ j, chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j)) ≤ C := by
  obtain ⟨Φ', L, hΦ', hcs, hLip, heq⟩ := smoothCompactExtension n m W K hW hK hKW Φ hΦ
  have hcV : IsCompact (closure V) := hVU.1
  have hcVU : closure V ⊆ U := hVU.2
  obtain ⟨M, hM, hVM, hMU⟩ := exists_compact_between hcV hU hcVU
  set V0 := interior M with hV0def
  have hV0 : IsOpen V0 := isOpen_interior
  have hclV0 : closure V0 ⊆ M := closure_minimal interior_subset hM.isClosed
  have hV0U : IsChartRelCompact V0 U :=
    ⟨hM.of_isClosed_subset isClosed_closure hclV0, hclV0.trans hMU⟩
  have hVV0 : IsChartRelCompact V V0 := ⟨hcV, hVM⟩
  obtain ⟨C0, hC0, hbound⟩ :=
    smoothCompositionBound n m k hk V0 V hV0 hV hVV0 Φ' hΦ' hcs R hR
  refine ⟨∑ _j : Fin m, C0, ?_, fun f hf hfK hnorm => ?_⟩
  · exact ENNReal.sum_ne_top.2 fun _ _ => hC0
  obtain ⟨fs, hfs, hfsR, hfsL⟩ := compositionMollify n k U V0 hU hV0 hV0U R hR f hf hnorm
  have hVsubV0 : V ⊆ V0 := subset_closure.trans hVM
  have hVsubU : V ⊆ U := subset_closure.trans hcVU
  have hfin : volume V < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) hcV.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict V) := ⟨by simpa using hfin⟩
  have hfV : ContinuousOn f V := hf.mono hVsubU
  have h0 : Continuous (fun y : PlaneCoord => y 0) := by fun_prop
  have hgraph : ContinuousOn (fun y : PlaneCoord => (y 0, f y)) V := h0.continuousOn.prod hfV
  have key : ∀ j, IsChartSobolev V k 2 (fun y => Φ (y 0, f y) j) ∧
      chartSobolevENorm V k 2 (fun y => Φ (y 0, f y) j) ≤ C0 := by
    intro j
    have hcont : ContinuousOn (fun y => Φ (y 0, f y) j) V := by
      have h1 : ContinuousOn (fun y => Φ (y 0, f y)) V :=
        hΦ.continuousOn.comp hgraph fun y hy => hKW (hfK y (hVsubU hy))
      exact (continuous_apply j).comp_continuousOn h1
    have hmem : Memℒp (fun y => Φ (y 0, f y) j) 2 (volume.restrict V) := by
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun z => Φ z j)
        ((continuous_apply j).comp_continuousOn (hΦ.continuousOn.mono hKW))
      refine Memℒp.of_bound (hcont.aestronglyMeasurable hV.measurableSet) B ?_
      filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
      exact hB _ (hfK y (hVsubU hy))
    have happ : ∀ a, (∀ j, IsChartSobolev V k 2 (fun y => Φ' (y 0, fs a y) j)) ∧
        (∑ j, chartSobolevENorm V k 2 (fun y => Φ' (y 0, fs a y) j)) ≤ C0 :=
      fun a => hbound (fs a) (hfs a) (hfsR a)
    have hfsm : ∀ a i, AEStronglyMeasurable (fun y => fs a y i - f y i) (volume.restrict V) := by
      intro a i
      have h1 : Continuous (fun y => fs a y i) := (continuous_apply i).comp (hfs a).continuous
      have h2 : ContinuousOn (fun y => f y i) V := (continuous_apply i).comp_continuousOn hfV
      exact h1.aestronglyMeasurable.sub (h2.aestronglyMeasurable hV.measurableSet)
    have hle : ∀ a, eLpNorm (fun y => Φ' (y 0, fs a y) j - Φ (y 0, f y) j) 2
          (volume.restrict V) ≤ ENNReal.ofReal L *
          ∑ i, eLpNorm (fun y => fs a y i - f y i) 2 (volume.restrict V) := by
      intro a
      let g : PlaneCoord → ℝ := fun y => ∑ i, ‖fs a y i - f y i‖
      have hg0 : ∀ y, 0 ≤ g y := fun y => Finset.sum_nonneg fun _ _ => norm_nonneg _
      have h1 : eLpNorm (fun y => Φ' (y 0, fs a y) j - Φ (y 0, f y) j) 2 (volume.restrict V) ≤
          ENNReal.ofReal L * eLpNorm g 2 (volume.restrict V) := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 2
        filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
        rw [Real.norm_of_nonneg (hg0 y), ← heq _ (hfK y (hVsubU hy))]
        have h2 : ‖Φ' (y 0, fs a y) j - Φ' (y 0, f y) j‖ ≤
            ‖Φ' (y 0, fs a y) - Φ' (y 0, f y)‖ :=
          norm_le_pi_norm (Φ' (y 0, fs a y) - Φ' (y 0, f y)) j
        have h3 := hLip.norm_sub_le (y 0, fs a y) (y 0, f y)
        have h4 : ‖((y 0, fs a y) : ℝ × (Fin n → ℝ)) - (y 0, f y)‖ ≤ g y := by
          rw [Prod.norm_def]
          refine max_le (by simpa using hg0 y) ?_
          refine (pi_norm_le_iff_of_nonneg (hg0 y)).2 fun i => ?_
          exact Finset.single_le_sum (f := fun i => ‖fs a y i - f y i‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
        exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 L.coe_nonneg))
      refine h1.trans (mul_le_mul_left' ?_ _)
      have h5 : g = ∑ i, fun y => ‖fs a y i - f y i‖ := by
        funext y
        simp [g]
      rw [h5]
      refine (eLpNorm_sum_le (fun i _ => (hfsm a i).norm) (by norm_num)).trans
        (Finset.sum_le_sum fun i _ => le_of_eq ?_)
      exact eLpNorm_norm _
    have hlim : Tendsto (fun a => eLpNorm (fun y => Φ' (y 0, fs a y) j - Φ (y 0, f y) j) 2
        (volume.restrict V)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun a => ∑ i, eLpNorm (fun y => fs a y i - f y i) 2 (volume.restrict V))
          atTop (𝓝 0) := by
        have h2 : ∀ i, Tendsto (fun a => eLpNorm (fun y => fs a y i - f y i) 2
            (volume.restrict V)) atTop (𝓝 0) := fun i =>
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfsL i)
            (fun _ => zero_le _)
            (fun a => eLpNorm_mono_measure _ (Measure.restrict_mono hVsubV0 le_rfl))
        simpa using tendsto_finset_sum Finset.univ fun i _ => h2 i
      have h3 : Tendsto (fun a => ENNReal.ofReal L *
          ∑ i, eLpNorm (fun y => fs a y i - f y i) 2 (volume.restrict V)) atTop (𝓝 0) := by
        have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (L : ℝ)) h1
          (Or.inr ENNReal.ofReal_ne_top)
        rwa [mul_zero] at h4
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
        (fun _ => zero_le _) hle
    exact compositionWeakClosed V hV k C0 hC0 _ (fun a y => Φ' (y 0, fs a y) j) hmem
      (fun a => (happ a).1 j)
      (fun a => (Finset.single_le_sum (f := fun j => chartSobolevENorm V k 2
          (fun y => Φ' (y 0, fs a y) j)) (fun _ _ => zero_le _) (Finset.mem_univ j)).trans
        (happ a).2) hlim
  exact ⟨fun j => (key j).1, Finset.sum_le_sum fun j _ => (key j).2⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp

end
