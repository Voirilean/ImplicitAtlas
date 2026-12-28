import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Main

/-! Sums of integrals over families of sets with bounded overlap. -/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal

theorem biUnion_lintegral_le {ι : Type*} (s : Finset ι) (S : ι → Set PlaneCoord)
    (f : PlaneCoord → ℝ≥0∞) :
    ∫⁻ y in ⋃ i ∈ s, S i, f y ≤ ∑ i ∈ s, ∫⁻ y in S i, f y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
      exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

theorem sum_lintegral_le_mul (s : Finset ℕ) (B : ℕ → Set PlaneCoord) (E : Set PlaneCoord) (M : ℕ)
    (hB : ∀ i, MeasurableSet (B i)) (hE : MeasurableSet E) (hsub : ∀ i, B i ⊆ E)
    (hmult : ∀ y : PlaneCoord, ∀ t : Finset ℕ, (∀ i ∈ t, y ∈ B i) → t.card ≤ M)
    (g : PlaneCoord → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ y in B i, g y ≤ M * ∫⁻ y in E, g y := by
  classical
  have h : ∑ i ∈ s, volume.restrict (B i) ≤ (M:ℝ≥0∞) • volume.restrict E := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.finset_sum_apply, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    simp only [Measure.restrict_apply hA]
    have e : ∀ i, volume (A ∩ B i) = ∫⁻ y, (A ∩ B i).indicator 1 y := fun i =>
      (lintegral_indicator_one (hA.inter (hB i))).symm
    simp only [e]
    have hm : ∀ i ∈ s, Measurable ((A ∩ B i).indicator (1 : PlaneCoord → ℝ≥0∞)) := fun i _ =>
      measurable_one.indicator (hA.inter (hB i))
    rw [← lintegral_finset_sum s hm, ← lintegral_indicator_one (hA.inter hE),
      ← lintegral_const_mul _ (measurable_one.indicator (hA.inter hE))]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ A
    · have h1 : ∑ i ∈ s, (A ∩ B i).indicator (1 : PlaneCoord → ℝ≥0∞) y =
          ((s.filter fun i => y ∈ B i).card : ℝ≥0∞) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : y ∈ B i
        · rw [indicator_of_mem (mem_inter hy hi), if_pos hi]
          simp
        · rw [indicator_of_not_mem (fun h => hi h.2), if_neg hi]
      rw [h1]
      rcases (s.filter fun i => y ∈ B i).eq_empty_or_nonempty with ht | ⟨i, hi⟩
      · rw [ht]
        simp
      · have hyE : y ∈ E := hsub i (Finset.mem_filter.1 hi).2
        rw [indicator_of_mem (mem_inter hy hyE), Pi.one_apply, mul_one]
        exact_mod_cast hmult y _ (fun j hj => (Finset.mem_filter.1 hj).2)
    · have h0 : ∑ i ∈ s, (A ∩ B i).indicator (1 : PlaneCoord → ℝ≥0∞) y = 0 :=
        Finset.sum_eq_zero fun i _ => indicator_of_not_mem (fun h => hy h.1) _
      rw [h0]
      exact zero_le _
  have h2 := lintegral_mono' h (le_refl g)
  rwa [lintegral_finset_sum_measure, lintegral_smul_measure] at h2

/-- The bands of height two starting at an arithmetic progression have bounded overlap. -/
theorem band_tsum_le (S st c : ℝ) (hst : 0 < st) (hc : c ≤ S) (g : PlaneCoord → ℝ≥0∞) :
    ∑' n : ℕ, ∫⁻ y in Tube.band (S + n * st) (S + n * st + 2), g y ≤
      ((⌈2 / st⌉₊ + 1 : ℕ) : ℝ≥0∞) * ∫⁻ y in endPeriod c, g y := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  have hE : MeasurableSet (endPeriod c : Set PlaneCoord) := by
    have c0 : Continuous fun y : PlaneCoord => y 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have c1 : Continuous fun y : PlaneCoord => y 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (measurableSet_le measurable_const c0.measurable).inter
      ((measurableSet_lt c0.measurable measurable_const).inter
        (measurableSet_le measurable_const c1.measurable))
  refine sum_lintegral_le_mul _ _ _ _ (fun n => Tube.band_meas _ _) hE (fun n y hy => ?_)
    (fun y t ht => ?_) g
  · have h0 : 0 ≤ (n:ℝ) * st := mul_nonneg (Nat.cast_nonneg n) hst.le
    refine ⟨hy.1, hy.2.1, ?_⟩
    linarith [hy.2.2.1]
  · rcases t.eq_empty_or_nonempty with h | h
    · simp [h]
    · have hsub : t ⊆ Finset.Ico (t.min' h) (t.min' h + (⌈2 / st⌉₊ + 1)) := by
        intro n hn
        have h1 := t.min'_le n hn
        refine Finset.mem_Ico.2 ⟨h1, ?_⟩
        have a1 := (ht n hn).2.2.1
        have a2 := (ht _ (t.min'_mem h)).2.2.2
        have h2 : ((n:ℝ) - (t.min' h : ℕ)) * st < 2 := by
          rw [sub_mul]
          linarith
        have h3 : (n:ℝ) - (t.min' h : ℕ) < 2 / st := (lt_div_iff₀ hst).2 h2
        have h4 : (n:ℝ) < ((t.min' h + ⌈2 / st⌉₊ : ℕ) : ℝ) := by
          rw [Nat.cast_add]
          linarith [Nat.le_ceil (2 / st)]
        have h5 : n < t.min' h + ⌈2 / st⌉₊ := by exact_mod_cast h4
        omega
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.card_Ico]
      omega

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
