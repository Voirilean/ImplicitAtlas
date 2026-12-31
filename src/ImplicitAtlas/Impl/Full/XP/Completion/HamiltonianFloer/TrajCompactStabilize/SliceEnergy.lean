import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize.EuclideanStokes

/-!
# Slice Energy Decay Sequences

Given a continuous nonnegative energy density `e : ℝ → ℝ → ℝ` with finite total `lintegral` on
`[0, 2π) × ℝ`, extracts sequences `a k → -∞` and `b k → +∞` along which the slice integral
`∫ t in 0..2π, e t s` tends to `0`.
-/

noncomputable section

open scoped Topology ENNReal NNReal
open Filter Set MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize

/-- Finite total energy on `[0, 2π) × ℝ` yields sequences `a_k → -∞` and `b_k → +∞` whose slice
energies `∫ t in 0..2π, e(t, s)` tend to `0`. -/
lemma exists_seq_energy_tendsto_zero {e : ℝ → ℝ → ℝ}
    (he_cont : Continuous (Function.uncurry e))
    (he_nn : ∀ t s, 0 ≤ e t s)
    (hfin : (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ),
      ENNReal.ofReal (e q.1 q.2)) < ⊤) :
    (∃ a : ℕ → ℝ, Tendsto a atTop atBot ∧
      Tendsto (fun k => ∫ t in (0 : ℝ)..(2 * Real.pi), e t (a k)) atTop (𝓝 0)) ∧
    (∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧
      Tendsto (fun k => ∫ t in (0 : ℝ)..(2 * Real.pi), e t (b k)) atTop (𝓝 0)) := by
  let Eslice : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..(2 * Real.pi), e t s
  have hE_nn : ∀ s, 0 ≤ Eslice s := fun s =>
    intervalIntegral.integral_nonneg (by positivity) (fun t _ => he_nn t s)
  have hE_cont : Continuous Eslice := by
    rw [continuous_iff_continuousOn_univ]
    exact continuousOn_intervalIntegral
      ((he_cont.comp (continuous_snd.prod_mk continuous_fst)).continuousOn)
  have hstrip_le : ∀ a b : ℝ, a ≤ b →
      ENNReal.ofReal (∫ s in a..b, Eslice s) ≤
        ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ),
          ENNReal.ofReal (e q.1 q.2) := by
    intro a b hab
    have hmeas : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (e q.1 q.2)) :=
      ENNReal.measurable_ofReal.comp he_cont.measurable
    have hint_s : IntegrableOn Eslice (Set.Ioc a b) volume :=
      (hE_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hofReal : ENNReal.ofReal (∫ s in a..b, Eslice s) =
        ∫⁻ s in Set.Ioc a b, ENNReal.ofReal (Eslice s) := by
      rw [intervalIntegral.integral_of_le hab,
          ← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun s => hE_nn s)]
    rw [hofReal]
    have hinner : ∀ s : ℝ, ENNReal.ofReal (Eslice s) =
        ∫⁻ t in Set.Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (e t s) := by
      intro s
      have hint_t : IntegrableOn (fun t => e t s) (Set.Ico (0 : ℝ) (2 * Real.pi)) volume :=
        ((he_cont.comp (continuous_id.prod_mk continuous_const)).continuousOn.integrableOn_Icc).mono_set
          Set.Ico_subset_Icc_self
      rw [show Eslice s = ∫ t in Set.Ico (0 : ℝ) (2 * Real.pi), e t s by
            dsimp only [Eslice]
            rw [intervalIntegral.integral_of_le (by positivity),
                MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc],
          ← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun t => he_nn t s)]
    simp_rw [hinner]
    have hton : (∫⁻ s in Set.Ioc a b, ∫⁻ t in Set.Ico (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (e t s)) =
        ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc a b, ENNReal.ofReal (e q.1 q.2) := by
      have h := MeasureTheory.lintegral_prod_symm (μ := volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi)))
        (ν := volume.restrict (Set.Ioc a b)) (f := fun q : ℝ × ℝ => ENNReal.ofReal (e q.1 q.2))
        hmeas.aemeasurable
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
      exact h.symm
    rw [hton]
    exact MeasureTheory.lintegral_mono_set (Set.prod_mono Set.Subset.rfl (Set.subset_univ _))
  have hpos : ∀ k : ℕ, ∃ s : ℝ, (k : ℝ) ≤ s ∧ Eslice s < 1 / ((k : ℝ) + 1) := by
    intro k
    by_contra hall
    push_neg at hall
    let Mval : ℝ := (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ),
      ENNReal.ofReal (e q.1 q.2)).toReal
    let L : ℝ := (Mval + 1) * ((k : ℝ) + 1)
    have hL : 0 < L := by positivity
    have hlow : (Mval + 1) ≤ ∫ s in (k : ℝ)..((k : ℝ) + L), Eslice s := by
      have h1 : (∫ s in (k : ℝ)..((k : ℝ) + L), (1 / ((k : ℝ) + 1) : ℝ)) ≤
          ∫ s in (k : ℝ)..((k : ℝ) + L), Eslice s := by
        refine intervalIntegral.integral_mono_on (by linarith only [hL])
          intervalIntegrable_const hE_cont.continuousOn.intervalIntegrable (fun s hs => hall s hs.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hcalc : ((k : ℝ) + L - (k : ℝ)) * (1 / ((k : ℝ) + 1)) = Mval + 1 := by
        dsimp only [L]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
      linarith only [h1, hcalc]
    have hle := hstrip_le (k : ℝ) ((k : ℝ) + L) (by linarith only [hL])
    have htoReal := ENNReal.toReal_mono hfin.ne hle
    rw [ENNReal.toReal_ofReal (by linarith only [hlow, ENNReal.toReal_nonneg (a := ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ), ENNReal.ofReal (e q.1 q.2))])] at htoReal
    linarith only [hlow, htoReal]
  have hneg : ∀ k : ℕ, ∃ s : ℝ, s ≤ -(k : ℝ) ∧ Eslice s < 1 / ((k : ℝ) + 1) := by
    intro k
    by_contra hall
    push_neg at hall
    let Mval : ℝ := (∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ),
      ENNReal.ofReal (e q.1 q.2)).toReal
    let L : ℝ := (Mval + 1) * ((k : ℝ) + 1)
    have hL : 0 < L := by positivity
    have hlow : (Mval + 1) ≤ ∫ s in (-(k : ℝ) - L)..(-(k : ℝ)), Eslice s := by
      have h1 : (∫ s in (-(k : ℝ) - L)..(-(k : ℝ)), (1 / ((k : ℝ) + 1) : ℝ)) ≤
          ∫ s in (-(k : ℝ) - L)..(-(k : ℝ)), Eslice s := by
        refine intervalIntegral.integral_mono_on (by linarith only [hL])
          intervalIntegrable_const hE_cont.continuousOn.intervalIntegrable (fun s hs => hall s hs.2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hcalc : (-(k : ℝ) - (-(k : ℝ) - L)) * (1 / ((k : ℝ) + 1)) = Mval + 1 := by
        dsimp only [L]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
      linarith only [h1, hcalc]
    have hle := hstrip_le (-(k : ℝ) - L) (-(k : ℝ)) (by linarith only [hL])
    have htoReal := ENNReal.toReal_mono hfin.ne hle
    rw [ENNReal.toReal_ofReal (by linarith only [hlow, ENNReal.toReal_nonneg (a := ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ (Set.univ : Set ℝ), ENNReal.ofReal (e q.1 q.2))])] at htoReal
    linarith only [hlow, htoReal]
  choose b hb_ge hb_lt using hpos
  choose a ha_le ha_lt using hneg
  refine ⟨⟨a, ?_, ?_⟩, ⟨b, ?_, ?_⟩⟩
  · rw [tendsto_atBot]
    intro C
    obtain ⟨N, hN⟩ := exists_nat_gt (-C)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have hkn : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith only [ha_le k, hN, hkn]
  · refine squeeze_zero (fun k => hE_nn (a k)) (fun k => (ha_lt k).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [tendsto_atTop]
    intro C
    obtain ⟨N, hN⟩ := exists_nat_gt C
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
    have hkn : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith only [hb_ge k, hN, hkn]
  · refine squeeze_zero (fun k => hE_nn (b k)) (fun k => (hb_lt k).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactStabilize
