import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Critical.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Limit

/-!
# Uniform `L^q` bounds for derivatives of a chart jet in the whole Hölder range
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
  (chartWordDeriv chartWordDeriv_ofFn)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product

theorem lintegral_pow_eq {p : ℝ≥0∞} (hp : IsSobolevExponent p) (μ : Measure PlaneCoord)
    (g : PlaneCoord → ℝ) :
    ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ p.toReal ∂μ = eLpNorm g p μ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  have hpt : p ≠ ∞ := hp.2.ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hpr.ne', ENNReal.rpow_one]
  rfl

/-- The `L^p` norm of every jet component is bounded by the chart norm. -/
theorem jetBound (U : Set PlaneCoord) (hU : IsOpen U) (s : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ)
    (hG : HasChartWeakJet U s p f G) :
    ∀ ab ∈ chartMultiIndices s,
      eLpNorm (G ab) p (volume.restrict U) ≤ ENNReal.ofReal (chartSobolevNorm U s p f) := by
  intro ab hab
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  have hpt : p ≠ ∞ := hp.2.ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hfin : chartJetNormPow U s p G ^ (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    unfold chartJetNormPow
    refine (ENNReal.sum_lt_top.mpr fun cd hcd => ?_).ne
    rw [lintegral_pow_eq hp]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (hG cd hcd).2.eLpNorm_ne_top
  have hN : chartSobolevNorm U s p f = (chartJetNormPow U s p G ^ (1 / p.toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU s p f G hG]
  rw [hN, ENNReal.ofReal_toReal hfin, eLpNorm_eq_lintegral_rpow_enorm hp0 hpt]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  exact Finset.single_le_sum
    (f := fun cd => ∫⁻ x in U, (‖G cd x‖₊ : ℝ≥0∞) ^ p.toReal) (fun _ _ => zero_le _) hab

/-- For `(s - j) p > 2` every weak derivative of order at most `j` is bounded in every `L^q`,
including `q = ∞`. -/
theorem anyExponentBound (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (s j : ℕ) (p q : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hcond : 2 < ((s : ℝ) - (j : ℝ)) * p.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
      HasChartWeakJet U s p f G → ∀ ab ∈ chartMultiIndices j,
      eLpNorm (G ab) q (volume.restrict V) ≤
        ENNReal.ofReal (C * chartSobolevNorm U s p f) := by
  have hp1 : 1 ≤ p := hp.1.le
  have hVsubU : V ⊆ U := subset_closure.trans hVU.2
  have hjs : j ≤ s := by
    by_contra h
    have h' : (s : ℝ) - (j : ℝ) ≤ 0 := by
      have : (s : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : s ≤ j)
      linarith
    have : ((s : ℝ) - (j : ℝ)) * p.toReal ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h' ENNReal.toReal_nonneg
    linarith
  obtain ⟨δ, hδ, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  set V₁ : Set PlaneCoord := thickening (δ / 2) (closure V) with hV₁
  have hV₁open : IsOpen V₁ := isOpen_thickening
  have hVV₁ : IsChartRelCompact V V₁ := ⟨hVU.1, self_subset_thickening (half_pos hδ) _⟩
  have hclV₁ : closure V₁ ⊆ cthickening (δ / 2) (closure V) :=
    closure_thickening_subset_cthickening _ _
  have hV₁U : IsChartRelCompact V₁ U :=
    ⟨(hVU.1.cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure hclV₁,
      hclV₁.trans ((cthickening_mono (by linarith) _).trans hsub)⟩
  obtain ⟨C₀, hC₀, hest⟩ :=
    smoothInteriorEstimate V₁ V hV₁open hV hVV₁ s j p hp hcond
  have hVtop : volume V ≠ ∞ :=
    ((measure_mono subset_closure).trans_lt hVU.1.measure_lt_top).ne
  set M : ℝ≥0∞ := volume V ^ q.toReal⁻¹ with hM
  have hMtop : M ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) hVtop
  refine ⟨M.toReal * C₀ + 1, by positivity, fun f G hG ab hab => ?_⟩
  have habj : ab.1 + ab.2 ≤ j := by
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    exact hab.2
  have habs : ab ∈ chartMultiIndices s := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  set N : ℝ := chartSobolevNorm U s p f with hNdef
  have hN0 : 0 ≤ N := by
    rw [hNdef]
    exact ENNReal.toReal_nonneg
  have hN : N = (chartJetNormPow U s p G ^ (1 / p.toReal)).toReal := by
    rw [hNdef]
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU s p f G hG]
  have hfin : chartJetNormPow U s p G ^ (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    unfold chartJetNormPow
    refine (ENNReal.sum_lt_top.mpr fun cd hcd => ?_).ne
    rw [lintegral_pow_eq hp]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (hG cd hcd).2.eLpNorm_ne_top
  have hGli : ∀ cd ∈ chartMultiIndices s, LocallyIntegrableOn (G cd) U volume := fun cd hcd =>
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hG cd hcd).2.locallyIntegrable hp1)
  obtain ⟨ε₀, hε₀, happ⟩ := mollifiedApproximants U V₁ hU hV₁open hV₁U s p hp f G hG
  have hbound : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x ∈ V, ‖mollify U ε (G ab) x‖ ≤ C₀ * N := by
    intro ε hε x hx
    obtain ⟨hsm, hword, hLp, hjet⟩ := happ ε hε
    have hmem : ∀ cd ∈ chartMultiIndices s,
        Memℒp (chartWordDeriv (chartDirectionWord cd) (mollify U ε f)) p
          (volume.restrict V₁) := by
      intro cd hcd
      refine ⟨?_, (hLp cd hcd).trans_lt (hG cd hcd).2.eLpNorm_lt_top⟩
      have hae : chartWordDeriv (chartDirectionWord cd) (mollify U ε f)
          =ᵐ[volume.restrict V₁] mollify U ε (G cd) :=
        ae_restrict_of_forall_mem hV₁open.measurableSet fun y hy => hword cd hcd y hy
      exact ((mollify_contDiff U hU ε hε.1 (G cd) (hGli cd hcd)
        0).continuous.aestronglyMeasurable).congr hae.symm
    have hmono : (chartJetNormPow V₁ s p (fun cd =>
          chartWordDeriv (chartDirectionWord cd) (mollify U ε f)) ^ (1 / p.toReal)).toReal
        ≤ N := by
      rw [hN]
      exact ENNReal.toReal_mono hfin (ENNReal.rpow_le_rpow hjet (by positivity))
    have hb := hest (mollify U ε f) (fun n => (hsm n).contDiffOn) hmem x (subset_closure hx)
    have key : ∀ w : List PlaneCoord, w.length ≤ j → (∀ v ∈ w, ‖v‖ = 1) →
        ‖chartWordDeriv w (mollify U ε f) x‖ ≤ C₀ * N := by
      intro w hwj hw1
      have h1 := chartWordDeriv_ofFn (mollify U ε f) hsm w.length w.get x
      rw [List.ofFn_get] at h1
      rw [h1]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have h2 : ∏ i : Fin w.length, ‖w.get i‖ = 1 :=
        Finset.prod_eq_one fun i _ => hw1 _ (List.mem_iff_get.2 ⟨i, rfl⟩)
      rw [h2, mul_one]
      exact (hb w.length hwj).trans (mul_le_mul_of_nonneg_left hmono hC₀.le)
    have hunit : ∀ v ∈ chartDirectionWord ab, ‖v‖ = 1 := by
      intro v hv
      simp only [chartDirectionWord, List.mem_append, List.mem_replicate] at hv
      rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [planeDir]
    have h3 := key (chartDirectionWord ab) (by simpa [chartDirectionWord] using habj) hunit
    rwa [hword ab habs x (self_subset_thickening (half_pos hδ) _ (subset_closure hx))] at h3
  have hGp := (hG ab habs).2
  have htend := mollify_tendsto_eLpNorm U hU p hp (G ab) hGp
  have hseq : ∃ e : ℕ → ℝ, (∀ n, e n ∈ Set.Ioo 0 ε₀) ∧ Tendsto e atTop (𝓝[>] 0) := by
    refine ⟨fun n => ε₀ / ((n : ℝ) + 2), fun n => ⟨by positivity, ?_⟩, ?_⟩
    · have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h := (tendsto_const_div_atTop_nhds_zero_nat ε₀).comp (tendsto_add_atTop_nat 2)
        refine h.congr fun n => ?_
        simp
      · show 0 < ε₀ / ((n : ℝ) + 2)
        positivity
  obtain ⟨e, he, het⟩ := hseq
  have hmeas : ∀ n, AEStronglyMeasurable (mollify U (e n) (G ab)) (volume.restrict V) := fun n =>
    ((mollify_contDiff U hU (e n) (he n).1 (G ab) (hGli ab habs)
      0).continuous).aestronglyMeasurable
  have hmeasG : AEStronglyMeasurable (G ab) (volume.restrict V) :=
    hGp.1.mono_measure (Measure.restrict_mono hVsubU le_rfl)
  have htendV : Tendsto (fun n => eLpNorm (mollify U (e n) (G ab) - G ab) p (volume.restrict V))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htend.comp het)
      (fun n => zero_le _) (fun n => ?_)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hVsubU le_rfl)
  have hmeasure : TendstoInMeasure (volume.restrict V) (fun n => mollify U (e n) (G ab))
      atTop (G ab) :=
    tendstoInMeasure_of_tendsto_eLpNorm (zero_lt_one.trans hp.1).ne' hmeas hmeasG htendV
  obtain ⟨ns, _, hae⟩ := hmeasure.exists_seq_tendsto_ae
  have hGb : ∀ᵐ x ∂(volume.restrict V), ‖G ab x‖ ≤ C₀ * N := by
    filter_upwards [hae, ae_restrict_mem hV.measurableSet] with x hx hxV
    exact le_of_tendsto hx.norm (Eventually.of_forall fun k => hbound _ (he (ns k)) x hxV)
  refine (eLpNorm_le_of_ae_bound hGb).trans ?_
  rw [Measure.restrict_apply_univ]
  show M * ENNReal.ofReal (C₀ * N) ≤ ENNReal.ofReal ((M.toReal * C₀ + 1) * N)
  calc M * ENNReal.ofReal (C₀ * N) = ENNReal.ofReal (M.toReal * (C₀ * N)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMtop]
    _ ≤ ENNReal.ofReal ((M.toReal * C₀ + 1) * N) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith

/-- The uniform bound for one Hölder factor. -/
theorem factorBound (U W : Set PlaneCoord) (hU : IsOpen U) (hW : IsOpen W)
    (hWU : IsChartRelCompact W U) (k : ℕ) (p q : ℝ≥0∞) (hp : IsSobolevExponent p)
    (β : ℕ × ℕ) (hβ : β.1 + β.2 ≤ k) (hpq : p ≤ q)
    (htop : q = ∞ → 2 < ((k : ℝ) - ((β.1 + β.2 : ℕ) : ℝ)) * p.toReal)
    (hq : 1 / p.toReal - ((k : ℝ) - ((β.1 + β.2 : ℕ) : ℝ)) / 2 ≤ 1 / q.toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ),
      HasChartWeakJet U k p f G →
      eLpNorm (G β) q (volume.restrict W) ≤ ENNReal.ofReal (C * chartSobolevNorm U k p f) := by
  have hβj : β ∈ chartMultiIndices (β.1 + β.2) := by simp [chartMultiIndices]; omega
  have hβk : β ∈ chartMultiIndices k := by simp [chartMultiIndices]; omega
  have hWsub : W ⊆ U := subset_closure.trans hWU.2
  by_cases hsup : 2 < ((k : ℝ) - ((β.1 + β.2 : ℕ) : ℝ)) * p.toReal
  · obtain ⟨C, hC, h⟩ := anyExponentBound U W hU hW hWU k (β.1 + β.2) p q hp hsup
    exact ⟨C, hC, fun f G hG => h f G hG β hβj⟩
  have hqt : q ≠ ∞ := fun h => hsup (htop h)
  have hqlt : q < ∞ := lt_top_iff_ne_top.2 hqt
  by_cases hcrit : ((k : ℝ) - ((β.1 + β.2 : ℕ) : ℝ)) * p.toReal = 2
  · obtain ⟨C, hC, h⟩ := Embedding.Critical.chartSobolevEmbedLqCritical U W hU hW hWU k
      (β.1 + β.2) p q hp hpq hqlt hcrit
    exact ⟨C, hC, fun f G hG => h f G hG β hβj⟩
  have hlt : ((k : ℝ) - ((β.1 + β.2 : ℕ) : ℝ)) * p.toReal < 2 :=
    lt_of_le_of_ne (not_lt.1 hsup) hcrit
  have hp1 : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.2.ne).2 hp.1
    rwa [ENNReal.one_toReal] at h
  have hd : k ≤ β.1 + β.2 + 1 := by
    by_contra h
    have h2 : β.1 + β.2 + 2 ≤ k := by omega
    have h3 : ((β.1 + β.2 + 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
    have h4 : (2 : ℝ) ≤ (k : ℝ) - ((β.1 + β.2 : ℕ) : ℝ) := by
      push_cast at h3 ⊢
      linarith
    have h5 := mul_le_mul h4 hp1.le (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
    linarith
  rcases Nat.lt_or_ge (β.1 + β.2) k with h1 | h0
  · have hk1 : k = β.1 + β.2 + 1 := by omega
    have hkj : (k : ℝ) - ((β.1 + β.2 : ℕ) : ℝ) = 1 := by
      have : (k : ℝ) = ((β.1 + β.2 + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
      rw [this]
      push_cast
      ring
    rw [hkj, one_mul] at hlt
    rw [hkj] at hq
    obtain ⟨C, hC, h⟩ := Embedding.Subcritical.weakJetStepSubcritical U W hU hW hWU p q hp hpq
      hqlt hlt (by simpa using hq)
    refine ⟨3 * C, by positivity, fun f G hG => ?_⟩
    refine (h k f G hG β.1 β.2 (by omega)).trans ?_
    have hN := jetBound U hU k p hp f G hG
    have a1 := hN β hβk
    have a2 := hN (β.1 + 1, β.2) (by simp [chartMultiIndices]; omega)
    have a3 := hN (β.1, β.2 + 1) (by simp [chartMultiIndices]; omega)
    refine (mul_le_mul_left' (add_le_add (add_le_add a1 a2) a3) _).trans (le_of_eq ?_)
    have hN0 : 0 ≤ chartSobolevNorm U k p f := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_add hN0 hN0, ← ENNReal.ofReal_add (add_nonneg hN0 hN0) hN0,
      ← ENNReal.ofReal_mul hC.le]
    congr 1
    ring
  · have hkj : (k : ℝ) - ((β.1 + β.2 : ℕ) : ℝ) = 0 := by
      have : k = β.1 + β.2 := by omega
      rw [this]
      ring
    have hqp : q = p := by
      refine le_antisymm ?_ hpq
      have hq0 : 0 < q.toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le (zero_lt_one.trans hp.1) hpq).ne' hqt
      have hp0 : 0 < p.toReal := by linarith
      rw [hkj, zero_div, sub_zero] at hq
      have : q.toReal ≤ p.toReal := (one_div_le_one_div hp0 hq0).1 hq
      exact (ENNReal.toReal_le_toReal hqt hp.2.ne).1 this
    refine ⟨1, one_pos, fun f G hG => ?_⟩
    rw [one_mul, hqp]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hWsub le_rfl)).trans
      (jetBound U hU k p hp f G hG β hβk)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Comp

end
