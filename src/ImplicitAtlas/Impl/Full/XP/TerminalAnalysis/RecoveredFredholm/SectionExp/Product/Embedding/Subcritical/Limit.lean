import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Local
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Words
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified.Basic

/-!
# The subcritical chart embedding for weak jets

Adams–Fournier, *Sobolev Spaces*, Theorem 4.12; Pardon, arXiv:1309.2370v6, (B.1.6) and §B.4.
The first order bound for smooth functions is applied to the word derivatives of the
mollifications; an almost everywhere convergent subsequence and Fatou's lemma give the bound for
the weak derivative itself.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical

open MeasureTheory Metric Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified
  (mollifiedApproximants)
open scoped ENNReal NNReal Topology

/-- The first order subcritical (and critical) embedding for every component of a weak jet, with
a constant independent of the function and of the order of the jet. -/
theorem weakJetStepSubcritical :
    ∀ (U V : Set PlaneCoord), IsOpen U → IsOpen V → IsChartRelCompact V U →
    ∀ (p q : ℝ≥0∞), IsSobolevExponent p → p ≤ q → q < ∞ →
      p.toReal < 2 → 1 / q.toReal ≥ 1 / p.toReal - 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (f : PlaneCoord → ℝ)
        (G : ℕ × ℕ → PlaneCoord → ℝ), HasChartWeakJet U s p f G →
        ∀ a b : ℕ, a + b + 1 ≤ s →
        eLpNorm (G (a, b)) q (volume.restrict V) ≤ ENNReal.ofReal C *
          (eLpNorm (G (a, b)) p (volume.restrict U) +
           eLpNorm (G (a + 1, b)) p (volume.restrict U) +
           eLpNorm (G (a, b + 1)) p (volume.restrict U)) := by
  intro U V hU hV hVU p q hp hpq hq hp2 hexp
  obtain ⟨δ, hδ, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  set W : Set PlaneCoord := thickening (δ / 2) (closure V) with hWdef
  have hWo : IsOpen W := isOpen_thickening
  have hclW : closure W ⊆ cthickening (δ / 2) (closure V) :=
    closure_thickening_subset_cthickening _ _
  have hWU : IsChartRelCompact W U :=
    ⟨(hVU.1.cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure hclW,
      hclW.trans ((cthickening_mono (by linarith) _).trans hsub)⟩
  have hVW : IsChartRelCompact V W := ⟨hVU.1, self_subset_thickening (half_pos hδ) _⟩
  have hVsubW : V ⊆ W := subset_closure.trans hVW.2
  have hVsubU : V ⊆ U := subset_closure.trans hVU.2
  obtain ⟨C, hC, hloc⟩ := smoothLocalSubcritical W V hWo hV hVW p q hp hpq hq hp2 hexp
  refine ⟨C, hC, fun s f G hG a b hab => ?_⟩
  have hi : ∀ c : ℕ × ℕ, c.1 + c.2 ≤ s → c ∈ chartMultiIndices s := by
    intro c hc
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have h00 := hi (a, b) (by simp only; omega)
  have h10 := hi (a + 1, b) (by simp only; omega)
  have h01 := hi (a, b + 1) (by simp only; omega)
  have hGli : LocallyIntegrableOn (G (a, b)) U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hG _ h00).2.locallyIntegrable hp.1.le)
  obtain ⟨ε₀, hε₀, happ⟩ := mollifiedApproximants U W hU hWo hWU s p hp f G hG
  set ε : ℕ → ℝ := fun n => ε₀ / (n + 2) with hεdef
  have hεI : ∀ n, ε n ∈ Set.Ioo 0 ε₀ := fun n => by
    have h : (0 : ℝ) ≤ n := n.cast_nonneg
    refine ⟨div_pos hε₀ (by linarith), ?_⟩
    exact div_lt_self hε₀ (by linarith)
  have hεt : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hεI n).1⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  -- the uniform bound for the mollifications
  have hbound : ∀ n, eLpNorm (mollify U (ε n) (G (a, b))) q (volume.restrict V) ≤
      ENNReal.ofReal C *
        (eLpNorm (G (a, b)) p (volume.restrict U) +
         eLpNorm (G (a + 1, b)) p (volume.restrict U) +
         eLpNorm (G (a, b + 1)) p (volume.restrict U)) := by
    intro n
    obtain ⟨hsm, hword, hLp, -⟩ := happ (ε n) (hεI n)
    obtain ⟨h1, h2, h3⟩ := wordDerivativeStep (mollify U (ε n) f) hsm a b
    have h := hloc _ h1
    rw [h2, h3] at h
    have he : eLpNorm (mollify U (ε n) (G (a, b))) q (volume.restrict V) =
        eLpNorm (chartWordDeriv (chartDirectionWord (a, b)) (mollify U (ε n) f)) q
          (volume.restrict V) :=
      eLpNorm_congr_ae (ae_restrict_of_forall_mem hV.measurableSet fun x hx =>
        (hword _ h00 x (hVsubW hx)).symm)
    rw [he]
    exact h.trans (mul_le_mul_left'
      (add_le_add (add_le_add (hLp _ h00) (hLp _ h10)) (hLp _ h01)) _)
  -- passage to the limit
  have hconv := (mollify_tendsto_eLpNorm U hU p hp (G (a, b)) (hG _ h00).2).comp hεt
  have hconvV : Tendsto (fun n => eLpNorm (mollify U (ε n) (G (a, b)) - G (a, b)) p
      (volume.restrict V)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun _ => zero_le _) fun n => ?_
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hVsubU le_rfl)
  have hmeas : ∀ n, AEStronglyMeasurable (mollify U (ε n) (G (a, b))) (volume.restrict V) :=
    fun n => (mollify_contDiff U hU (ε n) (hεI n).1 (G (a, b)) hGli
      0).continuous.aestronglyMeasurable
  have hGm : AEStronglyMeasurable (G (a, b)) (volume.restrict V) :=
    (hG _ h00).2.1.mono_measure (Measure.restrict_mono hVsubU le_rfl)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hp0 hmeas hGm hconvV).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (p := q) (fun i => hmeas (ns i)) (G (a, b))
    hae).trans ?_
  exact liminf_le_of_frequently_le' (Eventually.of_forall fun i => hbound (ns i)).frequently

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical
