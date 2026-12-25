import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-!
# Smooth approximation of actual `W^{k,2}` data with the original norm bound

Pardon, arXiv:1309.2370v6, Appendix B.1 (B.1.7).  Mollification with a radius that depends only
on the two domains: every jet of the original function on `U` bounds the classical jet of the
mollification on `V`, hence so does the infimum defining the chart norm.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp

open MeasureTheory Filter Metric Set
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
open scoped ContDiff ENNReal Topology

/-- The classical word derivatives of a smooth function are its weak word derivatives. -/
theorem smoothWordWeak {V : Set PlaneCoord} (hV : IsOpen V) {g : PlaneCoord → ℝ}
    (hg : ContDiff ℝ ∞ g) : ∀ w : List PlaneCoord,
      ContDiff ℝ ∞ (chartWordDeriv w g) ∧ chartWeakDerivWord V w g (chartWordDeriv w g)
  | [] => ⟨hg, Filter.EventuallyEq.rfl⟩
  | v :: w => by
      obtain ⟨h1, h2⟩ := smoothWordWeak hV hg w
      refine ⟨(h1.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const,
        chartWordDeriv w g, h2, ?_⟩
      exact extClassical_weak hV (h1.of_le (by exact_mod_cast le_top)).contDiffOn

/-- Mollification of finitely many `W^{k,2}(U)` components: smooth approximants on `V` whose
chart norm does not exceed the original bound, converging in `L²(V)`. -/
theorem compositionMollify (n k : ℕ) (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) (R : ℝ≥0∞) (hR : R ≠ ⊤) (f : PlaneCoord → Fin n → ℝ)
    (hf : ContinuousOn f U)
    (hnorm : (∑ i, chartSobolevENorm U k 2 (fun y => f y i)) ≤ R) :
    ∃ fs : ℕ → PlaneCoord → Fin n → ℝ,
      (∀ a, ContDiff ℝ ∞ (fs a)) ∧
      (∀ a, (∑ i, chartSobolevENorm V k 2 (fun y => fs a y i)) ≤ R) ∧
      (∀ i, Tendsto (fun a => eLpNorm (fun y => fs a y i - f y i) 2 (volume.restrict V))
        atTop (𝓝 0)) := by
  have h2 : IsSobolevExponent 2 := ⟨by norm_num, ENNReal.ofNat_ne_top.lt_top⟩
  have hVsub : V ⊆ U := subset_closure.trans hVU.2
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hjet : ∀ i, ∃ G, HasChartWeakJet U k 2 (fun y => f y i) G := by
    intro i
    have hlt : chartSobolevENorm U k 2 (fun y => f y i) < ⊤ :=
      lt_of_le_of_lt ((Finset.single_le_sum
        (f := fun i => chartSobolevENorm U k 2 (fun y => f y i))
        (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hnorm) hR.lt_top
    by_contra h
    push_neg at h
    apply hlt.ne
    have htop : chartSobolevNormPow U k 2 (fun y => f y i) = ⊤ := by
      unfold chartSobolevNormPow
      simp [h]
    unfold chartSobolevENorm
    rw [htop]
    exact ENNReal.top_rpow_of_pos (by norm_num)
  choose G hG using hjet
  obtain ⟨δ, hδ, _, ε₀, hε₀, hb⟩ := exists_radius hU hVU
  set ε : ℕ → ℝ := fun a => ε₀ / ((a + 2 : ℕ) : ℝ) with hεdef
  have hε : ∀ a, ε a ∈ Ioo (0 : ℝ) ε₀ := by
    intro a
    have hpos : (0 : ℝ) < ((a + 2 : ℕ) : ℝ) := by positivity
    refine ⟨div_pos hε₀ hpos, (div_lt_iff₀ hpos).2 ?_⟩
    have h1 : (1 : ℝ) < ((a + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < a + 2)
    nlinarith
  have hloc : ∀ i, LocallyIntegrableOn (fun y => f y i) U volume := fun i =>
    ((continuous_apply i).comp_continuousOn hf).locallyIntegrableOn hU.measurableSet
  have hsm : ∀ a i, ContDiff ℝ ∞ (mollify U (ε a) (fun y => f y i)) := fun a i =>
    contDiff_infty.2 fun m => mollify_contDiff U hU _ (hε a).1 _ (hloc i) m
  refine ⟨fun a y i => mollify U (ε a) (fun z => f z i) y,
    fun a => contDiff_pi.2 fun i => hsm a i, fun a => ?_, fun i => ?_⟩
  · refine le_trans (Finset.sum_le_sum fun i _ => ?_) hnorm
    change chartSobolevENorm V k 2 (mollify U (ε a) (fun z => f z i)) ≤
      chartSobolevENorm U k 2 (fun z => f z i)
    unfold chartSobolevENorm
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    conv_rhs => unfold chartSobolevNormPow
    refine le_iInf₂ fun H hH => ?_
    set g := mollify U (ε a) (fun z => f z i) with hg
    set G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab => chartWordDeriv (chartDirectionWord ab) g
    have hbound : ∀ ab ∈ chartMultiIndices k,
        eLpNorm (G' ab) 2 (volume.restrict V) ≤ eLpNorm (H ab) 2 (volume.restrict U) := by
      intro ab hab
      have hcongr : G' ab =ᵐ[volume.restrict V] mollify U (ε a) (H ab) := by
        refine ae_restrict_of_forall_mem hV.measurableSet fun x hx => ?_
        exact mollify_word hU (hε a).1 (W := thickening (δ / 4) (closure V)) isOpen_thickening
          (fun y hy => (hb (ε a) (hε a) y hy).trans inter_subset_left) _ _ _ (hH ab hab).1 x
          (self_subset_thickening (by positivity) _ (subset_closure hx))
      rw [eLpNorm_congr_ae hcongr]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (mollify_eLpNorm_le U hU (ε a) (hε a).1 2 h2.1.le (H ab) (hH ab hab).2)
    have hG' : HasChartWeakJet V k 2 g G' := by
      intro ab hab
      obtain ⟨hc, hw⟩ := smoothWordWeak hV (hsm a i) (chartDirectionWord ab)
      exact ⟨hw, hc.continuous.aestronglyMeasurable,
        lt_of_le_of_lt (hbound ab hab) (hH ab hab).2.eLpNorm_lt_top⟩
    refine le_trans (iInf₂_le G' hG') ?_
    unfold chartJetNormPow
    refine Finset.sum_le_sum fun ab hab => ?_
    rw [lintegral_nnnorm_rpow_eq _ h2, lintegral_nnnorm_rpow_eq _ h2]
    exact ENNReal.rpow_le_rpow (hbound ab hab) ENNReal.toReal_nonneg
  · have hfG : (fun y => f y i) =ᵐ[volume.restrict U] G i (0, 0) := (hG i _ h00).1
    have hmol : ∀ a, mollify U (ε a) (fun y => f y i) = mollify U (ε a) (G i (0, 0)) := by
      intro a
      funext x
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono (goodSet_subset (U := U) (hε a).1) le_rfl)
        hfG] with y hy
      rw [hy]
    have hεt : Tendsto ε atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun a => (hε a).1⟩
      exact (tendsto_const_div_atTop_nhds_zero_nat ε₀).comp (tendsto_add_atTop_nat 2)
    have ht := (mollify_tendsto_eLpNorm U hU 2 h2 (G i (0, 0)) (hG i _ h00).2).comp hεt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le _) fun a => ?_
    have hcongr : (fun y => mollify U (ε a) (fun z => f z i) y - f y i)
        =ᵐ[volume.restrict V] fun y => mollify U (ε a) (G i (0, 0)) y - G i (0, 0) y := by
      filter_upwards [ae_mono (Measure.restrict_mono hVsub le_rfl) hfG] with y hy
      rw [hmol a, hy]
    change eLpNorm (fun y => mollify U (ε a) (fun z => f z i) y - f y i) 2 (volume.restrict V) ≤ _
    rw [eLpNorm_congr_ae hcongr]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hVsub le_rfl)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
end
