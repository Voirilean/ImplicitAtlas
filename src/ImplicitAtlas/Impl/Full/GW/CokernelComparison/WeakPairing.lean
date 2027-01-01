import ImplicitAtlas.Impl.Full.GW.CokernelComparison.OperatorExtCLM
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Core
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneEmbed

/-!
# Interior elliptic regularity for Sobolev solutions with smooth right-hand side

Proves that if `SobolevDirection H k p v`, `SmoothForm a η`, and `IsSobolevValue H k p c v η`,
then `SmoothDirection a v` and `linearizedDbar c v = η`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal BigOperators Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.Vertical.Impl
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α}

/-- `L^p` norm of a Sobolev function is bounded by its `W^{m,p}` chart norm. -/
theorem eLpNorm_le_chartSobolevNorm {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {p : ℝ≥0∞} (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m p f) :
    Memℒp f p (volume.restrict U) ∧
      (eLpNorm f p (volume.restrict U)).toReal ≤ chartSobolevNorm U m p f := by
  obtain ⟨G, hG⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices m := by
    simp [chartMultiIndices]
  have h0 := hG (0, 0) h00
  have hae : G (0, 0) =ᵐ[volume.restrict U] f := (h0.1 : f =ᵐ[volume.restrict U] G (0, 0)).symm
  have hmem : Memℒp f p (volume.restrict U) := h0.2.ae_eq hae
  refine ⟨hmem, ?_⟩
  rw [norm_eq_jet hU hG]
  have hle := (jetNormBounds U hU m p hp G (fun ab hab => (hG ab hab).2)).1 (0, 0) h00
  rwa [eLpNorm_congr_ae hae] at hle

/-- Pairing against a compactly supported continuous function on `U` is continuous in `L^p(U)`. -/
theorem integral_mul_tendsto_of_eLpNorm {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {g : PlaneCoord → ℝ} (hg_cont : ContinuousOn g U) (hg_supp : ∀ x ∈ U, x ∉ K → g x = 0)
    {f : ℕ → PlaneCoord → ℝ} {f₀ : PlaneCoord → ℝ}
    (hf : ∀ m, Memℒp (f m) p (volume.restrict U)) (hf₀ : Memℒp f₀ p (volume.restrict U))
    (hlim : Tendsto (fun m => (eLpNorm (fun x => f m x - f₀ x) p (volume.restrict U)).toReal) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ x in U, f m x * g x) atTop (𝓝 (∫ x in U, f₀ x * g x)) := by
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn (hg_cont.mono hKU)
  set M : ℝ := max Mg 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ x ∈ K, ‖g x‖ ≤ M := fun x hx => (hMg x hx).trans (le_max_left _ _)
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  have hpair : ∀ h : PlaneCoord → ℝ, Memℒp h p (volume.restrict U) →
      IntegrableOn (fun x => h x * g x) U volume ∧
      |∫ x in U, h x * g x| ≤ M * ((volume K) ^ (1 - 1 / p.toReal)).toReal *
        (eLpNorm h p (volume.restrict U)).toReal := by
    intro h hh
    have hhK : Memℒp h p (volume.restrict K) := hh.mono_measure (Measure.restrict_mono hKU le_rfl)
    have hh1 : Memℒp h 1 (volume.restrict K) := hhK.mono_exponent (le_of_lt hp.1)
    have hintK : IntegrableOn (fun x => h x * g x) K volume := by
      refine (hh1.integrable le_rfl).norm.const_mul M |>.mono'
        ((hh.aestronglyMeasurable.mono_measure (Measure.restrict_mono hKU le_rfl)).mul
          ((hg_cont.mono hKU).aestronglyMeasurable hKmeas)) ?_
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
    have hintU : IntegrableOn (fun x => h x * g x) U volume := by
      rw [← integrable_indicator_iff hU.measurableSet]
      rw [← integrable_indicator_iff hKmeas] at hintK
      refine hintK.congr (Eventually.of_forall fun x => ?_)
      by_cases hxK : x ∈ K
      · simp [Set.indicator_of_mem hxK, Set.indicator_of_mem (hKU hxK)]
      · by_cases hxU : x ∈ U
        · simp [Set.indicator_of_not_mem hxK, Set.indicator_of_mem hxU, hg_supp x hxU hxK]
        · simp [Set.indicator_of_not_mem hxK, Set.indicator_of_not_mem hxU]
    have heqI : ∫ x in U, h x * g x = ∫ x in K, h x * g x := by
      rw [← integral_indicator hU.measurableSet, ← integral_indicator hKmeas]
      congr 1; funext x
      by_cases hxK : x ∈ K
      · simp [Set.indicator_of_mem hxK, Set.indicator_of_mem (hKU hxK)]
      · by_cases hxU : x ∈ U
        · simp [Set.indicator_of_not_mem hxK, Set.indicator_of_mem hxU, hg_supp x hxU hxK]
        · simp [Set.indicator_of_not_mem hxK, Set.indicator_of_not_mem hxU]
    refine ⟨hintU, ?_⟩
    rw [heqI, ← Real.norm_eq_abs]
    have h1 : ‖∫ x in K, h x * g x‖ ≤ ∫ x in K, M * ‖h x‖ := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hintK.norm ((hh1.integrable le_rfl).norm.const_mul M) ?_)
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)
    rw [integral_mul_left] at h1
    have h2 : ∫ x in K, ‖h x‖ = (eLpNorm h 1 (volume.restrict K)).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hh1.aestronglyMeasurable]
    have h3 : eLpNorm h 1 (volume.restrict K) ≤
        eLpNorm h p (volume.restrict K) * (volume.restrict K Set.univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (le_of_lt hp.1) hhK.aestronglyMeasurable
    have hKfin : (volume.restrict K Set.univ) ^ (1 - 1 / p.toReal) ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact ENNReal.rpow_ne_top_of_nonneg (by
        have hp1 : 1 < p.toReal := by
          have := ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp.2.ne |>.2 hp.1
          simpa using this
        have : 1 / p.toReal ≤ 1 := by rw [div_le_one (by linarith)]; exact hp1.le
        linarith) hK.measure_lt_top.ne
    have h4 : (eLpNorm h 1 (volume.restrict K)).toReal ≤
        (eLpNorm h p (volume.restrict U)).toReal * ((volume K) ^ (1 - 1 / p.toReal)).toReal := by
      rw [ENNReal.one_toReal, div_one, Measure.restrict_apply_univ] at h3
      rw [Measure.restrict_apply_univ] at hKfin
      have h3' := ENNReal.toReal_mono (ENNReal.mul_ne_top hhK.eLpNorm_ne_top hKfin) h3
      rw [ENNReal.toReal_mul] at h3'
      refine h3'.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
      exact ENNReal.toReal_mono hh.eLpNorm_ne_top (eLpNorm_mono_measure _ (Measure.restrict_mono hKU le_rfl))
    rw [h2] at h1
    calc ‖∫ x in K, h x * g x‖ ≤ M * (eLpNorm h 1 (volume.restrict K)).toReal := h1
      _ ≤ M * ((eLpNorm h p (volume.restrict U)).toReal * ((volume K) ^ (1 - 1 / p.toReal)).toReal) :=
          mul_le_mul_of_nonneg_left h4 hM0
      _ = M * ((volume K) ^ (1 - 1 / p.toReal)).toReal * (eLpNorm h p (volume.restrict U)).toReal := by ring
  rw [Metric.tendsto_atTop]
  set C : ℝ := M * ((volume K) ^ (1 - 1 / p.toReal)).toReal
  have hC : 0 ≤ C := mul_nonneg hM0 ENNReal.toReal_nonneg
  have h0 : Tendsto (fun m => C * (eLpNorm (fun x => f m x - f₀ x) p (volume.restrict U)).toReal) atTop (𝓝 0) := by
    simpa using hlim.const_mul C
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h0) ε hε
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq]
  have hsubI : (∫ x in U, f m x * g x) - (∫ x in U, f₀ x * g x) = ∫ x in U, (f m x - f₀ x) * g x := by
    rw [← integral_sub (hpair (f m) (hf m)).1 (hpair f₀ hf₀).1]
    congr 1; funext x; ring
  rw [hsubI]
  have hle := (hpair (fun x => f m x - f₀ x) ((hf m).sub hf₀)).2
  have hlt := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC ENNReal.toReal_nonneg)] at hlt
  exact hle.trans_lt hlt

end ImplicitAtlas.Impl.Full.GW.CokernelComparison

end
