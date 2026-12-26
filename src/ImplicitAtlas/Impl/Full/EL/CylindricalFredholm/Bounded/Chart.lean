import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Specs.Full.EL.SobolevLegality

/-!
# Chart Sobolev spaces: linearity, completeness and almost everywhere subsequences
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded

open ImplicitAtlas.Full.EL MeasureTheory Filter
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open scoped ENNReal Topology

theorem exponentTwo : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩

theorem zero_mem_multiIndices (k : ℕ) : (0, 0) ∈ chartMultiIndices k := by
  simp [chartMultiIndices]

/-- A common subsequence for finitely many properties stable under passing to subsequences. -/
theorem exists_common_subseq {J : Type*} [Finite J] (P : J → (ℕ → ℕ) → Prop)
    (step : ∀ (j : J) (ns : ℕ → ℕ), StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧ P j (ns ∘ ms))
    (mono : ∀ (j : J) (ns ms : ℕ → ℕ), StrictMono ms → P j ns → P j (ns ∘ ms)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ j, P j ns := by
  have h : ∀ s : Finset J, ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ j ∈ s, P j ns := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact ⟨id, strictMono_id, by simp⟩
    | cons a s ha ih =>
      obtain ⟨ns, hns, h⟩ := ih
      obtain ⟨ms, hms, ha'⟩ := step a ns hns
      refine ⟨ns ∘ ms, hns.comp hms, fun j hj => ?_⟩
      rcases Finset.mem_cons.1 hj with rfl | hj
      · exact ha'
      · exact mono j ns ms hms (h j hj)
  cases nonempty_fintype J
  obtain ⟨ns, hns, h'⟩ := h Finset.univ
  exact ⟨ns, hns, fun j => h' j (Finset.mem_univ j)⟩

/-- Convergence in `L²` gives an almost everywhere convergent subsequence. -/
theorem exists_ae_subseq_of_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ y ∂μ, Tendsto (fun m => f (ms m) y) atTop (𝓝 (g y)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hf hg h).exists_seq_tendsto_ae

variable {U : Set PlaneCoord} {k : ℕ}

theorem sobolev_zero : IsChartSobolev U k 2 (fun _ => 0) := ⟨_, zeroJet U k 2⟩

theorem sobolev_add (hU : IsOpen U) {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f)
    (hg : IsChartSobolev U k 2 g) : IsChartSobolev U k 2 (fun x => f x + g x) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  exact ⟨_, addJet U hU k 2 exponentTwo f g F G hF hG⟩

theorem sobolev_smul (c : ℝ) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    IsChartSobolev U k 2 (fun x => c * f x) := by
  obtain ⟨F, hF⟩ := hf
  exact ⟨_, smulJet U k 2 c f F hF⟩

theorem sobolev_sub (hU : IsOpen U) {f g : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f)
    (hg : IsChartSobolev U k 2 g) : IsChartSobolev U k 2 (fun x => f x - g x) := by
  have h := sobolev_add hU hf (sobolev_smul (-1) hg)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem sobolev_aesm {f : PlaneCoord → ℝ} (h : IsChartSobolev U k 2 f) :
    AEStronglyMeasurable f (volume.restrict U) := by
  obtain ⟨G, hG⟩ := h
  have h0 : f =ᵐ[volume.restrict U] G (0, 0) := (hG _ (zero_mem_multiIndices k)).1
  exact (hG _ (zero_mem_multiIndices k)).2.aestronglyMeasurable.congr h0.symm

theorem eLpNorm_le_sobolevNorm (hU : IsOpen U) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) :
    eLpNorm f 2 (volume.restrict U) ≤ ENNReal.ofReal (chartSobolevNorm U k 2 f) := by
  obtain ⟨F, hF⟩ := hf
  have h00 := zero_mem_multiIndices k
  have h0 : f =ᵐ[volume.restrict U] F (0, 0) := (hF _ h00).1
  have hb := (jetNormBounds U hU k 2 exponentTwo F fun ab hab => (hF ab hab).2).1 (0, 0) h00
  have hn : chartSobolevNorm U k 2 f =
      (chartJetNormPow U k 2 F ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU k 2 f F hF]
  rw [eLpNorm_congr_ae h0, hn, ← ENNReal.ofReal_toReal (hF _ h00).2.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hb

theorem chart_complete (hU : IsOpen U) (f : ℕ → PlaneCoord → ℝ)
    (hf : ∀ n, IsChartSobolev U k 2 (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n →
      chartSobolevNorm U k 2 (fun x => f m x - f n x) < ε) :
    ∃ g, IsChartSobolev U k 2 g ∧
      Tendsto (fun n => chartSobolevNorm U k 2 (fun x => f n x - g x)) atTop (𝓝 0) := by
  let u : ℕ → PlaneCoord →ₘ[volume.restrict U] ℝ :=
    fun n => AEEqFun.mk (f n) (sobolev_aesm (hf n))
  have hco (n : ℕ) : (u n : PlaneCoord → ℝ) =ᵐ[volume.restrict U] f n := AEEqFun.coeFn_mk _ _
  have hmem (n : ℕ) : u n ∈ ChartSobolevClasses U k 2 := by
    obtain ⟨G, hG⟩ := hf n
    exact ⟨G, (hasChartWeakJet_congr (hco n).symm G).mp hG⟩
  have hdiff (m n : ℕ) : ((u m - u n : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ)
      =ᵐ[volume.restrict U] fun x => f m x - f n x :=
    (AEEqFun.coeFn_sub _ _).trans ((hco m).sub (hco n))
  obtain ⟨v, hv, hlim⟩ := (chartClassBanach U hU k 2 exponentTwo).2.2.2.2 u hmem (fun ε hε => by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun i j hi hj => ?_⟩
    show chartSobolevNorm U k 2
      ((u i - u j : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) < ε
    rw [chartSobolevNorm_congr_ae (hdiff i j)]
    exact hN i j hi hj)
  refine ⟨v, hv, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, fun n hn => ?_⟩
  have e : ((u n - v : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ)
      =ᵐ[volume.restrict U] fun x => f n x - v x :=
    (AEEqFun.coeFn_sub _ _).trans ((hco n).sub (Filter.EventuallyEq.refl _ _))
  have h : chartSobolevNorm U k 2
      ((u n - v : PlaneCoord →ₘ[volume.restrict U] ℝ) : PlaneCoord → ℝ) < ε := hN n hn
  rw [chartSobolevNorm_congr_ae e] at h
  have h0 : 0 ≤ chartSobolevNorm U k 2 (fun x => f n x - v x) := ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact h

theorem chart_exists_ae_subseq (hU : IsOpen U) {f : ℕ → PlaneCoord → ℝ} {g : PlaneCoord → ℝ}
    (hf : ∀ n, IsChartSobolev U k 2 (f n)) (hg : IsChartSobolev U k 2 g)
    (h : Tendsto (fun n => chartSobolevNorm U k 2 (fun x => f n x - g x)) atTop (𝓝 0)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧
      ∀ᵐ y ∂volume.restrict U, Tendsto (fun m => f (ms m) y) atTop (𝓝 (g y)) := by
  refine exists_ae_subseq_of_eLpNorm (fun n => sobolev_aesm (hf n)) (sobolev_aesm hg) ?_
  have h' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le _)
    fun n => eLpNorm_le_sobolevNorm hU (sobolev_sub hU (hf n) hg)

/-! ### Vector valued functions -/

variable {ι : Type*} [Fintype ι]

theorem sobolevNormVec_nonneg (U : Set PlaneCoord) (k : ℕ) (f : PlaneCoord → ι → ℝ) :
    0 ≤ chartSobolevNormVec U k 2 f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sobolevNorm_le_vec (f : PlaneCoord → ι → ℝ) (i : ι) :
    chartSobolevNorm U k 2 (fun x => f x i) ≤ chartSobolevNormVec U k 2 f :=
  Finset.single_le_sum (f := fun i => chartSobolevNorm U k 2 (fun x => f x i))
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)

theorem sobolevVec_zero : IsChartSobolevVec U k 2 (0 : PlaneCoord → ι → ℝ) :=
  fun _ => sobolev_zero

theorem sobolevNormVec_zero (hU : IsOpen U) :
    chartSobolevNormVec U k 2 (0 : PlaneCoord → ι → ℝ) = 0 :=
  Finset.sum_eq_zero fun _ _ => chartNorm_zero U hU k 2 exponentTwo

theorem sobolevVec_add (hU : IsOpen U) {f g : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U k 2 f) (hg : IsChartSobolevVec U k 2 g) :
    IsChartSobolevVec U k 2 (f + g) := fun i => sobolev_add hU (hf i) (hg i)

theorem sobolevNormVec_add (hU : IsOpen U) {f g : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U k 2 f) (hg : IsChartSobolevVec U k 2 g) :
    chartSobolevNormVec U k 2 (f + g) ≤
      chartSobolevNormVec U k 2 f + chartSobolevNormVec U k 2 g := by
  unfold chartSobolevNormVec
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    chartNorm_add_le U hU k 2 exponentTwo _ _ (hf i) (hg i)

theorem sobolevVec_smul (c : ℝ) {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U k 2 f) :
    IsChartSobolevVec U k 2 (c • f) := fun i => sobolev_smul c (hf i)

theorem sobolevNormVec_smul (hU : IsOpen U) (c : ℝ) {f : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U k 2 f) :
    chartSobolevNormVec U k 2 (c • f) = |c| * chartSobolevNormVec U k 2 f := by
  unfold chartSobolevNormVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => chartNorm_smul U hU k 2 exponentTwo c _ (hf i)

theorem sobolevVec_complete (hU : IsOpen U) (f : ℕ → PlaneCoord → ι → ℝ)
    (hf : ∀ n, IsChartSobolevVec U k 2 (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n →
      chartSobolevNormVec U k 2 (f m - f n) < ε) :
    ∃ g : PlaneCoord → ι → ℝ, IsChartSobolevVec U k 2 g ∧
      ∀ i, Tendsto (fun n => chartSobolevNorm U k 2 (fun x => f n x i - g x i)) atTop (𝓝 0) := by
  have h : ∀ i, ∃ g, IsChartSobolev U k 2 g ∧
      Tendsto (fun n => chartSobolevNorm U k 2 (fun x => f n x i - g x)) atTop (𝓝 0) := by
    intro i
    refine chart_complete hU (fun n x => f n x i) (fun n => hf n i) fun ε hε => ?_
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun m n hm hn => (sobolevNorm_le_vec (f m - f n) i).trans_lt (hN m n hm hn)⟩
  choose g hg hlim using h
  exact ⟨fun x i => g i x, hg, hlim⟩

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
end
