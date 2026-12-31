import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic

/-!
# `C³` Regularity of Core Fields from `CompactSq`

Proves `compactSq_contDiffOn_three`: any `CompactSq k f r` with `6 ≤ k` is `ContDiffOn ℝ 3`
on `disk 1` via `representativeEmbedding`.
-/

noncomputable section

open scoped Topology ENNReal
open Set Metric Filter MeasureTheory ContinuousLinearMap
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points

section CoreFieldReg

private lemma chartWeakDeriv_mono {U V : Set PlaneCoord} (hU : IsOpen U) (hVU : V ⊆ U)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have h1 : (∫ x in V, f x * (fderiv ℝ φ x) v) = ∫ x in U, f x * (fderiv ℝ φ x) v :=
    (setIntegral_eq_of_subset_of_ae_diff_eq_zero hU.nullMeasurableSet hVU
      (Eventually.of_forall fun x hx => by
        have h0 : x ∉ tsupport φ := fun hm => hx.2 (hφ.2.2 hm)
        have hzero : φ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp h0
        have hdf : fderiv ℝ φ x = 0 := by
          rw [hzero.fderiv_eq]
          exact fderiv_const_apply (0 : ℝ)
        show f x * (fderiv ℝ φ x) v = 0
        rw [hdf]
        simp)).symm
  have h2 : (∫ x in V, g x * φ x) = ∫ x in U, g x * φ x :=
    (setIntegral_eq_of_subset_of_ae_diff_eq_zero hU.nullMeasurableSet hVU
      (Eventually.of_forall fun x hx => by
        have h0 : x ∉ tsupport φ := fun hm => hx.2 (hφ.2.2 hm)
        simp [image_eq_zero_of_nmem_tsupport h0])).symm
  rw [h1, h2]
  exact h.2.2 φ hφU

private lemma chartWeakDeriv_congr_right {U : Set PlaneCoord} {v : PlaneCoord}
    {f g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g)
    (heq : g =ᵐ[volume.restrict U] g') : chartWeakDeriv U v f g' := by
  refine ⟨h.1, fun x hx => ?_, fun φ hφ => ?_⟩
  · obtain ⟨s, hs, hint⟩ := h.2.1 x hx
    exact ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
      (hint.mono_set inter_subset_left).congr
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) heq)⟩
  · rw [h.2.2 φ hφ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [heq] with x hx
    rw [hx]

private lemma chartWeakCovWord_to_chartWeakDerivWord {ι : Type} [Fintype ι]
    {w : List (Fin 2)} {f g : PlaneCoord → ι → ℝ}
    (h : chartWeakCovWord (disk 2) 0 w f g) (a : ι) :
    chartWeakDerivWord (disk 1) (w.map planeDir) (fun z => f z a) (fun z => g z a) := by
  induction w generalizing g with
  | nil =>
    simp only [List.map_nil, chartWeakDerivWord]
    have hsub : disk 1 ⊆ disk 2 := ball_subset_ball (by norm_num)
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) h] with z hz
    exact congr_fun hz a
  | cons d w ih =>
    obtain ⟨m, hm, hmg⟩ := h
    obtain ⟨h', hh', hgh'⟩ := hmg
    refine ⟨fun z => m z a, ih hm, ?_⟩
    have hsub : disk 1 ⊆ disk 2 := ball_subset_ball (by norm_num)
    have h1 : chartWeakDeriv (disk 1) (planeDir d) (fun z => m z a) (fun z => h' z a) :=
      chartWeakDeriv_mono isOpen_ball hsub (hh' a)
    refine chartWeakDeriv_congr_right h1 ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hgh'] with z hz
    have h0 : (0 : Matrix ι ι ℝ).mulVec (m z) = 0 := by ext j; simp
    have hz' : g z = h' z := by simpa [h0] using hz
    exact (congr_fun hz' a).symm

private lemma eqOn_of_ae_eq_of_continuousOn_open {U : Set PlaneCoord} (hU : IsOpen U)
    {f g : PlaneCoord → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : EqOn f g U := by
  intro x hx
  by_contra hne
  have hcont : ContinuousOn (fun z => f z - g z) U := hf.sub hg
  have hne0 : f x - g x ≠ 0 := sub_ne_zero.mpr hne
  have hopen : IsOpen ({z ∈ U | f z - g z ≠ 0}) := by
    have := hcont.isOpen_inter_preimage hU (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
    simpa [Set.preimage, Set.mem_setOf_eq] using this
  have hpos : 0 < volume ({z ∈ U | f z - g z ≠ 0}) :=
    hopen.measure_pos volume ⟨x, hx, hne0⟩
  have hzero : volume ({z ∈ U | f z - g z ≠ 0}) = 0 := by
    have hsub : {z ∈ U | f z - g z ≠ 0} ⊆ {z | f z ≠ g z} ∩ U := fun z hz =>
      ⟨sub_ne_zero.mp hz.2, hz.1⟩
    have hmeas : volume ({z | f z ≠ g z} ∩ U) = 0 := by
      rw [← Measure.restrict_apply' hU.measurableSet]
      exact hae
    exact measure_mono_null hsub hmeas
  exact hpos.ne' hzero

/-- Any `CompactSq k f r` with `6 ≤ k` is `ContDiffOn ℝ 3` on `disk 1`. -/
theorem compactSq_contDiffOn_three {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ}
    {r : ℝ} (hk : 6 ≤ k) (hc : CompactSq k f r) : ContDiffOn ℝ 3 f (disk 1) := by
  obtain ⟨hf_cont, J, hJ_cov, hJ_fin, _⟩ := hc
  have hsub12 : disk 1 ⊆ disk 2 := ball_subset_ball (by norm_num)
  have hf_cont1 : ContinuousOn f (disk 1) := hf_cont.mono hsub12
  have hwt_int : Integrable (fun z => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f J z j) ^ 2)
      (volume.restrict (disk 1)) := by
    simpa [weightedFinite] using hJ_fin
  rw [contDiffOn_pi]
  intro a
  have hsob : IsChartSobolev (disk 1) k 2 (fun z => f z a) := by
    let word : ℕ × ℕ → List (Fin 2) := fun ab => List.replicate ab.1 0 ++ List.replicate ab.2 1
    refine ⟨fun ab z => J (word ab) z a, fun ab hab => ?_⟩
    have hlen : (word ab).length ≤ k := by
      simp only [word, List.length_append, List.length_replicate]
      exact (Finset.mem_filter.mp hab).2
    have hmap : (word ab).map planeDir = chartDirectionWord ab := by
      simp [word, chartDirectionWord, List.map_append, List.map_replicate]
    have hwd : chartWeakDerivMulti (disk 1) ab (fun z => f z a) (fun z => J (word ab) z a) := by
      rw [chartWeakDerivMulti, ← hmap]
      exact chartWeakCovWord_to_chartWeakDerivWord (hJ_cov (word ab) hlen) a
    refine ⟨hwd, ?_⟩
    have haesm : AEStronglyMeasurable (fun z => J (word ab) z a) (volume.restrict (disk 1)) := by
      cases hw : word ab with
      | nil =>
        have hfae : (fun z => f z a) =ᵐ[volume.restrict (disk 1)] fun z => J [] z a := by
          have := chartWeakCovWord_to_chartWeakDerivWord (hJ_cov [] (Nat.zero_le k)) a
          simpa [chartWeakDerivWord] using this
        have hfc : ContinuousOn (fun z => f z a) (disk 1) := (continuous_apply a).comp_continuousOn hf_cont1
        exact (hfc.aestronglyMeasurable isOpen_ball.measurableSet).congr hfae
      | cons d w' =>
        have hwd' : chartWeakDerivWord (disk 1) (planeDir d :: w'.map planeDir)
            (fun z => f z a) (fun z => J (d :: w') z a) := by
          simpa [hw] using chartWeakCovWord_to_chartWeakDerivWord (hJ_cov (word ab) hlen) a
        obtain ⟨_, _, hloc⟩ := hwd'
        exact hloc.2.1.aestronglyMeasurable
    rw [memℒp_two_iff_integrable_sq haesm]
    have hbound : ∀ᵐ z ∂(volume.restrict (disk 1)),
        ‖(J (word ab) z a) ^ 2‖ ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets 0 f J z j) ^ 2 := by
      cases hw : word ab with
      | nil =>
        have hfae : (fun z => f z a) =ᵐ[volume.restrict (disk 1)] fun z => J [] z a := by
          have := chartWeakCovWord_to_chartWeakDerivWord (hJ_cov [] (Nat.zero_le k)) a
          simpa [chartWeakDerivWord] using this
        filter_upwards [hfae] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _), ← hz]
        have h0_le : (f z a) ^ 2 ≤ (pieceJets 0 f J z 0) ^ 2 := by
          simp only [pieceJets, sub_zero, frameNormSq]
          rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
          exact Finset.single_le_sum (f := fun i => (f z i) ^ 2) (fun i _ => sq_nonneg _)
            (Finset.mem_univ a)
        exact h0_le.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 f J z j) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos k)))
      | cons d w' =>
        refine Eventually.of_forall fun z => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        let j := w'.length
        have hj_mem : j + 1 ∈ Finset.range (k + 1) := by
          rw [Finset.mem_range]
          have : (d :: w').length ≤ k := by rwa [← hw]
          simpa [j] using Nat.lt_succ_of_le this
        have hj_le : (J (d :: w') z a) ^ 2 ≤ (pieceJets 0 f J z (j + 1)) ^ 2 := by
          simp only [pieceJets, covTensorNormSq]
          have hnn : 0 ≤ ∑ v : Fin (j + 1) → Fin 2, frameNormSq (J (List.ofFn v) z) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [Real.sq_sqrt hnn]
          let u : Fin (j + 1) → Fin 2 := fun m => (d :: w').get m
          have hu : List.ofFn u = d :: w' := List.ofFn_get (d :: w')
          have h1 : (J (d :: w') z a) ^ 2 ≤ frameNormSq (J (List.ofFn u) z) := by
            rw [hu, frameNormSq]
            exact Finset.single_le_sum (f := fun i => (J (d :: w') z i) ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ a)
          exact h1.trans (Finset.single_le_sum (f := fun v => frameNormSq (J (List.ofFn v) z))
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ u))
        exact hj_le.trans (Finset.single_le_sum (f := fun m => (pieceJets 0 f J z m) ^ 2)
          (fun m _ => sq_nonneg _) hj_mem)
    exact hwt_int.mono' (haesm.pow 2) hbound
  have hp_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hcond : ChartSobolevPointwiseCondition k 3 2 := by
    unfold ChartSobolevPointwiseCondition
    have hk' : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    norm_num
    linarith
  obtain ⟨F, hF_c3, hF_ae⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      (disk 1) isOpen_ball k 3 2 hp_exp hcond (fun z => f z a) hsob
  have heq : EqOn (fun z => f z a) F (disk 1) :=
    eqOn_of_ae_eq_of_continuousOn_open isOpen_ball
      ((continuous_apply a).comp_continuousOn hf_cont1) hF_c3.continuousOn hF_ae
  exact hF_c3.congr heq

end CoreFieldReg

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points
