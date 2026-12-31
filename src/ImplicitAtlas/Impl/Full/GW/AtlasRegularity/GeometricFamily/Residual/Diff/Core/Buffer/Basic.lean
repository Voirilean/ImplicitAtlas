import ImplicitAtlas.Specs.Full.GW.AtlasFamilyCoreCalculus
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneCauchy
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet

/-!
# Classical regularity on the open buffer (`disk 2`)

Pardon, arXiv:1309.2370v6, Appendices B.4–B.5 and B.8.2: a function `u : PlaneCoord → Vec n`
satisfying `CompactSq k u a` has a continuous representative on `disk 2` and weak derivatives up to
order `k` in `L¹_loc(disk 2)` (with zero connection).  By local mollification and the
two-dimensional `W^{2,1} ↪ C⁰` inequality `|v(x)| ≤ ∫ |∂₁ ∂₀ v|` for compactly supported smooth
functions, the mollifications form a `C^l`-Cauchy sequence on every ball compactly contained in
`disk 2` whenever `l + 2 ≤ k`, so `u` is `ContDiffOn ℝ l u (disk 2)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Buffer.Basic

set_option maxHeartbeats 1200000

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology Convolution ContDiff
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyCoreCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

/-! ### 1. Basic helpers for `chartWordDeriv` and `iteratedFDeriv` -/

private theorem chartWordDeriv_smooth {f : PlaneCoord → ℝ}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) :
    ∀ (w : List PlaneCoord) (m : ℕ), ContDiff ℝ m (chartWordDeriv w f)
  | [], m => hf m
  | _ :: w, m =>
      ((chartWordDeriv_smooth hf w (m + 1)).fderiv_right le_rfl).clm_apply contDiff_const

private theorem chartWordDeriv_sub_of_smooth {f g : PlaneCoord → ℝ}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hg : ∀ m : ℕ, ContDiff ℝ m g) :
    ∀ (w : List PlaneCoord) (x : PlaneCoord),
      chartWordDeriv w (fun y => f y - g y) x = chartWordDeriv w f x - chartWordDeriv w g x
  | [], _ => rfl
  | v :: w, x => by
      have he : chartWordDeriv w (fun y => f y - g y) =
          fun y => chartWordDeriv w f y - chartWordDeriv w g y :=
        funext (chartWordDeriv_sub_of_smooth hf hg w)
      show fderiv ℝ (chartWordDeriv w (fun y => f y - g y)) x v =
        fderiv ℝ (chartWordDeriv w f) x v - fderiv ℝ (chartWordDeriv w g) x v
      rw [he, fderiv_sub ((chartWordDeriv_smooth hf w 1).differentiable le_rfl x)
        ((chartWordDeriv_smooth hg w 1).differentiable le_rfl x)]
      rfl

private theorem iteratedFDeriv_sub_of_smooth {f g : PlaneCoord → ℝ}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hg : ∀ m : ℕ, ContDiff ℝ m g) :
    ∀ (j : ℕ) (y : PlaneCoord),
      iteratedFDeriv ℝ j (fun z => f z - g z) y =
        iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j g y
  | 0, y => by ext; simp [iteratedFDeriv_zero_apply]
  | j + 1, y => by
      have he : iteratedFDeriv ℝ j (fun z => f z - g z) =
          fun z => iteratedFDeriv ℝ j f z - iteratedFDeriv ℝ j g z :=
        funext (iteratedFDeriv_sub_of_smooth hf hg j)
      have hfd : fderiv ℝ (iteratedFDeriv ℝ j (fun z => f z - g z)) y =
          fderiv ℝ (iteratedFDeriv ℝ j f) y - fderiv ℝ (iteratedFDeriv ℝ j g) y := by
        rw [he]
        exact fderiv_sub
          (((hf (j + 1)).iteratedFDeriv_right (by norm_cast; omega)).differentiable le_rfl y)
          (((hg (j + 1)).iteratedFDeriv_right (by norm_cast; omega)).differentiable le_rfl y)
      ext m
      simp [iteratedFDeriv_succ_apply_left, hfd]

/-! ### 2. `L¹` convergence of Friedrichs mollification -/

private theorem mollify_tendsto_L1 (U : Set PlaneCoord) (hU : IsOpen U)
    (g : PlaneCoord → ℝ) (hg : Memℒp g 1 (volume.restrict U)) :
    Tendsto (fun ε => eLpNorm (fun x => mollify U ε g x - g x) 1 (volume.restrict U))
      (𝓝[>] 0) (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ 1 := le_rfl
  have hpt : (1 : ℝ≥0∞) ≠ ∞ := ENNReal.one_ne_top
  have hp0 : (1 : ℝ≥0∞) ≠ 0 := one_ne_zero
  have hUm := hU.measurableSet
  set G := U.indicator g with hGdef
  have hG : Memℒp G 1 volume := (memℒp_indicator_iff_restrict hUm).2 hg
  have hGs : ∀ y ∉ U, G y = 0 := fun y hy => indicator_of_not_mem hy g
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη4 : η / 2 / 2 ≠ 0 :=
    (ENNReal.half_pos (ENNReal.half_pos hη.ne').ne').ne'
  obtain ⟨φ, hφc, hφG, hφ, _⟩ := hG.exists_hasCompactSupport_eLpNorm_sub_le hpt hη4
  set S := cthickening molRadius (tsupport φ) with hS
  have hSc : IsCompact S := hφc.isCompact.cthickening
  have hSm : MeasurableSet S := isClosed_cthickening.measurableSet
  set c : ℝ≥0∞ := (volume S) ^ (1 / (1 : ℝ≥0∞).toReal) with hc
  have hct : c ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hSc.measure_lt_top.ne).ne
  obtain ⟨d, hd, hdc⟩ := ENNReal.exists_nnreal_pos_mul_lt hct hη4
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (fun y => (goodSet U ε).indicator G y - G y) 1 volume ≤ η / 2 / 2 :=
    (ENNReal.tendsto_nhds_zero.1 (tendsto_cutoff hU hp0 hpt hG hGs)) _ (pos_iff_ne_zero.2 hη4)
  have e2 := conv_uniform hφ hφc (δ := (d : ℝ)) (by exact_mod_cast hd)
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with ε h1 h2 h3 h4
  have hε : 0 < ε := h4
  set gε := (goodSet U ε).indicator g with hgε
  have hgG : gε = (goodSet U ε).indicator G := by
    funext y
    by_cases hy : y ∈ goodSet U ε
    · rw [hgε, indicator_of_mem hy, indicator_of_mem hy, hGdef,
        indicator_of_mem (goodSet_subset hε hy)]
    · rw [hgε, indicator_of_not_mem hy, indicator_of_not_mem hy]
  have hgεint : Integrable gε volume :=
    integrable_good hε (locallyIntegrableOn_of_locallyIntegrable_restrict
      (hg.locallyIntegrable hp1))
  have hφint : Integrable φ volume := hφ.integrable_of_hasCompactSupport hφc
  have hgεm : AEStronglyMeasurable gε volume := hgεint.1
  set K := mollKer ε with hK
  have hex : ∀ f : PlaneCoord → ℝ, Integrable f volume →
      ConvolutionExists f K (ContinuousLinearMap.mul ℝ ℝ) volume := by
    intro f hf
    exact (mollKer_compactSupport hε).convolutionExists_right _ hf.locallyIntegrable
      (mollKer_continuous ε)
  set T1 : PlaneCoord → ℝ := ((gε - φ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) with hT1
  set T2 : PlaneCoord → ℝ :=
    fun x => (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x - φ x with hT2
  set T3 : PlaneCoord → ℝ := fun x => φ x - G x with hT3
  have hsplit : (fun x => mollify U ε g x - g x) =ᵐ[volume.restrict U] T1 + T2 + T3 := by
    filter_upwards [ae_restrict_mem hUm] with x hx
    have hsub : T1 x = (gε ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x -
        (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x := by
      rw [hT1, convolution_def, convolution_def, convolution_def,
        ← integral_sub (hex gε hgεint x) (hex φ hφint x)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [ContinuousLinearMap.mul_apply', sub_mul]
    have hm : mollify U ε g x = (gε ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x := by
      rw [mollify_eq_conv]
    have hGx : G x = g x := indicator_of_mem hx g
    simp only [Pi.add_apply, hsub, hT2, hT3, hm, hGx]
    ring
  have hT1m : AEStronglyMeasurable T1 volume := by
    have : Continuous T1 :=
      (mollKer_compactSupport hε).continuous_convolution_right _
        (hgεint.sub hφint).locallyIntegrable (mollKer_continuous ε)
    exact this.aestronglyMeasurable
  have hT2m : AEStronglyMeasurable T2 volume := by
    have : Continuous (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) :=
      (mollKer_compactSupport hε).continuous_convolution_right _ hφint.locallyIntegrable
        (mollKer_continuous ε)
    exact (this.sub hφ).aestronglyMeasurable
  have hT3m : AEStronglyMeasurable T3 volume := hφ.aestronglyMeasurable.sub hG.1
  have b1 : eLpNorm T1 1 (volume.restrict U) ≤ η / 2 / 2 + η / 2 / 2 := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (eLpNorm_conv_le hε (hgεm.sub hφ.aestronglyMeasurable) hp1).trans ?_
    have e : gε - φ = (fun y => (goodSet U ε).indicator G y - G y) + (G - φ) := by
      funext y
      rw [hgG]
      simp
    rw [e]
    refine (eLpNorm_add_le ?_ (hG.1.sub hφ.aestronglyMeasurable) hp1).trans (add_le_add h1 hφG)
    exact (hG.1.indicator (isClosed_goodSet U ε).measurableSet).sub hG.1
  have b2 : eLpNorm T2 1 (volume.restrict U) ≤ η / 2 / 2 := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have hle : ∀ x, ‖T2 x‖ ≤ ‖S.indicator (fun _ => (d : ℝ)) x‖ := by
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        show ‖T2 x‖ ≤ ‖(d : ℝ)‖
        rw [Real.norm_eq_abs, Real.norm_of_nonneg d.coe_nonneg]
        exact (h2 x).le
      · have hfar : ∀ t ∈ tsupport φ, molRadius < dist x t := by
          intro t ht
          by_contra hc'
          exact hx (mem_cthickening_of_dist_le x t _ _ ht (not_lt.1 hc'))
        have hφx : φ x = 0 := by
          refine image_eq_zero_of_nmem_tsupport fun h => ?_
          have := hfar x h
          rw [dist_self] at this
          exact absurd this (not_lt.2 molRadius_pos.le)
        have hcv : (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x = 0 := by
          rw [convolution_def]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
          show (ContinuousLinearMap.mul ℝ ℝ) (φ t) (K (x - t)) = 0
          rw [ContinuousLinearMap.mul_apply']
          by_cases ht : t ∈ tsupport φ
          · have hbig : ε * molRadius < ‖x - t‖ := by
              have h5 := hfar t ht
              rw [dist_eq_norm] at h5
              refine lt_of_le_of_lt ?_ h5
              exact (mul_le_mul_of_nonneg_right h3.le molRadius_pos.le).trans_eq (one_mul _)
            rw [hK, image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hε hbig), mul_zero]
          · rw [image_eq_zero_of_nmem_tsupport ht, zero_mul]
        simp [hT2, hcv, hφx]
    refine (eLpNorm_mono hle).trans ?_
    rw [eLpNorm_indicator_const hSm hp0 hpt]
    show ((‖(d : ℝ)‖₊ : ℝ≥0) : ℝ≥0∞) * c ≤ η / 2 / 2
    rw [NNReal.nnnorm_eq]
    exact hdc.le
  have b3 : eLpNorm T3 1 (volume.restrict U) ≤ η / 2 / 2 := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have e : T3 = -(G - φ) := by
      funext y
      simp [hT3]
    rw [e, eLpNorm_neg]
    exact hφG
  calc eLpNorm (fun x => mollify U ε g x - g x) 1 (volume.restrict U)
      = eLpNorm (T1 + T2 + T3) 1 (volume.restrict U) := eLpNorm_congr_ae hsplit
    _ ≤ eLpNorm T1 1 (volume.restrict U) + eLpNorm T2 1 (volume.restrict U) +
          eLpNorm T3 1 (volume.restrict U) := by
        refine (eLpNorm_add_le (hT1m.restrict.add hT2m.restrict) hT3m.restrict hp1).trans ?_
        exact add_le_add (eLpNorm_add_le hT1m.restrict hT2m.restrict hp1) le_rfl
    _ ≤ (η / 2 / 2 + η / 2 / 2) + η / 2 / 2 + η / 2 / 2 := add_le_add (add_le_add b1 b2) b3
    _ = η := by rw [add_assoc, ENNReal.add_halves (η / 2), ENNReal.add_halves]

/-! ### 3. Domain restriction and zero-connection reduction for weak derivatives -/

private theorem chartWeakDeriv_mono_open {U V : Set PlaneCoord} (hU : IsOpen U) (_hV : IsOpen V)
    (hVU : V ⊆ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv U v f g) : chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have h1 : ∫ x in V, f x * (fderiv ℝ φ x) v = ∫ x in U, f x * (fderiv ℝ φ x) v := by
    refine (setIntegral_eq_of_subset_of_ae_diff_eq_zero hU.measurableSet.nullMeasurableSet hVU ?_).symm
    refine Eventually.of_forall fun x hx => ?_
    have hx' : x ∉ tsupport φ := fun hm => hx.2 (hφ.2.2 hm)
    have hfd : fderiv ℝ φ x = 0 := by
      by_contra hc
      exact hx' (support_fderiv_subset ℝ hc)
    simp [hfd]
  have h2 : ∫ x in V, g x * φ x = ∫ x in U, g x * φ x := by
    refine (setIntegral_eq_of_subset_of_ae_diff_eq_zero hU.measurableSet.nullMeasurableSet hVU ?_).symm
    refine Eventually.of_forall fun x hx => ?_
    have hx' : x ∉ tsupport φ := fun hm => hx.2 (hφ.2.2 hm)
    simp [image_eq_zero_of_nmem_tsupport hx']
  rw [h1, h2]
  exact h.2.2 φ hφU

private theorem chartWeakDerivWord_mono_open {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_mono (Measure.restrict_mono hVU le_rfl) h
  | _ :: w, _, _, ⟨h0, hw, hd⟩ =>
      ⟨h0, chartWeakDerivWord_mono_open hU hV hVU w hw,
        chartWeakDeriv_mono_open hU hV hVU hd⟩

private theorem chartWeakCovWord_zero_to_weakDerivWord {ι : Type*} [Fintype ι]
    {U : Set PlaneCoord} :
    ∀ (w : List (Fin 2)) {f g : PlaneCoord → ι → ℝ},
      chartWeakCovWord U 0 w f g →
      ∀ i : ι, chartWeakDerivWord U (w.map planeDir) (fun x => f x i) (fun x => g x i)
  | [], _, _, h, i => by
      filter_upwards [h] with x hx
      exact congrFun hx i
  | d :: w, _, _, ⟨h0, hw, hd⟩, i => by
      refine ⟨fun x => h0 x i, chartWeakCovWord_zero_to_weakDerivWord w hw i, ?_⟩
      exact (chartWeakCovDeriv_zero_iff d h0 _).mp hd i

private theorem locallyIntegrableOn_of_chartWeakDerivWord {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → ℝ} (hf : ContinuousOn f U) :
    ∀ (w : List PlaneCoord) {g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → LocallyIntegrableOn g U volume
  | [], _, h => by
      have hli : LocallyIntegrableOn f U volume := hf.locallyIntegrableOn hU.measurableSet
      intro x hx
      obtain ⟨s, hs, hsf⟩ := hli x hx
      refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
      exact (hsf.mono_set inter_subset_left).congr
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) h)
  | _ :: _, _, ⟨_, _, hd⟩ => hd.2.1

/-! ### 4. Two-dimensional `W^{2,1} ↪ C⁰` inequality via FTC and Fubini -/

private def planePt (a b : ℝ) : PlaneCoord := a • planeDir 0 + b • planeDir 1

private def planeCoordEquiv : PlaneCoord ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow

private theorem measurePreserving_planeCoordEquiv :
    MeasurePreserving planeCoordEquiv (volume : Measure PlaneCoord)
      (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

private theorem planeCoordEquiv_planePt (a b : ℝ) : planeCoordEquiv (planePt a b) = (a, b) := by
  have h0 : planePt a b 0 = a := by
    simp [planePt, planeDir, EuclideanSpace.single_apply]
  have h1 : planePt a b 1 = b := by
    simp [planePt, planeDir, EuclideanSpace.single_apply]
  exact Prod.ext h0 h1

private theorem planeCoordEquiv_symm_apply (p : ℝ × ℝ) :
    planeCoordEquiv.symm p = planePt p.1 p.2 := by
  have h := planeCoordEquiv.symm_apply_apply (planePt p.1 p.2)
  rwa [planeCoordEquiv_planePt] at h

private theorem planePt_self (x : PlaneCoord) : planePt (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> simp [planePt, planeDir, EuclideanSpace.single_apply]

private theorem plane_integral_iterated {F : PlaneCoord → ℝ} (hF : Integrable F volume) :
    ∫ x, F x ∂volume = ∫ a, ∫ b, F (planePt a b) ∂volume ∂volume := by
  have hm := measurePreserving_planeCoordEquiv.symm planeCoordEquiv
  have hi : Integrable (fun p => F (planeCoordEquiv.symm p))
      ((volume : Measure ℝ).prod volume) :=
    (hm.integrable_comp_emb planeCoordEquiv.symm.measurableEmbedding).2 hF
  rw [← hm.integral_comp planeCoordEquiv.symm.measurableEmbedding F,
    Measure.volume_eq_prod, integral_prod _ hi]
  simp only [planeCoordEquiv_symm_apply]

private theorem norm_ge_abs_coord (x : PlaneCoord) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  have h1 : |x i| ^ 2 ≤ ∑ j : Fin 2, ‖x j‖ ^ 2 := by
    have hle := Finset.single_le_sum (f := fun j : Fin 2 => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
    simpa [Real.norm_eq_abs] using hle
  calc |x i| = Real.sqrt (|x i| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ Real.sqrt (∑ j : Fin 2, ‖x j‖ ^ 2) := Real.sqrt_le_sqrt h1

private theorem tsupport_fderiv_apply_subset (f : PlaneCoord → ℝ) (v : PlaneCoord) :
    tsupport (fun y => fderiv ℝ f y v) ⊆ tsupport f := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport f)
  rw [Function.mem_support] at hy
  exact support_fderiv_subset ℝ (fun h0 => hy (by simp [h0]))

private theorem hasDerivAt_planePt_left {ψ : PlaneCoord → ℝ} (hψ : ContDiff ℝ 1 ψ) (s t : ℝ) :
    HasDerivAt (fun u : ℝ => ψ (planePt u t)) (fderiv ℝ ψ (planePt s t) (planeDir 0)) s := by
  have h1 : HasDerivAt (fun u : ℝ => planePt u t) (planeDir 0) s := by
    simpa [planePt] using ((hasDerivAt_id s).smul_const (planeDir 0)).add_const (t • planeDir 1)
  exact (hψ.differentiable le_rfl (planePt s t)).hasFDerivAt.comp_hasDerivAt s h1

private theorem hasDerivAt_planePt_right {ψ : PlaneCoord → ℝ} (hψ : ContDiff ℝ 1 ψ) (s t : ℝ) :
    HasDerivAt (fun u : ℝ => ψ (planePt s u)) (fderiv ℝ ψ (planePt s t) (planeDir 1)) t := by
  have h1 : HasDerivAt (fun u : ℝ => planePt s u) (planeDir 1) t := by
    simpa [planePt] using ((hasDerivAt_id t).smul_const (planeDir 1)).const_add (s • planeDir 0)
  exact (hψ.differentiable le_rfl (planePt s t)).hasFDerivAt.comp_hasDerivAt t h1

private theorem abs_le_integral_mixed_partial {v : PlaneCoord → ℝ}
    (hv : ContDiff ℝ 2 v) (hc : HasCompactSupport v) (x : PlaneCoord) :
    |v x| ≤ ∫ y, |chartWordDeriv [planeDir 1, planeDir 0] v y| ∂volume := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : PlaneCoord)
  set R' : ℝ := max R 0
  have hR' : tsupport v ⊆ closedBall (0 : PlaneCoord) R' :=
    hR.trans (closedBall_subset_closedBall (le_max_left _ _))
  set a : ℝ := min (x 0) (-R' - 1)
  set b : ℝ := min (x 1) (-R' - 1)
  have ha_le : a ≤ x 0 := min_le_left _ _
  have hb_le : b ≤ x 1 := min_le_left _ _
  have ha_lt : a < -R' := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hb_lt : b < -R' := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  set v0 : PlaneCoord → ℝ := chartWordDeriv [planeDir 0] v
  set v10 : PlaneCoord → ℝ := chartWordDeriv [planeDir 1, planeDir 0] v
  have hv0_cd : ContDiff ℝ 1 v0 :=
    ((hv.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const)
  have hv10_cont : Continuous v10 :=
    ((hv0_cd.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
      contDiff_const).continuous
  have hv10_supp : HasCompactSupport v10 :=
    ((hc.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir 0)) rfl).fderiv ℝ
      |>.comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir 1)) rfl
  have hv10_int : Integrable (fun y => |v10 y|) volume :=
    hv10_cont.abs.integrable_of_hasCompactSupport (hv10_supp.comp_left abs_zero)
  have hva : v (planePt a (x 1)) = 0 := by
    refine image_eq_zero_of_nmem_tsupport fun hmem => ?_
    have h1 := mem_closedBall_zero_iff.1 (hR' hmem)
    have h2 : |a| ≤ ‖planePt a (x 1)‖ := by
      have hcoord : planePt a (x 1) 0 = a := by
        simp [planePt, planeDir, EuclideanSpace.single_apply]
      simpa [hcoord] using norm_ge_abs_coord (planePt a (x 1)) 0
    have h3 : R' < |a| := by
      rw [abs_of_neg (by linarith [le_max_right R 0])]
      linarith
    linarith
  have hv0b : ∀ s : ℝ, v0 (planePt s b) = 0 := by
    intro s
    have hnot : planePt s b ∉ tsupport v := by
      intro hmem
      have h1 := mem_closedBall_zero_iff.1 (hR' hmem)
      have h2 : |b| ≤ ‖planePt s b‖ := by
        have hcoord : planePt s b 1 = b := by
          simp [planePt, planeDir, EuclideanSpace.single_apply]
        simpa [hcoord] using norm_ge_abs_coord (planePt s b) 1
      have h3 : R' < |b| := by
        rw [abs_of_neg (by linarith [le_max_right R 0])]
        linarith
      linarith
    have hfd : fderiv ℝ v (planePt s b) = 0 := by
      by_contra hne
      exact hnot (support_fderiv_subset ℝ hne)
    change fderiv ℝ v (planePt s b) (planeDir 0) = 0
    rw [hfd]
    rfl
  have hcont_planePt_left : ∀ t : ℝ, Continuous (fun s : ℝ => planePt s t) := fun t =>
    (continuous_id.smul continuous_const).add continuous_const
  have hcont_planePt_right : ∀ s : ℝ, Continuous (fun t : ℝ => planePt s t) := fun s =>
    continuous_const.add (continuous_id.smul continuous_const)
  have hftc1 : ∫ s in a..(x 0), v0 (planePt s (x 1)) = v x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := x 0)
      (f := fun s => v (planePt s (x 1))) (f' := fun s => v0 (planePt s (x 1)))
      (fun s _ => hasDerivAt_planePt_left hv1 s (x 1))
      ((hv0_cd.continuous.comp (hcont_planePt_left (x 1))).intervalIntegrable a (x 0))
    dsimp only at h
    rw [planePt_self, hva, sub_zero] at h
    exact h
  have hftc2 : ∀ s : ℝ, ∫ t in b..(x 1), v10 (planePt s t) = v0 (planePt s (x 1)) := by
    intro s
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := x 1)
      (f := fun t => v0 (planePt s t)) (f' := fun t => v10 (planePt s t))
      (fun t _ => hasDerivAt_planePt_right hv0_cd s t)
      ((hv10_cont.comp (hcont_planePt_right s)).intervalIntegrable b (x 1))
    dsimp only at h
    rw [hv0b s, sub_zero] at h
    exact h
  have hslice_int : ∀ s : ℝ, Integrable (fun t : ℝ => |v10 (planePt s t)|) volume := by
    intro s
    have hc_s : HasCompactSupport (fun t : ℝ => |v10 (planePt s t)|) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R') (b := R')) ?_
      intro t ht
      rw [Function.mem_support, ne_eq, abs_eq_zero] at ht
      have hmem : planePt s t ∈ tsupport v := by
        have h1 : planePt s t ∈ tsupport v10 := subset_tsupport _ ht
        have h2 : tsupport v10 ⊆ tsupport v0 := tsupport_fderiv_apply_subset v0 (planeDir 1)
        have h3 : tsupport v0 ⊆ tsupport v := tsupport_fderiv_apply_subset v (planeDir 0)
        exact h3 (h2 h1)
      have h1 := mem_closedBall_zero_iff.1 (hR' hmem)
      have h2 : |t| ≤ ‖planePt s t‖ := by
        have hcoord : planePt s t 1 = t := by
          simp [planePt, planeDir, EuclideanSpace.single_apply]
        simpa [hcoord] using norm_ge_abs_coord (planePt s t) 1
      exact abs_le.1 (h2.trans h1)
    exact (hv10_cont.abs.comp (hcont_planePt_right s)).integrable_of_hasCompactSupport hc_s
  have houter_int : Integrable (fun s : ℝ => ∫ t : ℝ, |v10 (planePt s t)| ∂volume) volume := by
    have hm := measurePreserving_planeCoordEquiv.symm planeCoordEquiv
    have hi : Integrable (fun p : ℝ × ℝ => |v10 (planeCoordEquiv.symm p)|)
        ((volume : Measure ℝ).prod volume) :=
      (hm.integrable_comp_emb planeCoordEquiv.symm.measurableEmbedding).2 hv10_int
    simpa only [planeCoordEquiv_symm_apply] using hi.integral_prod_left
  calc |v x|
      = |∫ s in a..(x 0), v0 (planePt s (x 1))| := by rw [hftc1]
    _ ≤ ∫ s in a..(x 0), |v0 (planePt s (x 1))| :=
        intervalIntegral.abs_integral_le_integral_abs ha_le
    _ ≤ ∫ s in a..(x 0), ∫ t : ℝ, |v10 (planePt s t)| ∂volume := by
        refine intervalIntegral.integral_mono_on ha_le
          ((hv0_cd.continuous.abs.comp (hcont_planePt_left (x 1))).intervalIntegrable _ _)
          (houter_int.intervalIntegrable) fun s _ => ?_
        rw [← hftc2 s]
        calc |∫ t in b..(x 1), v10 (planePt s t)|
            ≤ ∫ t in b..(x 1), |v10 (planePt s t)| :=
              intervalIntegral.abs_integral_le_integral_abs hb_le
          _ = ∫ t in Set.Ioc b (x 1), |v10 (planePt s t)| :=
              intervalIntegral.integral_of_le hb_le
          _ ≤ ∫ t : ℝ, |v10 (planePt s t)| ∂volume :=
              setIntegral_le_integral (hslice_int s) (Eventually.of_forall fun _ => abs_nonneg _)
    _ = ∫ s in Set.Ioc a (x 0), ∫ t : ℝ, |v10 (planePt s t)| ∂volume :=
        intervalIntegral.integral_of_le ha_le
    _ ≤ ∫ s : ℝ, ∫ t : ℝ, |v10 (planePt s t)| ∂volume ∂volume :=
        setIntegral_le_integral houter_int
          (Eventually.of_forall fun s => integral_nonneg fun _ => abs_nonneg _)
    _ = ∫ y, |v10 y| ∂volume := (plane_integral_iterated hv10_int).symm

/-! ### 5. Product rule for `∂₁ ∂₀ (χ · φ)` and local `W^{2,1} → C⁰` bound -/

private theorem chartWordDeriv_mul_step {χ φ : PlaneCoord → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hφ : ContDiff ℝ 1 φ) (v x : PlaneCoord) :
    chartWordDeriv [v] (fun z => χ z * φ z) x =
      chartWordDeriv [v] χ x * φ x + χ x * chartWordDeriv [v] φ x := by
  change fderiv ℝ (fun z => χ z * φ z) x v =
    fderiv ℝ χ x v * φ x + χ x * fderiv ℝ φ x v
  have hd := ((hχ.differentiable le_rfl x).hasFDerivAt.mul
    (hφ.differentiable le_rfl x).hasFDerivAt).fderiv
  rw [hd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem chartWordDeriv_mul_mixed {χ φ : PlaneCoord → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hφ : ContDiff ℝ 2 φ) (y : PlaneCoord) :
    chartWordDeriv [planeDir 1, planeDir 0] (fun z => χ z * φ z) y =
      chartWordDeriv [planeDir 1, planeDir 0] χ y * φ y +
      chartWordDeriv [planeDir 0] χ y * chartWordDeriv [planeDir 1] φ y +
      chartWordDeriv [planeDir 1] χ y * chartWordDeriv [planeDir 0] φ y +
      χ y * chartWordDeriv [planeDir 1, planeDir 0] φ y := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hχ0 : ContDiff ℝ 1 (chartWordDeriv [planeDir 0] χ) :=
    (hχ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hφ0 : ContDiff ℝ 1 (chartWordDeriv [planeDir 0] φ) :=
    (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have heq : chartWordDeriv [planeDir 0] (fun z => χ z * φ z) =
      fun z => chartWordDeriv [planeDir 0] χ z * φ z + χ z * chartWordDeriv [planeDir 0] φ z :=
    funext fun z => chartWordDeriv_mul_step hχ1 hφ1 (planeDir 0) z
  show fderiv ℝ (chartWordDeriv [planeDir 0] (fun z => χ z * φ z)) y (planeDir 1) = _
  rw [heq, fderiv_add ((hχ0.mul hφ1).differentiable le_rfl y)
    ((hχ1.mul hφ0).differentiable le_rfl y)]
  simp only [ContinuousLinearMap.add_apply]
  have t1 := chartWordDeriv_mul_step hχ0 hφ1 (planeDir 1) y
  have t2 := chartWordDeriv_mul_step hχ1 hφ0 (planeDir 1) y
  change chartWordDeriv [planeDir 1] (fun z => chartWordDeriv [planeDir 0] χ z * φ z) y +
    chartWordDeriv [planeDir 1] (fun z => χ z * chartWordDeriv [planeDir 0] φ z) y = _
  rw [t1, t2]
  simp only [chartWordDeriv]
  ring

private theorem abs_le_local_L1_bound {x₀ : PlaneCoord} {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 0 < M ∧ ∀ (φ : PlaneCoord → ℝ), (∀ m : ℕ, ContDiff ℝ m φ) →
      ∀ x ∈ ball x₀ r,
        |φ x| ≤ M * (∫ y in ball x₀ (2 * r), |φ y| ∂volume +
          ∫ y in ball x₀ (2 * r), |chartWordDeriv [planeDir 0] φ y| ∂volume +
          ∫ y in ball x₀ (2 * r), |chartWordDeriv [planeDir 1] φ y| ∂volume +
          ∫ y in ball x₀ (2 * r), |chartWordDeriv [planeDir 1, planeDir 0] φ y| ∂volume) := by
  let b : ContDiffBump x₀ := ⟨r, 3 / 2 * r, hr, by linarith⟩
  have hb_cd : ∀ m : ℕ, ContDiff ℝ m b := fun _ => b.contDiff
  have hb_supp : HasCompactSupport (b : PlaneCoord → ℝ) := b.hasCompactSupport
  have hb_tsupp : tsupport (b : PlaneCoord → ℝ) ⊆ ball x₀ (2 * r) := by
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (show b.rOut < 2 * r by dsimp [b]; linarith)
  have hcs_raw : ∀ (w : List PlaneCoord), HasCompactSupport (chartWordDeriv w b) := by
    intro w
    induction w with
    | nil => exact hb_supp
    | cons v w ih => exact (ih.fderiv ℝ).comp_left (g := fun L => L v) rfl
  have hbd : ∀ (w : List PlaneCoord), ∃ C : ℝ, ∀ y, |chartWordDeriv w b y| ≤ C := by
    intro w
    have hcont : Continuous (fun y => |chartWordDeriv w b y|) :=
      (chartWordDeriv_smooth hb_cd w 0).continuous.abs
    have hcs : HasCompactSupport (fun y => |chartWordDeriv w b y|) :=
      (hcs_raw w).comp_left abs_zero
    obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
    exact ⟨C, fun y => by simpa [Real.norm_eq_abs, abs_abs] using hC y⟩
  obtain ⟨C0, hC0⟩ := hbd []
  obtain ⟨C1, hC1⟩ := hbd [planeDir 0]
  obtain ⟨C2, hC2⟩ := hbd [planeDir 1]
  obtain ⟨C12, hC12⟩ := hbd [planeDir 1, planeDir 0]
  set M : ℝ := max 1 (max C0 (max C1 (max C2 C12)))
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hM0 : ∀ y, |b y| ≤ M := fun y => (hC0 y).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM1 : ∀ y, |chartWordDeriv [planeDir 0] b y| ≤ M := fun y =>
    (hC1 y).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hM2 : ∀ y, |chartWordDeriv [planeDir 1] b y| ≤ M := fun y =>
    (hC2 y).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _))
  have hM12 : ∀ y, |chartWordDeriv [planeDir 1, planeDir 0] b y| ≤ M := fun y =>
    (hC12 y).trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _))
  refine ⟨M, hMpos, fun φ hφ x hx => ?_⟩
  have hbx : b x = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hx)
  set v : PlaneCoord → ℝ := fun z => b z * φ z
  have hv2 : ContDiff ℝ 2 v := (hb_cd 2).mul (hφ 2)
  have hvc : HasCompactSupport v := hb_supp.mul_right
  have hvx : |φ x| = |v x| := by simp [v, hbx]
  rw [hvx]
  refine (abs_le_integral_mixed_partial hv2 hvc x).trans ?_
  set V₁ : Set PlaneCoord := ball x₀ (2 * r)
  have hV₁_meas : MeasurableSet V₁ := isOpen_ball.measurableSet
  have htsupp_v10 : tsupport (chartWordDeriv [planeDir 1, planeDir 0] v) ⊆ V₁ := by
    have h1 : tsupport (chartWordDeriv [planeDir 1, planeDir 0] v) ⊆
        tsupport (chartWordDeriv [planeDir 0] v) :=
      tsupport_fderiv_apply_subset (chartWordDeriv [planeDir 0] v) (planeDir 1)
    have h2 : tsupport (chartWordDeriv [planeDir 0] v) ⊆ tsupport v :=
      tsupport_fderiv_apply_subset v (planeDir 0)
    exact (h1.trans h2).trans ((tsupport_mul_subset_left (f := (b : PlaneCoord → ℝ))).trans hb_tsupp)
  have hint_eq : ∫ y, |chartWordDeriv [planeDir 1, planeDir 0] v y| ∂volume =
      ∫ y in V₁, |chartWordDeriv [planeDir 1, planeDir 0] v y| ∂volume := by
    rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_ae_diff_eq_zero MeasurableSet.univ.nullMeasurableSet
      (subset_univ V₁) ?_
    refine Eventually.of_forall fun y hy => ?_
    have hnot : y ∉ tsupport (chartWordDeriv [planeDir 1, planeDir 0] v) :=
      fun hm => hy.2 (htsupp_v10 hm)
    simp [image_eq_zero_of_nmem_tsupport hnot]
  rw [hint_eq]
  have hint_w : ∀ w : List PlaneCoord,
      IntegrableOn (fun y => |chartWordDeriv w φ y|) V₁ volume := fun w =>
    ((chartWordDeriv_smooth hφ w 0).continuous.abs.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ (2 * r))).mono_set ball_subset_closedBall
  have hint_lhs : IntegrableOn (fun y => |chartWordDeriv [planeDir 1, planeDir 0] v y|) V₁ volume :=
    ((chartWordDeriv_smooth (fun m => (hb_cd m).mul (hφ m)) [planeDir 1, planeDir 0]
      0).continuous.abs.continuousOn.integrableOn_compact (isCompact_closedBall x₀ (2 * r))).mono_set
      ball_subset_closedBall
  have hpt : ∀ y, |chartWordDeriv [planeDir 1, planeDir 0] v y| ≤
      M * (|φ y| + |chartWordDeriv [planeDir 0] φ y| +
        |chartWordDeriv [planeDir 1] φ y| + |chartWordDeriv [planeDir 1, planeDir 0] φ y|) := by
    intro y
    rw [chartWordDeriv_mul_mixed (hb_cd 2) (hφ 2) y]
    have h1 := abs_add_le
      (chartWordDeriv [planeDir 1, planeDir 0] b y * φ y +
        chartWordDeriv [planeDir 0] b y * chartWordDeriv [planeDir 1] φ y +
        chartWordDeriv [planeDir 1] b y * chartWordDeriv [planeDir 0] φ y)
      (b y * chartWordDeriv [planeDir 1, planeDir 0] φ y)
    have h2 := abs_add_le
      (chartWordDeriv [planeDir 1, planeDir 0] b y * φ y +
        chartWordDeriv [planeDir 0] b y * chartWordDeriv [planeDir 1] φ y)
      (chartWordDeriv [planeDir 1] b y * chartWordDeriv [planeDir 0] φ y)
    have h3 := abs_add_le
      (chartWordDeriv [planeDir 1, planeDir 0] b y * φ y)
      (chartWordDeriv [planeDir 0] b y * chartWordDeriv [planeDir 1] φ y)
    simp only [abs_mul] at h1 h2 h3
    have hb0 := mul_le_mul_of_nonneg_right (hM12 y) (abs_nonneg (φ y))
    have hb1 := mul_le_mul_of_nonneg_right (hM1 y) (abs_nonneg (chartWordDeriv [planeDir 1] φ y))
    have hb2 := mul_le_mul_of_nonneg_right (hM2 y) (abs_nonneg (chartWordDeriv [planeDir 0] φ y))
    have hb3 := mul_le_mul_of_nonneg_right (hM0 y)
      (abs_nonneg (chartWordDeriv [planeDir 1, planeDir 0] φ y))
    linarith
  have h0_int : IntegrableOn (fun y => |φ y|) V₁ volume := hint_w []
  have h1_int : IntegrableOn (fun y => |chartWordDeriv [planeDir 0] φ y|) V₁ volume :=
    hint_w [planeDir 0]
  have h2_int : IntegrableOn (fun y => |chartWordDeriv [planeDir 1] φ y|) V₁ volume :=
    hint_w [planeDir 1]
  have h12_int : IntegrableOn (fun y => |chartWordDeriv [planeDir 1, planeDir 0] φ y|) V₁ volume :=
    hint_w [planeDir 1, planeDir 0]
  have h01_int : IntegrableOn (fun y => |φ y| + |chartWordDeriv [planeDir 0] φ y|) V₁ volume :=
    h0_int.add h1_int
  have h012_int : IntegrableOn (fun y => |φ y| + |chartWordDeriv [planeDir 0] φ y| +
      |chartWordDeriv [planeDir 1] φ y|) V₁ volume :=
    h01_int.add h2_int
  have hint_rhs : IntegrableOn (fun y => M * (|φ y| + |chartWordDeriv [planeDir 0] φ y| +
      |chartWordDeriv [planeDir 1] φ y| + |chartWordDeriv [planeDir 1, planeDir 0] φ y|)) V₁ volume :=
    (h012_int.add h12_int).const_mul M
  refine (setIntegral_mono_on hint_lhs hint_rhs hV₁_meas fun y _ => hpt y).trans_eq ?_
  rw [integral_mul_left,
    integral_add h012_int h12_int,
    integral_add h01_int h2_int,
    integral_add h0_int h1_int]

/-! ### 6. Operator norm of `iteratedFDeriv` bounded by coordinate word derivatives -/

private theorem multilinear_abs_le_sum_planeDir :
    ∀ (j : ℕ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin j => PlaneCoord) ℝ)
      (m : Fin j → PlaneCoord),
      |T m| ≤ (∑ w : Fin j → Fin 2, |T (fun p => planeDir (w p))|) * ∏ p : Fin j, ‖m p‖
  | 0, T, m => by
      rw [Fin.prod_univ_zero, mul_one]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact le_of_eq (congrArg (fun f => |T f|) (funext fun p => p.elim0))
  | j + 1, T, m => by
      have hm0 : m 0 = (m 0 0) • planeDir 0 + (m 0 1) • planeDir 1 := (planePt_self (m 0)).symm
      let T0 : ContinuousMultilinearMap ℝ (fun _ : Fin j => PlaneCoord) ℝ :=
        T.curryLeft (planeDir 0)
      let T1 : ContinuousMultilinearMap ℝ (fun _ : Fin j => PlaneCoord) ℝ :=
        T.curryLeft (planeDir 1)
      have hTm : T m = (m 0 0) * T0 (Fin.tail m) + (m 0 1) * T1 (Fin.tail m) := by
        have h1 : T m = T.curryLeft (m 0) (Fin.tail m) := by
          simp [ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]
        have hlin : T.curryLeft (m 0) = (m 0 0) • T0 + (m 0 1) • T1 := by
          calc T.curryLeft (m 0)
              = T.curryLeft ((m 0 0) • planeDir 0 + (m 0 1) • planeDir 1) :=
                congrArg T.curryLeft hm0
            _ = (m 0 0) • T0 + (m 0 1) • T1 := by
                rw [map_add, _root_.map_smul, _root_.map_smul]
        rw [h1, hlin]
        simp [smul_eq_mul]
      have ih0 := multilinear_abs_le_sum_planeDir j T0 (Fin.tail m)
      have ih1 := multilinear_abs_le_sum_planeDir j T1 (Fin.tail m)
      have h0 : |m 0 0| ≤ ‖m 0‖ := norm_ge_abs_coord (m 0) 0
      have h1 : |m 0 1| ≤ ‖m 0‖ := norm_ge_abs_coord (m 0) 1
      have hprod : ∏ p : Fin (j + 1), ‖m p‖ = ‖m 0‖ * ∏ p : Fin j, ‖Fin.tail m p‖ :=
        Fin.prod_univ_succ (fun p => ‖m p‖)
      have hsum : ∑ w : Fin (j + 1) → Fin 2, |T (fun p => planeDir (w p))| =
          (∑ w : Fin j → Fin 2, |T0 (fun p => planeDir (w p))|) +
          (∑ w : Fin j → Fin 2, |T1 (fun p => planeDir (w p))|) := by
        let e : (Fin 2 × (Fin j → Fin 2)) ≃ (Fin (j + 1) → Fin 2) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun w => (w 0, Fin.tail w)
            left_inv := fun ⟨d, w⟩ => by
              ext <;> simp
            right_inv := fun w => Fin.cons_self_tail w }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two]
        congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
        · simp only [e, Equiv.coe_fn_mk, T0, ContinuousMultilinearMap.curryLeft_apply]
          exact congrArg (fun f => |T f|) (funext fun p => Fin.cases rfl (fun _ => rfl) p)
        · simp only [e, Equiv.coe_fn_mk, T1, ContinuousMultilinearMap.curryLeft_apply]
          exact congrArg (fun f => |T f|) (funext fun p => Fin.cases rfl (fun _ => rfl) p)
      rw [hTm, hprod, hsum]
      calc |(m 0 0) * T0 (Fin.tail m) + (m 0 1) * T1 (Fin.tail m)|
          ≤ |m 0 0| * |T0 (Fin.tail m)| + |m 0 1| * |T1 (Fin.tail m)| :=
            (abs_add_le _ _).trans_eq (by simp only [abs_mul])
        _ ≤ ‖m 0‖ * ((∑ w : Fin j → Fin 2, |T0 (fun p => planeDir (w p))|) *
              ∏ p : Fin j, ‖Fin.tail m p‖) +
            ‖m 0‖ * ((∑ w : Fin j → Fin 2, |T1 (fun p => planeDir (w p))|) *
              ∏ p : Fin j, ‖Fin.tail m p‖) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul h0 ih0 (abs_nonneg _) (norm_nonneg _)
            · exact mul_le_mul h1 ih1 (abs_nonneg _) (norm_nonneg _)
        _ = ((∑ w : Fin j → Fin 2, |T0 (fun p => planeDir (w p))|) +
              (∑ w : Fin j → Fin 2, |T1 (fun p => planeDir (w p))|)) *
              (‖m 0‖ * ∏ p : Fin j, ‖Fin.tail m p‖) := by ring

private theorem norm_iteratedFDeriv_le_sum_wordDeriv {h : PlaneCoord → ℝ}
    (hh : ∀ m : ℕ, ContDiff ℝ m h) (j : ℕ) (x : PlaneCoord) :
    ‖iteratedFDeriv ℝ j h x‖ ≤
      ∑ w : Fin j → Fin 2, |chartWordDeriv (List.ofFn (fun p => planeDir (w p))) h x| := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun m => ?_
  rw [Real.norm_eq_abs]
  have h1 := multilinear_abs_le_sum_planeDir j (iteratedFDeriv ℝ j h x) m
  refine h1.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [chartWordDeriv_ofFn h hh j (fun p => planeDir (w p)) x]

/-! ### 7. Local `C^l` regularity from `HasCovJet` with zero connection -/

private theorem integral_abs_eq_eLpNorm_one_toReal {V : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : IntegrableOn f V volume) :
    ∫ y in V, |f y| ∂volume = (eLpNorm f 1 (volume.restrict V)).toReal := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  have h1 : ENNReal.ofReal (∫ y in V, ‖f y‖ ∂volume) = ∫⁻ y in V, ‖f y‖ₑ ∂volume := by
    rw [ofReal_integral_norm_eq_lintegral_enorm hf]
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at h2
  simpa only [Real.norm_eq_abs] using h2

private theorem contDiffOn_of_hasCovJet_zero {ι : Type*} [Fintype ι] {k l : ℕ} (hlk : l + 2 ≤ k)
    {u : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hcont : ContinuousOn u (disk 2)) (hJ : HasCovJet (disk 2) 0 k u J) (i : ι) :
    ContDiffOn ℝ l (fun z => u z i) (disk 2) := by
  set f : PlaneCoord → ℝ := fun z => u z i
  have hfc : ContinuousOn f (disk 2) := (continuous_apply i).comp_continuousOn hcont
  have hdisk2 : IsOpen (disk 2) := Metric.isOpen_ball
  have hweak_all : ∀ w : List (Fin 2), w.length ≤ k →
      chartWeakDerivWord (disk 2) (w.map planeDir) f (fun z => J w z i) := fun w hw =>
    chartWeakCovWord_zero_to_weakDerivWord w (hJ w hw) i
  intro x₀ hx₀
  obtain ⟨R, hRpos, hRball⟩ := Metric.isOpen_iff.1 hdisk2 x₀ hx₀
  set r : ℝ := R / 4
  have hr : 0 < r := by positivity
  set V : Set PlaneCoord := ball x₀ r
  set V₁ : Set PlaneCoord := ball x₀ (2 * r)
  set V₂ : Set PlaneCoord := ball x₀ (3 * r)
  have hV : IsOpen V := isOpen_ball
  have hV₁ : IsOpen V₁ := isOpen_ball
  have hV₂ : IsOpen V₂ := isOpen_ball
  have h3r_lt : 3 * r < R := by dsimp [r]; linarith
  have hV₂_sub : V₂ ⊆ disk 2 := (ball_subset_ball h3r_lt.le).trans hRball
  have hclV₂_sub : closure V₂ ⊆ disk 2 :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball h3r_lt).trans hRball)
  have hVV₂ : IsChartRelCompact V V₂ :=
    ⟨(isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith : r < 3 * r))⟩
  have hV₁V₂ : IsChartRelCompact V₁ V₂ :=
    ⟨(isCompact_closedBall x₀ (2 * r)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith : 2 * r < 3 * r))⟩
  have hV₁_sub_V₂ : V₁ ⊆ V₂ := ball_subset_ball (by linarith)
  have hfc_V₂ : ContinuousOn f V₂ := hfc.mono hV₂_sub
  have hFli_V₂ : LocallyIntegrableOn f V₂ volume := hfc_V₂.locallyIntegrableOn hV₂.measurableSet
  have hweak_V₂ : ∀ w : List (Fin 2), w.length ≤ k →
      chartWeakDerivWord V₂ (w.map planeDir) f (fun z => J w z i) := fun w hw =>
    chartWeakDerivWord_mono_open hdisk2 hV₂ hV₂_sub (w.map planeDir) (hweak_all w hw)
  have hmemL1 : ∀ w : List (Fin 2), w.length ≤ k →
      Memℒp (fun z => J w z i) 1 (volume.restrict V₂) := by
    intro w hw
    have hli := locallyIntegrableOn_of_chartWeakDerivWord hdisk2 hfc (w.map planeDir)
      (hweak_all w hw)
    have hint_cl : IntegrableOn (fun z => J w z i) (closure V₂) volume :=
      hli.integrableOn_compact_subset hclV₂_sub
        ((isCompact_closedBall x₀ (3 * r)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall)
    exact memℒp_one_iff_integrable.2 (hint_cl.mono_set subset_closure)
  obtain ⟨M, hMpos, hMbound⟩ := abs_le_local_L1_bound (x₀ := x₀) hr
  obtain ⟨δ, hδ, _, ε₁, hε₁, hball₁⟩ := exists_radius hV₂ hV₁V₂
  obtain ⟨_, _, _, hconv0⟩ := mollify_chartWordDeriv V₂ hV₂ 0 f (contDiffOn_zero.2 hfc_V₂) V hV hVV₂
  let seq : ℕ → ℝ := fun n => ε₁ / (n + 2 : ℝ)
  have hseq_pos : ∀ n, 0 < seq n := fun n => div_pos hε₁ (by positivity)
  have hseq_lt : ∀ n, seq n < ε₁ := fun n => by
    dsimp [seq]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hseq_tend : Tendsto seq atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hseq_pos)
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  let uSeq : ℕ → PlaneCoord → ℝ := fun n => mollify V₂ (seq n) f
  have hu_sm : ∀ (n m : ℕ), ContDiff ℝ m (uSeq n) := fun n m =>
    mollify_contDiff V₂ hV₂ (seq n) (hseq_pos n) f hFli_V₂ m
  have hu_pt : ∀ y ∈ V, Tendsto (fun n => uSeq n y) atTop (𝓝 (f y)) := by
    intro y hy
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have h1 := hconv0 [] (by simp) η hη
    filter_upwards [hseq_tend.eventually h1] with n hn
    rw [Real.dist_eq]
    exact hn y (subset_closure hy)
  have hmoll_w : ∀ (n : ℕ) (w : List (Fin 2)), w.length ≤ k → ∀ z ∈ V₁,
      chartWordDeriv (w.map planeDir) (uSeq n) z = mollify V₂ (seq n) (fun y => J w y i) z := by
    intro n w hw z hz
    refine mollify_word hV₂ (hseq_pos n) hV₁ (fun y hy => ?_) (w.map planeDir) f
      (fun y => J w y i) (hweak_V₂ w hw) z hz
    exact (hball₁ (seq n) ⟨hseq_pos n, hseq_lt n⟩ y
      (self_subset_thickening (by positivity) _ (subset_closure hy))).trans inter_subset_left
  have hC_unif : ∀ j ≤ l, ∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y ∈ V,
      ‖iteratedFDeriv ℝ j (uSeq m) y - iteratedFDeriv ℝ j (uSeq n) y‖ < η := by
    intro j hj η hη
    set K2 : ℝ := ((2 ^ j : ℕ) : ℝ)
    have hK2 : 0 < K2 := by positivity
    set τ : ℝ := η / (16 * M * K2)
    have hτ : 0 < τ := div_pos hη (by positivity)
    have hword_L1 : ∀ (w : List (Fin 2)), w.length ≤ k →
        ∃ Nw : ℕ, ∀ n ≥ Nw,
          eLpNorm (fun z => mollify V₂ (seq n) (fun y => J w y i) z - J w z i) 1
            (volume.restrict V₂) < ENNReal.ofReal τ := by
      intro w hw
      have ht := (mollify_tendsto_L1 V₂ hV₂ (fun y => J w y i) (hmemL1 w hw)).comp hseq_tend
      have hmem : Set.Iio (ENNReal.ofReal τ) ∈ 𝓝 (0 : ℝ≥0∞) :=
        Iio_mem_nhds (ENNReal.ofReal_pos.2 hτ)
      exact Filter.eventually_atTop.1 (ht.eventually hmem)
    have hword_int : ∀ (w : List (Fin 2)), w.length ≤ k →
        ∃ Nw : ℕ, ∀ m ≥ Nw, ∀ n ≥ Nw,
          ∫ z in V₁, |chartWordDeriv (w.map planeDir) (fun y => uSeq m y - uSeq n y) z| ∂volume ≤
            2 * τ := by
      intro w hw
      obtain ⟨Nw, hNw⟩ := hword_L1 w hw
      refine ⟨Nw, fun m hm n hn => ?_⟩
      have hdiff_sm : ∀ r : ℕ, ContDiff ℝ r (fun y => uSeq m y - uSeq n y) := fun r =>
        (hu_sm m r).sub (hu_sm n r)
      have hint_diff : IntegrableOn
          (chartWordDeriv (w.map planeDir) (fun y => uSeq m y - uSeq n y)) V₁ volume :=
        ((chartWordDeriv_smooth hdiff_sm (w.map planeDir)
          0).continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall x₀ (2 * r))).mono_set ball_subset_closedBall
      rw [integral_abs_eq_eLpNorm_one_toReal hint_diff]
      have hae : chartWordDeriv (w.map planeDir) (fun y => uSeq m y - uSeq n y)
          =ᵐ[volume.restrict V₁]
          fun z => (mollify V₂ (seq m) (fun y => J w y i) z - J w z i) -
            (mollify V₂ (seq n) (fun y => J w y i) z - J w z i) := by
        refine (ae_restrict_iff' hV₁.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
        rw [chartWordDeriv_sub_of_smooth (hu_sm m) (hu_sm n), hmoll_w m w hw z hz,
          hmoll_w n w hw z hz]
        ring
      have hli_w : LocallyIntegrableOn (fun y => J w y i) V₂ volume :=
        locallyIntegrableOn_of_locallyIntegrable_restrict ((hmemL1 w hw).locallyIntegrable le_rfl)
      have hm1 : AEStronglyMeasurable (fun z => mollify V₂ (seq m) (fun y => J w y i) z - J w z i)
          (volume.restrict V₁) :=
        ((mollify_contDiff V₂ hV₂ (seq m) (hseq_pos m) _ hli_w 0).continuous.aestronglyMeasurable).sub
          ((hmemL1 w hw).1.mono_measure (Measure.restrict_mono hV₁_sub_V₂ le_rfl))
      have hm2 : AEStronglyMeasurable (fun z => mollify V₂ (seq n) (fun y => J w y i) z - J w z i)
          (volume.restrict V₁) :=
        ((mollify_contDiff V₂ hV₂ (seq n) (hseq_pos n) _ hli_w 0).continuous.aestronglyMeasurable).sub
          ((hmemL1 w hw).1.mono_measure (Measure.restrict_mono hV₁_sub_V₂ le_rfl))
      have he : eLpNorm (chartWordDeriv (w.map planeDir) (fun y => uSeq m y - uSeq n y)) 1
          (volume.restrict V₁) ≤ ENNReal.ofReal (2 * τ) := by
        rw [eLpNorm_congr_ae hae]
        refine (eLpNorm_sub_le hm1 hm2 le_rfl).trans ?_
        have hb1 : eLpNorm (fun z => mollify V₂ (seq m) (fun y => J w y i) z - J w z i) 1
            (volume.restrict V₁) ≤ ENNReal.ofReal τ :=
          (eLpNorm_mono_measure _ (Measure.restrict_mono hV₁_sub_V₂ le_rfl)).trans (hNw m hm).le
        have hb2 : eLpNorm (fun z => mollify V₂ (seq n) (fun y => J w y i) z - J w z i) 1
            (volume.restrict V₁) ≤ ENNReal.ofReal τ :=
          (eLpNorm_mono_measure _ (Measure.restrict_mono hV₁_sub_V₂ le_rfl)).trans (hNw n hn).le
        calc _ ≤ ENNReal.ofReal τ + ENNReal.ofReal τ := add_le_add hb1 hb2
          _ = ENNReal.ofReal (2 * τ) := by rw [← ENNReal.ofReal_add hτ.le hτ.le]; ring_nf
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
      rwa [ENNReal.toReal_ofReal (by positivity)] at hto
    have hfin : ∀ w : Fin j → Fin 2, ∃ Nw : ℕ, ∀ m ≥ Nw, ∀ n ≥ Nw, ∀ y ∈ V,
        |chartWordDeriv (List.ofFn (fun p => planeDir (w p)))
          (fun z => uSeq m z - uSeq n z) y| ≤ 8 * M * τ := by
      intro w
      set wl : List (Fin 2) := List.ofFn w
      have hlen0 : wl.length ≤ k := by simp [wl]; omega
      have hlen1 : (0 :: wl).length ≤ k := by simp [wl]; omega
      have hlen2 : (1 :: wl).length ≤ k := by simp [wl]; omega
      have hlen12 : (1 :: 0 :: wl).length ≤ k := by simp [wl]; omega
      obtain ⟨N0, hN0⟩ := hword_int wl hlen0
      obtain ⟨N1, hN1⟩ := hword_int (0 :: wl) hlen1
      obtain ⟨N2, hN2⟩ := hword_int (1 :: wl) hlen2
      obtain ⟨N12, hN12⟩ := hword_int (1 :: 0 :: wl) hlen12
      refine ⟨max (max N0 N1) (max N2 N12), fun m hm n hn y hy => ?_⟩
      have hm0 : N0 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
      have hn0 : N0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hm1 : N1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
      have hn1 : N1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hm2 : N2 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      have hn2 : N2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hm12 : N12 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
      have hn12 : N12 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hdiff_sm : ∀ r : ℕ, ContDiff ℝ r (fun z => uSeq m z - uSeq n z) := fun r =>
        (hu_sm m r).sub (hu_sm n r)
      have hmap : List.ofFn (fun p => planeDir (w p)) = wl.map planeDir := by
        simp [wl, List.map_ofFn, Function.comp_def]
      rw [hmap]
      have hb := hMbound (chartWordDeriv (wl.map planeDir) (fun z => uSeq m z - uSeq n z))
        (chartWordDeriv_smooth hdiff_sm (wl.map planeDir)) y hy
      have hI0 := hN0 m hm0 n hn0
      have hI1 : ∫ z in V₁, |chartWordDeriv [planeDir 0]
          (chartWordDeriv (wl.map planeDir) (fun z => uSeq m z - uSeq n z)) z| ∂volume ≤ 2 * τ :=
        hN1 m hm1 n hn1
      have hI2 : ∫ z in V₁, |chartWordDeriv [planeDir 1]
          (chartWordDeriv (wl.map planeDir) (fun z => uSeq m z - uSeq n z)) z| ∂volume ≤ 2 * τ :=
        hN2 m hm2 n hn2
      have hI12 : ∫ z in V₁, |chartWordDeriv [planeDir 1, planeDir 0]
          (chartWordDeriv (wl.map planeDir) (fun z => uSeq m z - uSeq n z)) z| ∂volume ≤ 2 * τ :=
        hN12 m hm12 n hn12
      calc _ ≤ M * (2 * τ + 2 * τ + 2 * τ + 2 * τ) :=
            hb.trans (mul_le_mul_of_nonneg_left (by linarith) hMpos.le)
        _ = 8 * M * τ := by ring
    choose Nw hNw using hfin
    refine ⟨Finset.univ.sup Nw, fun m hm n hn y hy => ?_⟩
    have hdiff_sm : ∀ r : ℕ, ContDiff ℝ r (fun z => uSeq m z - uSeq n z) := fun r =>
      (hu_sm m r).sub (hu_sm n r)
    rw [← iteratedFDeriv_sub_of_smooth (hu_sm m) (hu_sm n) j y]
    refine (norm_iteratedFDeriv_le_sum_wordDeriv hdiff_sm j y).trans_lt ?_
    have hsum_le : ∑ w : Fin j → Fin 2,
        |chartWordDeriv (List.ofFn (fun p => planeDir (w p)))
          (fun z => uSeq m z - uSeq n z) y| ≤
        ∑ _w : Fin j → Fin 2, (8 * M * τ) := by
      refine Finset.sum_le_sum fun w _ => ?_
      exact hNw w m (le_trans (Finset.le_sup (Finset.mem_univ w)) hm)
        n (le_trans (Finset.le_sup (Finset.mem_univ w)) hn) y hy
    refine hsum_le.trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    have hval : K2 * (8 * M * τ) = η / 2 := by
      dsimp [τ]
      field_simp [hMpos.ne', hK2.ne']
      ring
    linarith [hval]
  have hcdV : ContDiffOn ℝ l f V :=
    contDiffOn_of_uniform_cauchy hV l uSeq f (fun n => (hu_sm n l).contDiffOn) hu_pt hC_unif
  exact (hcdV.contDiffAt (hV.mem_nhds (mem_ball_self hr))).contDiffWithinAt

/-! ### 8. Main theorem -/

theorem proved : BufferRegular := by
  intro n k _hk u a hcomp l hlk
  rcases hcomp with ⟨hcont, J, hJ, _⟩
  rw [contDiffOn_pi]
  intro i
  exact contDiffOn_of_hasCovJet_zero hlk hcont hJ i

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Buffer.Basic
end
