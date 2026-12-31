import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

/-!
Classical derivatives as weak derivatives on `PlaneCoord` (`C^k ↪ W^{k, p}` on relatively compact
open subsets), for `XT3_GW_REG_CHANGE_DOWN_INCL`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel

private def planeSwap (i : Fin 2) : PlaneCoord ≃ᵐ ℝ × ℝ :=
  let e : PlaneCoord ≃ᵐ (Fin 2 → ℝ) := EuclideanSpace.measurableEquiv (Fin 2)
  let f : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    if i = 0 then (MeasurableEquiv.finTwoArrow (α := ℝ))
    else (MeasurableEquiv.finTwoArrow (α := ℝ)).trans (MeasurableEquiv.prodComm)
  e.trans f

private theorem volume_preserving_planeSwap (i : Fin 2) :
    MeasurePreserving (planeSwap i) volume volume := by
  have h1 : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin 2)) volume volume :=
    EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)
  unfold planeSwap
  split_ifs
  · exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp h1
  · exact (Measure.measurePreserving_swap).comp
      ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp h1)

private theorem planeSwap_symm_add (i : Fin 2) (t y : ℝ) :
    (planeSwap i).symm (t, y) = t • planeDir i + y • planeDir (1 - i) := by
  fin_cases i <;>
  · ext j
    fin_cases j <;>
      simp [planeSwap, planeDir, EuclideanSpace.single_apply, MeasurableEquiv.finTwoArrow,
        MeasurableEquiv.piFinTwo, EuclideanSpace.measurableEquiv] <;>
      rfl

private theorem integral_fderiv_planeDir_eq_zero {g : PlaneCoord → ℝ}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (i : Fin 2) :
    ∫ x : PlaneCoord, fderiv ℝ g x (planeDir i) ∂volume = 0 := by
  have hmp := volume_preserving_planeSwap i
  have hmps : MeasurePreserving (planeSwap i).symm volume volume := hmp.symm (planeSwap i)
  have hint : Integrable (fun x => fderiv ℝ g x (planeDir i)) volume := by
    refine ((hg.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport ?_
    exact hsupp.fderiv_apply ℝ (planeDir i)
  rw [← hmps.integral_comp']
  have hint2 : Integrable (fun p : ℝ × ℝ => fderiv ℝ g ((planeSwap i).symm p) (planeDir i))
      (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using
      (hmps.integrable_comp_emb (planeSwap i).symm.measurableEmbedding).2 hint
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint2]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  let h : ℝ → ℝ := fun t => g ((planeSwap i).symm (t, y))
  have hline : ∀ t : ℝ, (planeSwap i).symm (t, y) = t • planeDir i + y • planeDir (1 - i) :=
    fun t => planeSwap_symm_add i t y
  have hderiv : ∀ t : ℝ, HasDerivAt h (fderiv ℝ g ((planeSwap i).symm (t, y)) (planeDir i)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s • planeDir i + y • planeDir (1 - i)) (planeDir i) t := by
      simpa using ((hasDerivAt_id t).smul_const (planeDir i)).add_const (y • planeDir (1 - i))
    have h2 : HasFDerivAt g (fderiv ℝ g ((planeSwap i).symm (t, y))) ((planeSwap i).symm (t, y)) :=
      (hg.differentiable le_rfl _).hasFDerivAt
    have h3 := h2.comp_hasDerivAt t (by simpa only [← hline] using h1)
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [h, hline])
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : PlaneCoord)
  set M := max R 0 + |y| + 1 with hM
  have hzero : ∀ t : ℝ, M ≤ |t| → h t = 0 := by
    intro t ht
    apply image_eq_zero_of_nmem_tsupport (f := g)
    intro hmem
    have hb := hR hmem
    rw [mem_closedBall_zero_iff] at hb
    have hnorm : |t| ≤ ‖(planeSwap i).symm (t, y)‖ + |y| := by
      have h1 : ‖t • planeDir i‖ ≤ ‖(planeSwap i).symm (t, y)‖ + ‖y • planeDir (1 - i)‖ := by
        rw [hline t]
        have := norm_sub_le (t • planeDir i + y • planeDir (1 - i)) (y • planeDir (1 - i))
        simpa using this
      have hpd : ∀ j : Fin 2, ‖planeDir j‖ = 1 := fun j => by
        simp [planeDir, EuclideanSpace.norm_single]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hpd, hpd,
        mul_one, mul_one] at h1
      exact h1
    have hle : R ≤ max R 0 := le_max_left _ _
    linarith
  have hsupp_h : ∀ t ∉ Set.Icc (-M) M, fderiv ℝ g ((planeSwap i).symm (t, y)) (planeDir i) = 0 := by
    intro t ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    have hgt : M < |t| := by
      rcases ht with h1 | h2
      · rw [abs_of_neg (by linarith [le_max_right R 0, abs_nonneg y])]; linarith
      · rw [abs_of_pos (by linarith [le_max_right R 0, abs_nonneg y])]; linarith
    have hev : h =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
      exact hzero s hs.le
    rw [← (hderiv t).deriv, hev.deriv_eq, deriv_const]
  have hMpos : -M ≤ M := by linarith [le_max_right R 0, abs_nonneg y]
  dsimp only [Pi.zero_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_h,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hMpos]
  have hcont : Continuous (fun t => fderiv ℝ g ((planeSwap i).symm (t, y)) (planeDir i)) := by
    have hline_c : Continuous (fun t : ℝ => (planeSwap i).symm (t, y)) := by
      simp_rw [hline]
      exact (continuous_id.smul continuous_const).add continuous_const
    exact ((hg.continuous_fderiv le_rfl).comp hline_c).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _)]
  rw [hzero M (by rw [abs_of_pos (by linarith [le_max_right R 0, abs_nonneg y])]),
    hzero (-M) (by rw [abs_neg, abs_of_pos (by linarith [le_max_right R 0, abs_nonneg y])]),
    sub_self]

theorem chartWeakDeriv_of_contDiffOn {U : Set PlaneCoord} (hU : IsOpen U)
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ 1 f U) (i : Fin 2) :
    chartWeakDeriv U (planeDir i) f (fun x => fderiv ℝ f x (planeDir i)) := by
  have hfc : ContinuousOn f U := hf.continuousOn
  have hdf : ContinuousOn (fun x => fderiv ℝ f x (planeDir i)) U :=
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine ⟨hfc.locallyIntegrableOn hU.measurableSet, hdf.locallyIntegrableOn hU.measurableSet,
    fun φ ⟨hφ, hφc, hφs⟩ => ?_⟩
  classical
  set g : PlaneCoord → ℝ := fun x => if x ∈ U then f x * φ x else 0 with hgdef
  have hgsupp : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hφc fun x hx => ?_
    apply subset_tsupport φ
    intro h0
    apply hx
    simp only [hgdef, h0, mul_zero, ite_self]
  have hg1 : ContDiff ℝ 1 g := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · refine ((hf.contDiffAt (hU.mem_nhds hx)).mul (hφ 1).contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx] with y hy
      simp [hgdef, hy]
    · have h0 : φ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 fun h => hx (hφs h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [hgdef, hy]
  have hzero := integral_fderiv_planeDir_eq_zero hg1 hgsupp i
  have hts : ∀ x ∉ U, fderiv ℝ g x (planeDir i) = 0 := by
    intro x hx
    have h0 : φ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 fun h => hx (hφs h)
    have hg0 : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [h0] with y hy
      simp [hgdef, hy]
    rw [hg0.fderiv_eq, fderiv_const_apply]
    rfl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hts] at hzero
  have h1 : IntegrableOn (fun x => f x * fderiv ℝ φ x (planeDir i)) U volume := by
    have hdφ : IsChartTestFunction U (fun x => fderiv ℝ φ x (planeDir i)) := by
      have hs : tsupport (fun x => fderiv ℝ φ x (planeDir i)) ⊆ tsupport φ := by
        apply closure_minimal _ isClosed_closure
        intro x hx
        apply support_fderiv_subset ℝ
        intro h0
        exact hx (by simp [h0])
      exact ⟨fun m => ((hφ (m + 1)).fderiv_right (by exact_mod_cast le_rfl)).clm_apply
        contDiff_const, hφc.fderiv_apply ℝ (planeDir i), hs.trans hφs⟩
    exact hdφ.integrableOn_mul hU (hfc.locallyIntegrableOn hU.measurableSet)
  have h2 : IntegrableOn (fun x => fderiv ℝ f x (planeDir i) * φ x) U volume :=
    IsChartTestFunction.integrableOn_mul hU ⟨hφ, hφc, hφs⟩
      (hdf.locallyIntegrableOn hU.measurableSet)
  have heq : ∫ x in U, fderiv ℝ g x (planeDir i) =
      (∫ x in U, f x * fderiv ℝ φ x (planeDir i)) +
      ∫ x in U, fderiv ℝ f x (planeDir i) * φ x := by
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    have hev : g =ᶠ[𝓝 x] fun y => f y * φ y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp [hgdef, hy]
    rw [hev.fderiv_eq, fderiv_mul ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt le_rfl)
      ((hφ 1).differentiable le_rfl x)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  linarith

theorem chartWordDeriv_contDiffOn_and_weak {U W : Set PlaneCoord}
    (hU : IsOpen U) (hW : IsOpen W) (hWU : W ⊆ U) {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : ContDiffOn ℝ k f U) :
    ∀ w : List PlaneCoord, w.length ≤ k → (∀ v ∈ w, ∃ i : Fin 2, v = planeDir i) →
      ContDiffOn ℝ ((k - w.length : ℕ)) (chartWordDeriv w f) U ∧
      chartWeakDerivWord W w f (chartWordDeriv w f)
  | [], _, _ => ⟨by simpa [chartWordDeriv] using hf, EventuallyEq.rfl⟩
  | v :: w, hw, hdir => by
      have hw' : w.length ≤ k := le_trans (Nat.le_succ _) hw
      obtain ⟨hcd, hwk⟩ := chartWordDeriv_contDiffOn_and_weak hU hW hWU hf w hw'
        (fun u hu => hdir u (List.mem_cons_of_mem v hu))
      obtain ⟨i, rfl⟩ := hdir v (List.mem_cons_self v w)
      have hlen : (k - (planeDir i :: w).length : ℕ) + 1 = k - w.length := by
        simp only [List.length_cons] at hw ⊢
        omega
      have hcd1 : ContDiffOn ℝ 1 (chartWordDeriv w f) W := by
        refine (hcd.mono hWU).of_le ?_
        have : 1 ≤ k - w.length := by simp only [List.length_cons] at hw; omega
        exact_mod_cast this
      refine ⟨?_, ⟨chartWordDeriv w f, hwk, chartWeakDeriv_of_contDiffOn hW hcd1 i⟩⟩
      have hdf : ContDiffOn ℝ ((k - (planeDir i :: w).length : ℕ))
          (fderiv ℝ (chartWordDeriv w f)) U := by
        refine hcd.fderiv_of_isOpen hU ?_
        rw [← hlen]
        push_cast
        exact le_rfl
      exact hdf.clm_apply contDiffOn_const

theorem isChartSobolev_of_contDiffOn {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hWU : IsChartRelCompact W U) {k : ℕ} {p : ℝ≥0∞} (_hp : IsSobolevExponent p)
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ k f U) :
    IsChartSobolev W k p f ∧ ContinuousOn f W := by
  have hsub : W ⊆ U := subset_closure.trans hWU.2
  refine ⟨⟨fun ab => chartWordDeriv (chartDirectionWord ab) f, fun ab hab => ?_⟩,
    hf.continuousOn.mono hsub⟩
  have hlen : (chartDirectionWord ab).length ≤ k := by
    simp only [chartDirectionWord, List.length_append, List.length_replicate]
    simp only [chartMultiIndices, Finset.mem_filter] at hab
    exact hab.2
  have hdir : ∀ v ∈ chartDirectionWord ab, ∃ i : Fin 2, v = planeDir i := by
    intro v hv
    simp only [chartDirectionWord, List.mem_append, List.mem_replicate] at hv
    rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨hcd, hwk⟩ := chartWordDeriv_contDiffOn_and_weak hU hW hsub hf _ hlen hdir
  refine ⟨hwk, ?_⟩
  have hcont : ContinuousOn (chartWordDeriv (chartDirectionWord ab) f) (closure W) :=
    hcd.continuousOn.mono hWU.2
  obtain ⟨C, hC⟩ := hWU.1.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (chartWordDeriv (chartDirectionWord ab) f) (volume.restrict W) :=
    (hcont.mono subset_closure).aestronglyMeasurable hW.measurableSet
  have hfin : volume W < ⊤ := (measure_mono subset_closure).trans_lt hWU.1.measure_lt_top
  haveI : IsFiniteMeasure (volume.restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  exact Memℒp.of_bound hmeas C
    ((ae_restrict_iff' hW.measurableSet).2 (Eventually.of_forall fun x hx => hC x (subset_closure hx)))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
