import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.EllipticSobolevAux

/-!
Lifting the variable-coefficient interior `L^p` estimate `varJ_interior_smooth_lp_le` from smooth
functions on `ℝ × ℝ` to weak `W^{1, p}` functions on `EL.PlaneCoord` via Friedrichs mollification
(`EL.Impl.SobolevChartEmbedding.Mollifier`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

/-- Interior `W^{1, p}` a priori estimate for `∂₀ v + J(x) ∂₁ v` on `V ⋐ W ⋐ U ⊆ PlaneCoord`. -/
theorem crOp_interior_w1p {d : ℕ} {p : ℝ} (hp1 : 1 < p)
    {U V W : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVW : IsChartRelCompact V W)
    (hW : IsOpen W) (hWU : IsChartRelCompact W U)
    {J : PlaneCoord → Matrix (Fin d) (Fin d) ℝ}
    (hJ_cont : ContinuousOn J U) (hJ_sq : ∀ x ∈ U, J x * J x = -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v dv0 dv1 : PlaneCoord → Fin d → ℝ},
      (∀ j, Memℒp (fun x => v x j) (ENNReal.ofReal p) (volume.restrict U)) →
      (∀ j, Memℒp (fun x => dv0 x j) (ENNReal.ofReal p) (volume.restrict U)) →
      (∀ j, Memℒp (fun x => dv1 x j) (ENNReal.ofReal p) (volume.restrict U)) →
      (∀ j, chartWeakDeriv U (planeDir 0) (fun x => v x j) (fun x => dv0 x j)) →
      (∀ j, chartWeakDeriv U (planeDir 1) (fun x => v x j) (fun x => dv1 x j)) →
      (∑ j : Fin d, ((∫ x in V, |dv0 x j| ^ p) + (∫ x in V, |dv1 x j| ^ p))) ≤
        C * ((∑ j : Fin d, ∫ x in W, |dv0 x j + (J x).mulVec (dv1 x) j| ^ p) +
          (∑ j : Fin d, ∫ x in W, |v x j| ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ≥0∞ := ENNReal.ofReal p
  have hp_sob : IsSobolevExponent p' := ⟨by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp1, ENNReal.ofReal_lt_top⟩
  have hp_ge1 : (1 : ℝ≥0∞) ≤ p' := hp_sob.1.le
  -- Push U, V, W, J to ℝ × ℝ via planeToProd
  let U' : Set (ℝ × ℝ) := planeToProd.symm ⁻¹' U
  let V' : Set (ℝ × ℝ) := planeToProd.symm ⁻¹' V
  let W' : Set (ℝ × ℝ) := planeToProd.symm ⁻¹' W
  let J' : ℝ × ℝ → Matrix (Fin d) (Fin d) ℝ := fun q => J (planeToProd.symm q)
  have hV'o : IsOpen V' := hV.preimage planeToProd.symm.continuous
  have hW'o : IsOpen W' := hW.preimage planeToProd.symm.continuous
  have hclV' : closure V' = planeToProd.symm ⁻¹' closure V :=
    (planeToProd.symm.toHomeomorph.preimage_closure V).symm
  have hclW' : closure W' = planeToProd.symm ⁻¹' closure W :=
    (planeToProd.symm.toHomeomorph.preimage_closure W).symm
  have hV'c : IsCompact (closure V') := by
    rw [hclV']; exact planeToProd.symm.toHomeomorph.isCompact_preimage.mpr hVW.1
  have hW'c : IsCompact (closure W') := by
    rw [hclW']; exact planeToProd.symm.toHomeomorph.isCompact_preimage.mpr hWU.1
  have hV'W' : closure V' ⊆ W' := by rw [hclV']; exact preimage_mono hVW.2
  have hW'U' : closure W' ⊆ U' := by rw [hclW']; exact preimage_mono hWU.2
  have hJ'_cont : ContinuousOn J' U' := hJ_cont.comp planeToProd.symm.continuous.continuousOn (mapsTo_preimage _ _)
  have hJ'_sq : ∀ q ∈ U', J' q * J' q = -1 := fun q hq => hJ_sq _ hq
  obtain ⟨C, hC, hsmooth⟩ := varJ_interior_smooth_lp_le hp1 hV'o hV'c hV'W' hW'o hW'c hW'U' hJ'_cont hJ'_sq
  -- Uniform bound on J on closure W for L^p convergence of crOp
  have hJ_bd : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ closure W, ∀ j k : Fin d, |J x j k| ≤ M := by
    have h1 : ∀ j k : Fin d, ∃ Mjk : ℝ, ∀ x ∈ closure W, |J x j k| ≤ Mjk := fun j k => by
      have hc : ContinuousOn (fun x => J x j k) (closure W) :=
        ((continuous_apply k).comp (continuous_apply j : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => A j)).comp_continuousOn
          (hJ_cont.mono hWU.2)
      obtain ⟨Mjk, hMjk⟩ := hWU.1.exists_bound_of_continuousOn hc
      exact ⟨Mjk, fun x hx => by simpa only [Real.norm_eq_abs] using hMjk x hx⟩
    choose Mjk hMjk using h1
    let M : ℝ := 1 + ∑ j : Fin d, ∑ k : Fin d, max (Mjk j k) 0
    refine ⟨M, by
      have : 0 ≤ ∑ j : Fin d, ∑ k : Fin d, max (Mjk j k) 0 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
      dsimp only [M]; linarith, fun x hx j k => ?_⟩
    have hle : Mjk j k ≤ ∑ j' : Fin d, ∑ k' : Fin d, max (Mjk j' k') 0 :=
      (le_max_left _ _).trans <|
        (Finset.single_le_sum (f := fun k' => max (Mjk j k') 0) (fun _ _ => le_max_right _ _) (Finset.mem_univ k)).trans <|
        Finset.single_le_sum (f := fun j' => ∑ k' : Fin d, max (Mjk j' k') 0)
          (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _) (Finset.mem_univ j)
    have := hMjk j k x hx; dsimp only [M]; linarith
  obtain ⟨MJ, hMJ_pos, hMJ⟩ := hJ_bd
  obtain ⟨δ, hδ, _, ε₀, hε₀, hball⟩ := exists_radius hU hWU
  refine ⟨C, hC, fun {v dv0 dv1} hv hdv0 hdv1 hw0 hw1 => ?_⟩
  let vε : ℝ → PlaneCoord → Fin d → ℝ := fun ε x j => mollify U ε (fun y => v y j) x
  let d0ε : ℝ → PlaneCoord → Fin d → ℝ := fun ε x j => mollify U ε (fun y => dv0 y j) x
  let d1ε : ℝ → PlaneCoord → Fin d → ℝ := fun ε x j => mollify U ε (fun y => dv1 y j) x
  have hWsub : W ⊆ U := subset_closure.trans hWU.2
  have hVsubW : V ⊆ W := subset_closure.trans hVW.2
  have hVsubU : V ⊆ U := hVsubW.trans hWsub
  have hstep : ∀ ε ∈ Set.Ioo 0 ε₀,
      (∑ j : Fin d, ((∫ x in V, |d0ε ε x j| ^ p) + (∫ x in V, |d1ε ε x j| ^ p))) ≤
        C * ((∑ j : Fin d, ∫ x in W, |d0ε ε x j + (J x).mulVec (d1ε ε x) j| ^ p) +
          (∑ j : Fin d, ∫ x in W, |vε ε x j| ^ p)) := fun ε hε => by
    have hvε_cd : ContDiff ℝ 5 (vε ε) := by
      rw [contDiff_pi]; intro j
      exact mollify_contDiff U hU ε hε.1 (fun y => v y j) (hw0 j).1 5
    have hcomp_cd : ContDiff ℝ 5 (fun q : ℝ × ℝ => vε ε (planeToProd.symm q)) :=
      hvε_cd.comp planeToProd.symm.contDiff
    have hraw := hsmooth hcomp_cd
    have hchg : ∀ (S : Set PlaneCoord) (g : ℝ × ℝ → ℝ),
        ∫ q in planeToProd.symm ⁻¹' S, g q = ∫ x in S, g (planeToProd x) := fun S g => by
      have hpre : planeToProd ⁻¹' (planeToProd.symm ⁻¹' S) = S := by
        ext x; simp [planeToProd.symm_apply_apply]
      have h := volume_preserving_planeToProd.setIntegral_preimage_emb
        planeToProd.toHomeomorph.toMeasurableEquiv.measurableEmbedding g (planeToProd.symm ⁻¹' S)
      rw [hpre] at h; exact h.symm
    have hd0_eq : ∀ x ∈ W, ∀ j : Fin d,
        d1R (fun q => vε ε (planeToProd.symm q)) (planeToProd x) j = d0ε ε x j := fun x hx j => by
      rw [d1R_comp_planeToProd_symm hvε_cd x j]
      have hbx := (hball ε hε x (Metric.self_subset_thickening (by positivity) _ (subset_closure hx))).trans inter_subset_left
      exact mollify_deriv_step hU hε.1 (hw0 j) hbx
    have hd1_eq : ∀ x ∈ W, ∀ j : Fin d,
        d2R (fun q => vε ε (planeToProd.symm q)) (planeToProd x) j = d1ε ε x j := fun x hx j => by
      rw [d2R_comp_planeToProd_symm hvε_cd x j]
      have hbx := (hball ε hε x (Metric.self_subset_thickening (by positivity) _ (subset_closure hx))).trans inter_subset_left
      exact mollify_deriv_step hU hε.1 (hw1 j) hbx
    have hlhs : ∑ j : Fin d, ((∫ q in V', |d1R (fun q => vε ε (planeToProd.symm q)) q j| ^ p) +
        (∫ q in V', |d2R (fun q => vε ε (planeToProd.symm q)) q j| ^ p)) =
        ∑ j : Fin d, ((∫ x in V, |d0ε ε x j| ^ p) + (∫ x in V, |d1ε ε x j| ^ p)) := by
      refine Finset.sum_congr rfl fun j _ => congrArg₂ (· + ·) ?_ ?_
      · rw [hchg V]; exact setIntegral_congr_fun hV.measurableSet fun x hx => by
          dsimp only; rw [hd0_eq x (hVsubW hx) j]
      · rw [hchg V]; exact setIntegral_congr_fun hV.measurableSet fun x hx => by
          dsimp only; rw [hd1_eq x (hVsubW hx) j]
    have hrhs1 : ∑ j : Fin d, ∫ q in W', |crOp J' (fun q => vε ε (planeToProd.symm q)) q j| ^ p =
        ∑ j : Fin d, ∫ x in W, |d0ε ε x j + (J x).mulVec (d1ε ε x) j| ^ p := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hchg W]; refine setIntegral_congr_fun hW.measurableSet fun x hx => ?_
      dsimp only; unfold crOp; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, J', planeToProd.symm_apply_apply]
      rw [hd0_eq x hx j]
      simp_rw [hd1_eq x hx]
    have hrhs2 : ∑ j : Fin d, ∫ q in W', |vε ε (planeToProd.symm q) j| ^ p =
        ∑ j : Fin d, ∫ x in W, |vε ε x j| ^ p := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hchg W]; refine setIntegral_congr_fun hW.measurableSet fun x _ => ?_
      simp [planeToProd.symm_apply_apply]
    rw [hlhs, hrhs1, hrhs2] at hraw; exact hraw
  have hmem_moll : ∀ (g : PlaneCoord → ℝ), Memℒp g p' (volume.restrict U) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Memℒp (mollify U ε g) p' (volume.restrict U) := fun g hg => by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hle := mollify_eLpNorm_le U hU ε hε p' hp_ge1 g hg
    have hcd := mollify_contDiff U hU ε hε g (locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable hp_ge1)) 0
    exact ⟨hcd.continuous.aestronglyMeasurable.restrict, (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt (hle.trans_lt hg.2)⟩
  have htend_moll_set : ∀ (S : Set PlaneCoord) (_ : S ⊆ U) (g : PlaneCoord → ℝ),
      Memℒp g p' (volume.restrict U) →
      Tendsto (fun ε => ∫ x in S, |mollify U ε g x| ^ p) (𝓝[>] 0) (𝓝 (∫ x in S, |g x| ^ p)) := fun S hSU g hg => by
    refine tendsto_setIntegral_rpow_of_tendsto_eLpNorm hp1 (hg.mono_measure (Measure.restrict_mono hSU le_rfl))
      ((hmem_moll g hg).mono fun ε hε => hε.mono_measure (Measure.restrict_mono hSU le_rfl)) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (mollify_tendsto_eLpNorm U hU p' hp_sob g hg) (fun _ => zero_le _)
      (fun ε => eLpNorm_mono_measure _ (Measure.restrict_mono hSU le_rfl))
  have hlhs_tend : Tendsto (fun ε => ∑ j : Fin d, ((∫ x in V, |d0ε ε x j| ^ p) + (∫ x in V, |d1ε ε x j| ^ p)))
      (𝓝[>] 0) (𝓝 (∑ j : Fin d, ((∫ x in V, |dv0 x j| ^ p) + (∫ x in V, |dv1 x j| ^ p)))) :=
    tendsto_finset_sum _ fun j _ => (htend_moll_set V hVsubU _ (hdv0 j)).add (htend_moll_set V hVsubU _ (hdv1 j))
  have hcr_tend : ∀ j : Fin d,
      Tendsto (fun ε => ∫ x in W, |d0ε ε x j + (J x).mulVec (d1ε ε x) j| ^ p)
        (𝓝[>] 0) (𝓝 (∫ x in W, |dv0 x j + (J x).mulVec (dv1 x) j| ^ p)) := fun j => by
    have hJmul_mem : ∀ (f : PlaneCoord → Fin d → ℝ),
        (∀ k, Memℒp (fun x => f x k) p' (volume.restrict W)) →
        Memℒp (fun x => (J x).mulVec (f x) j) p' (volume.restrict W) := fun f hf => by
      have hterm : ∀ k : Fin d, Memℒp (fun x => J x j k * f x k) p' (volume.restrict W) := fun k => by
        have hJc : ContinuousOn (fun x => J x j k) W :=
          ((continuous_apply k).comp (continuous_apply j : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => A j)).comp_continuousOn
            (hJ_cont.mono hWsub)
        refine ((hf k).const_mul MJ).mono ((hJc.aestronglyMeasurable hW.measurableSet).mul (hf k).1) ?_
        filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hMJ_pos.le]
        exact mul_le_mul_of_nonneg_right (hMJ x (subset_closure hx) j k) (norm_nonneg _)
      simpa only [Matrix.mulVec, dotProduct] using memℒp_finset_sum Finset.univ fun k _ => hterm k
    have hg_mem : Memℒp (fun x => dv0 x j + (J x).mulVec (dv1 x) j) p' (volume.restrict W) :=
      ((hdv0 j).mono_measure (Measure.restrict_mono hWsub le_rfl)).add
        (hJmul_mem dv1 fun k => (hdv1 k).mono_measure (Measure.restrict_mono hWsub le_rfl))
    have hf_mem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Memℒp (fun x => d0ε ε x j + (J x).mulVec (d1ε ε x) j) p' (volume.restrict W) := by
      have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k : Fin d, Memℒp (fun x => d1ε ε x k) p' (volume.restrict W) :=
        eventually_all.mpr fun k => (hmem_moll _ (hdv1 k)).mono fun ε hε => hε.mono_measure (Measure.restrict_mono hWsub le_rfl)
      filter_upwards [hmem_moll _ (hdv0 j), hall] with ε h0 h1
      exact (h0.mono_measure (Measure.restrict_mono hWsub le_rfl)).add (hJmul_mem (d1ε ε) h1)
    refine tendsto_setIntegral_rpow_of_tendsto_eLpNorm hp1 hg_mem hf_mem ?_
    have hupper : Tendsto (fun ε => eLpNorm (fun x => d0ε ε x j - dv0 x j) p' (volume.restrict U) +
        ∑ k : Fin d, ENNReal.ofReal MJ * eLpNorm (fun x => d1ε ε x k - dv1 x k) p' (volume.restrict U))
        (𝓝[>] 0) (𝓝 0) := by
      have h0 := mollify_tendsto_eLpNorm U hU p' hp_sob _ (hdv0 j)
      have h1 : Tendsto (fun ε => ∑ k : Fin d, ENNReal.ofReal MJ * eLpNorm (fun x => d1ε ε x k - dv1 x k) p' (volume.restrict U))
          (𝓝[>] 0) (𝓝 0) := by
        have hterm : ∀ k : Fin d, Tendsto (fun ε => ENNReal.ofReal MJ * eLpNorm (fun x => d1ε ε x k - dv1 x k) p' (volume.restrict U))
            (𝓝[>] 0) (𝓝 0) := fun k => by
          simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal MJ)
            (mollify_tendsto_eLpNorm U hU p' hp_sob _ (hdv1 k)) (Or.inr ENNReal.ofReal_ne_top)
        simpa using tendsto_finset_sum Finset.univ fun k _ => hterm k
      simpa using h0.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hpt : ∀ᵐ x ∂(volume.restrict W),
        ‖(d0ε ε x j + (J x).mulVec (d1ε ε x) j) - (dv0 x j + (J x).mulVec (dv1 x) j)‖ ≤
          ‖|d0ε ε x j - dv0 x j| + ∑ k : Fin d, MJ * |d1ε ε x k - dv1 x k|‖ := by
      filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (add_nonneg (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_nonneg hMJ_pos.le (abs_nonneg _)))]
      have heq : (d0ε ε x j + (J x).mulVec (d1ε ε x) j) - (dv0 x j + (J x).mulVec (dv1 x) j) =
          (d0ε ε x j - dv0 x j) + ∑ k : Fin d, J x j k * (d1ε ε x k - dv1 x k) := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]; ring
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMJ x (subset_closure hx) j k) (abs_nonneg _))
    refine (eLpNorm_mono_ae hpt).trans ?_
    have hm0 : AEStronglyMeasurable (fun x => |d0ε ε x j - dv0 x j|) (volume.restrict W) :=
      continuous_abs.comp_aestronglyMeasurable
        ((mollify_contDiff U hU ε hεpos _ (locallyIntegrableOn_of_locallyIntegrable_restrict ((hdv0 j).locallyIntegrable hp_ge1)) 0).continuous.aestronglyMeasurable.restrict.sub
          ((hdv0 j).1.mono_measure (Measure.restrict_mono hWsub le_rfl)))
    have hmk : ∀ k : Fin d, AEStronglyMeasurable (fun x => MJ * |d1ε ε x k - dv1 x k|) (volume.restrict W) := fun k =>
      (continuous_abs.comp_aestronglyMeasurable
        ((mollify_contDiff U hU ε hεpos _ (locallyIntegrableOn_of_locallyIntegrable_restrict ((hdv1 k).locallyIntegrable hp_ge1)) 0).continuous.aestronglyMeasurable.restrict.sub
          ((hdv1 k).1.mono_measure (Measure.restrict_mono hWsub le_rfl)))).const_mul MJ
    have hsum_meas : ∀ s : Finset (Fin d),
        AEStronglyMeasurable (fun x => ∑ k ∈ s, MJ * |d1ε ε x k - dv1 x k|) (volume.restrict W) := fun s =>
      Finset.induction_on s (by simpa using aestronglyMeasurable_const) fun a s _ ih => by
        simpa [Finset.sum_insert ‹a ∉ s›] using (hmk a).add ih
    have hsum_le : ∀ s : Finset (Fin d),
        eLpNorm (fun x => ∑ k ∈ s, MJ * |d1ε ε x k - dv1 x k|) p' (volume.restrict W) ≤
          ∑ k ∈ s, eLpNorm (fun x => MJ * |d1ε ε x k - dv1 x k|) p' (volume.restrict W) := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        have heq_fn : (fun x => ∑ k ∈ insert a s, MJ * |d1ε ε x k - dv1 x k|) =
            (fun x => MJ * |d1ε ε x a - dv1 x a| + ∑ k ∈ s, MJ * |d1ε ε x k - dv1 x k|) := by
          ext x; exact Finset.sum_insert ha
        rw [heq_fn, Finset.sum_insert ha]
        exact (eLpNorm_add_le (hmk a) (hsum_meas s) hp_ge1).trans (add_le_add le_rfl ih)
    refine (eLpNorm_add_le hm0 (hsum_meas Finset.univ) hp_ge1).trans (add_le_add ?_ ?_)
    · have heq : eLpNorm (fun x => |d0ε ε x j - dv0 x j|) p' (volume.restrict W) =
          eLpNorm (fun x => d0ε ε x j - dv0 x j) p' (volume.restrict W) :=
        eLpNorm_congr_norm_ae (Eventually.of_forall fun _ => by simp [Real.norm_eq_abs])
      rw [heq]; exact eLpNorm_mono_measure _ (Measure.restrict_mono hWsub le_rfl)
    · refine (hsum_le Finset.univ).trans (Finset.sum_le_sum fun k _ => ?_)
      have hsmul : eLpNorm (fun x => MJ * |d1ε ε x k - dv1 x k|) p' (volume.restrict W) =
          ENNReal.ofReal MJ * eLpNorm (fun x => d1ε ε x k - dv1 x k) p' (volume.restrict W) := by
        have h1 := eLpNorm_const_smul MJ (fun x => |d1ε ε x k - dv1 x k|) p' (volume.restrict W)
        rw [Real.enorm_eq_ofReal hMJ_pos.le] at h1
        exact h1.trans (congrArg (ENNReal.ofReal MJ * ·)
          (eLpNorm_congr_norm_ae (Eventually.of_forall fun _ => by simp [Real.norm_eq_abs])))
      rw [hsmul]
      exact mul_le_mul_left' (eLpNorm_mono_measure _ (Measure.restrict_mono hWsub le_rfl)) _
  have hrhs_tend : Tendsto (fun ε => C * ((∑ j : Fin d, ∫ x in W, |d0ε ε x j + (J x).mulVec (d1ε ε x) j| ^ p) +
      (∑ j : Fin d, ∫ x in W, |vε ε x j| ^ p)))
      (𝓝[>] 0) (𝓝 (C * ((∑ j : Fin d, ∫ x in W, |dv0 x j + (J x).mulVec (dv1 x) j| ^ p) +
        (∑ j : Fin d, ∫ x in W, |v x j| ^ p)))) :=
    ((tendsto_finset_sum _ fun j _ => hcr_tend j).add
      (tendsto_finset_sum _ fun j _ => htend_moll_set W hWsub _ (hv j))).const_mul C
  have hioo : Set.Ioo 0 ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.eventually_of_mem hioo hstep)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
