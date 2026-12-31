import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneSobolev

/-!
Mollification convergence in `chartSobolevNorm` for compactly supported `W^{k, p}(U)` functions.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

private theorem chartWeakDerivWord_restrict {U V : Set PlaneCoord} (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ),
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_mono (Measure.restrict_mono hVU le_rfl) h
  | v :: w, f, g, ⟨h, hw, hd⟩ =>
      ⟨h, chartWeakDerivWord_restrict hVU w f h hw,
        ⟨hd.1.mono_set hVU, hd.2.1.mono_set hVU, fun φ hφ => by
          have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
          have hts : ∀ x ∉ V, fderiv ℝ φ x v = 0 ∧ φ x = 0 := fun x hx =>
            ⟨by
              have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
                not_mem_tsupport_iff_eventuallyEq.1 fun h' => hx (hφ.2.2 h')
              rw [h0.fderiv_eq, fderiv_const_apply]; rfl,
             image_eq_zero_of_nmem_tsupport fun h' => hx (hφ.2.2 h')⟩
          have e1 : ∫ x in V, h x * fderiv ℝ φ x v = ∫ x in U, h x * fderiv ℝ φ x v := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                rw [(hts x hx).1, mul_zero]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                rw [(hts x fun hv => hx (hVU hv)).1, mul_zero])]
          have e2 : ∫ x in V, g x * φ x = ∫ x in U, g x * φ x := by
            rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                rw [(hts x hx).2, mul_zero]),
              setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
                rw [(hts x fun hv => hx (hVU hv)).2, mul_zero])]
          rw [e1, e2]
          exact hd.2.2 φ hφU⟩⟩

theorem mollify_tendsto_sobolevNorm {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {k : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) (hsupp : ∀ x ∈ U, x ∉ K → f x = 0) :
    ∃ (K' : Set PlaneCoord) (ε₀ : ℝ), IsCompact K' ∧ K' ⊆ U ∧ 0 < ε₀ ∧
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ x ∉ K', mollify U ε f x = 0) ∧
      Tendsto (fun ε => chartSobolevNorm U k p (fun x => mollify U ε f x - f x))
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨G, hG⟩ := hf
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  set V : Set PlaneCoord := thickening (δ / 2) K with hVdef
  set K' : Set PlaneCoord := cthickening (δ / 4) K with hK'def
  have hVopen : IsOpen V := isOpen_thickening
  have hclV : closure V ⊆ cthickening (δ / 2) K := closure_thickening_subset_cthickening _ _
  have hVU : IsChartRelCompact V U :=
    ⟨(hK.cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure hclV,
      hclV.trans ((cthickening_mono (by linarith) _).trans hsub)⟩
  have hK'comp : IsCompact K' := hK.cthickening
  have hK'V : K' ⊆ V := cthickening_subset_thickening' (by positivity) (by linarith) _
  have hK'U : K' ⊆ U := hK'V.trans (subset_closure.trans hVU.2)
  obtain ⟨ε₁, hε₁, hjet⟩ := mollify_chartWeakJet U hU k p hp f G hG V hVopen hVU
  set ε₀ := min ε₁ (δ / (4 * molRadius)) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hε₁ (div_pos hδ (mul_pos (by norm_num) molRadius_pos))
  have hmoll_zero : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x ∉ K', mollify U ε f x = 0 := by
    intro ε hε x hx
    unfold mollify
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    by_cases hball : t ∈ closedBall x (ε * molRadius)
    · have htK : t ∉ K := by
        intro htK
        apply hx
        have h1 : ε * molRadius < δ / 4 := by
          have hle : ε < δ / (4 * molRadius) := lt_of_lt_of_le hε.2 (min_le_right _ _)
          rw [lt_div_iff₀ (mul_pos (by norm_num) molRadius_pos)] at hle
          linarith
        rw [mem_closedBall, dist_comm] at hball
        exact mem_cthickening_of_dist_le x t (δ / 4) K htK (hball.trans h1.le)
      rw [hsupp t (goodSet_subset hε.1 ht) htK, zero_mul]
    · rw [mem_closedBall, dist_comm, dist_eq_norm] at hball
      rw [image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hε.1 (not_le.1 hball)), mul_zero]
  have hGzero : ∀ ab ∈ chartMultiIndices k, G ab =ᵐ[volume.restrict (U \ K)] 0 := by
    intro ab hab
    have hopen : IsOpen (U \ K) := hU.sdiff hK.isClosed
    have hf0 : f =ᵐ[volume.restrict (U \ K)] 0 :=
      (ae_restrict_iff' hopen.measurableSet).2 (Eventually.of_forall fun x hx => hsupp x hx.1 hx.2)
    have h0w : chartWeakDerivWord (U \ K) (chartDirectionWord ab) 0 0 := by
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
      have h := (chartWordDeriv_contDiffOn_and_weak hopen hopen Subset.rfl
        (contDiffOn_const (c := (0 : ℝ))) (chartDirectionWord ab) hlen hdir).2
      have hzero_w : chartWordDeriv (chartDirectionWord ab) (fun _ => (0 : ℝ)) = 0 := by
        induction (chartDirectionWord ab) with
        | nil => rfl
        | cons v w ih =>
          funext x
          change fderiv ℝ (chartWordDeriv w (fun _ => (0 : ℝ))) x v = 0
          rw [ih]
          change fderiv ℝ (fun _ => (0 : ℝ)) x v = 0
          rw [fderiv_const_apply]
          rfl
      simpa only [hzero_w] using h
    exact weakWordUnique_ae (U \ K) hopen (chartDirectionWord ab) f 0 (G ab) 0 hf0
      (chartWeakDerivWord_restrict diff_subset _ _ _ (hG ab hab).1) h0w
  refine ⟨K', ε₀, hK'comp, hK'U, hε₀, hmoll_zero, ?_⟩
  have hp1 : 1 ≤ p := hp.1.le
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hpt : p ≠ ⊤ := hp.2.ne
  have hFli : LocallyIntegrableOn f U volume := by
    have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
    have h1 := (hG (0, 0) h00).1
    exact locallyIntegrableOn_of_locallyIntegrable_restrict
      (((hG (0, 0) h00).2.ae_eq h1.symm).locallyIntegrable hp1)
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      chartSobolevNorm U k p (fun x => mollify U ε f x - f x) ≤
        ((∑ ab ∈ chartMultiIndices k,
          eLpNorm (fun x => mollify U ε (G ab) x - G ab x) p (volume.restrict U) ^ p.toReal) ^
          (1 / p.toReal)).toReal := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₀)]
      with ε hεpos hεlt
    have hε : ε ∈ Set.Ioo 0 ε₀ := ⟨hεpos, hεlt⟩
    have hε1 : ε ∈ Set.Ioo 0 ε₁ := ⟨hεpos, lt_of_lt_of_le hεlt (min_le_left _ _)⟩
    have hsm : ∀ m : ℕ, ContDiff ℝ m (mollify U ε f) := mollify_contDiff U hU ε hεpos f hFli
    have hmoll_jet : HasChartWeakJet U k p (mollify U ε f)
        (fun ab => chartWordDeriv (chartDirectionWord ab) (mollify U ε f)) := by
      intro ab hab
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
      have hwk := (chartWordDeriv_contDiffOn_and_weak hU hU Subset.rfl (hsm k).contDiffOn
        (chartDirectionWord ab) hlen hdir).2
      refine ⟨hwk, ?_⟩
      have hcs : HasCompactSupport (mollify U ε f) :=
        HasCompactSupport.of_support_subset_isCompact hK'comp fun x hx => by
          by_contra hx'
          exact hx (hmoll_zero ε hε x hx')
      obtain ⟨hcd, hcs'⟩ := wordDeriv_regular (hsm k) hcs (chartDirectionWord ab) hlen
      exact (hcd.continuous.memℒp_of_hasCompactSupport hcs').restrict U
    have hsub_jet : HasChartWeakJet U k p (fun x => mollify U ε f x - f x)
        (fun ab x => chartWordDeriv (chartDirectionWord ab) (mollify U ε f) x - G ab x) := by
      have h := addJet U hU k p hp (mollify U ε f) (fun x => (-1) * f x) _ _ hmoll_jet
        (smulJet U k p (-1) f G hG)
      refine fun ab hab => ?_
      have he1 : (fun x => mollify U ε f x + (-1) * f x) = fun x => mollify U ε f x - f x := by
        funext x; ring
      have he2 : (fun x => chartWordDeriv (chartDirectionWord ab) (mollify U ε f) x +
          (-1) * G ab x) = fun x => chartWordDeriv (chartDirectionWord ab) (mollify U ε f) x -
            G ab x := by
        funext x; ring
      have h1 := h ab hab
      dsimp only at h1 ⊢
      rw [he1, he2] at h1
      exact h1
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU k p _ _ hsub_jet]
    have hfin : (∑ ab ∈ chartMultiIndices k,
        eLpNorm (fun x => mollify U ε (G ab) x - G ab x) p (volume.restrict U) ^ p.toReal) ^
        (1 / p.toReal) ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
      refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
      refine ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ?_
      have hmem1 : Memℒp (mollify U ε (G ab)) p (volume.restrict U) :=
        ⟨((mollify_contDiff U hU ε hεpos (G ab)
          (locallyIntegrableOn_of_locallyIntegrable_restrict
            ((hG ab hab).2.locallyIntegrable hp1)) 0).continuous.aestronglyMeasurable),
          (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt
            ((mollify_eLpNorm_le U hU ε hεpos p hp1 _ (hG ab hab).2).trans_lt
              (hG ab hab).2.eLpNorm_lt_top)⟩
      exact (hmem1.sub (hG ab hab).2).eLpNorm_ne_top
    refine ENNReal.toReal_mono hfin (ENNReal.rpow_le_rpow ?_ (by positivity))
    refine Finset.sum_le_sum fun ab hab => ?_
    rw [lintegral_nnnorm_rpow_eq _ hp]
    refine ENNReal.rpow_le_rpow ?_ ENNReal.toReal_nonneg
    have hcomp : ∀ x ∈ U \ K', chartWordDeriv (chartDirectionWord ab) (mollify U ε f) x = 0 := by
      intro x hx
      have hev : mollify U ε f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hK'comp.isClosed.isOpen_compl.mem_nhds hx.2] with y hy
        exact hmoll_zero ε hε y hy
      have h0 : ∀ w : List PlaneCoord, chartWordDeriv w (mollify U ε f) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        intro w
        induction w with
        | nil => exact hev
        | cons v w ih =>
          filter_upwards [ih.eventually_nhds] with y hy
          have hy' : chartWordDeriv w (mollify U ε f) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := hy
          show fderiv ℝ (chartWordDeriv w (mollify U ε f)) y v = 0
          rw [hy'.fderiv_eq, fderiv_const_apply]
          rfl
      exact (h0 _).self_of_nhds
    have hae : ∀ᵐ x ∂volume.restrict U,
        ‖chartWordDeriv (chartDirectionWord ab) (mollify U ε f) x - G ab x‖ ≤
        ‖V.indicator (fun y => mollify U ε (G ab) y - G ab y) x‖ := by
      have hGz := (ae_restrict_iff' (hU.sdiff hK.isClosed).measurableSet).1 (hGzero ab hab)
      filter_upwards [ae_restrict_mem hU.measurableSet, ae_restrict_of_ae hGz] with x hxU hxG
      by_cases hxV : x ∈ V
      · rw [indicator_of_mem hxV, hjet ε hε1 ab hab x hxV]
      · have hxK' : x ∉ K' := fun h => hxV (hK'V h)
        have hxK : x ∉ K := fun h =>
          hxK' (mem_cthickening_of_dist_le x x (δ / 4) K h (by rw [dist_self]; positivity))
        rw [hcomp x ⟨hxU, hxK'⟩, hxG ⟨hxU, hxK⟩, Pi.zero_apply, sub_zero, norm_zero]
        exact norm_nonneg _
    refine (eLpNorm_mono_ae hae).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hVopen.measurableSet,
      Measure.restrict_restrict hVopen.measurableSet]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have htend : Tendsto (fun ε => ((∑ ab ∈ chartMultiIndices k,
        eLpNorm (fun x => mollify U ε (G ab) x - G ab x) p (volume.restrict U) ^ p.toReal) ^
        (1 / p.toReal)).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hsum : Tendsto (fun ε => ∑ ab ∈ chartMultiIndices k,
        eLpNorm (fun x => mollify U ε (G ab) x - G ab x) p (volume.restrict U) ^ p.toReal)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ∑ _ab ∈ chartMultiIndices k, (0 : ℝ≥0∞) := by simp
      rw [h0]
      refine tendsto_finset_sum _ fun ab hab => ?_
      have hlp := mollify_tendsto_eLpNorm U hU p hp (G ab) (hG ab hab).2
      have hrp := hlp.ennrpow_const p.toReal
      have hppos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      rwa [ENNReal.zero_rpow_of_pos hppos] at hrp
    have hpow := hsum.ennrpow_const (1 / p.toReal)
    have hpos : 0 < 1 / p.toReal := one_div_pos.2 (ENNReal.toReal_pos hp0 hpt)
    rw [ENNReal.zero_rpow_of_pos hpos] at hpow
    simpa using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hpow
  exact squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hbound htend

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
