import ImplicitAtlas.Impl.Full.GW.PerturbationExists.LpTarget
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneMollify

/-!
# Density of smooth anti-linear `(0,1)`-forms supported away from a finite set

Given a `SobolevForm H 1 3 ζ` on a thickened map `a` and a finite set `F ⊆ a.domain.curve.N`,
we approximate `ζ` arbitrarily closely in `formNorm H 1 3` by a smooth form `φ` that vanishes on
an open neighborhood `O` of `F`.

The construction uses:
1. A smooth partition of unity `χ_i` subordinate to the cores `H.core i`.
2. On each chart `i`, cutting out small balls around the finite set `F_i` in `L³(H.core i)` (using
   dominated convergence and the fact that finite sets in `ℝ²` have Lebesgue measure zero).
3. Mollifying the cut-off components inside an open subset disjoint from `F_i` via
   `mollify_tendsto_sobolevNorm`, reconstructing via `antiProj ∘ reconstructSection`, and bounding
   the global `formNorm` via `antiProjMatrix` and `supported_target_norm_le`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExists

set_option maxHeartbeats 1600000

open Set Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal Classical BigOperators
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}

/-! ### Finiteness of the preimage of `specialPoints ∪ S` -/

/-- On a nodal curve, the normalization map `ν` has fibres of cardinality at most 2, so the
preimage of any finite set is finite. -/
lemma finite_preimage_nu (C : MarkedCurve g n) {T : Set C.curve.C} (hT : T.Finite) :
    (C.curve.ν ⁻¹' T).Finite := by
  refine hT.preimage' fun y _ => ?_
  by_cases h1 : ∃ b₁ : C.curve.N, C.curve.ν b₁ = y
  · obtain ⟨b₁, hb₁⟩ := h1
    by_cases h2 : ∃ b₂ : C.curve.N, b₂ ≠ b₁ ∧ C.curve.ν b₂ = y
    · obtain ⟨b₂, hne, hb₂⟩ := h2
      exact ((Set.finite_singleton b₂).insert b₁).subset fun z hz => by
        have hz' : C.curve.ν z = y := hz
        rcases C.curve.fibre_le_two b₁ b₂ z (hb₁.trans hb₂.symm) (hb₁.trans hz'.symm) with
          h | h | h
        · exact (hne h.symm).elim
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    · push_neg at h2
      exact (Set.finite_singleton b₁).subset fun z hz => by
        by_contra hne
        exact h2 z hne hz
  · push_neg at h1
    exact Set.finite_empty.subset fun z hz => (h1 z hz).elim

/-- The preimage of `specialPoints a.domain ∪ S` in `a.domain.curve.N` is finite whenever `S` is
finite. -/
theorem finite_preimage_union (a : StableMap J β g n) {S : Set a.domain.curve.C} (hS : S.Finite) :
    (a.domain.curve.ν ⁻¹' (specialPoints a.domain ∪ S)).Finite := by
  have hspec : (specialPoints a.domain).Finite :=
    a.domain.curve.nodes_finite.union (Set.finite_range a.domain.mark)
  exact finite_preimage_nu a.domain (hspec.union hS)

/-! ### Plane `L³` approximation away from a finite set -/

private lemma chartSobolevNorm_zero_eq_of_subset {U' U : Set PlaneCoord} (hU' : IsOpen U')
    (hU : IsOpen U) (hsub : U' ⊆ U) {f : PlaneCoord → ℝ}
    (hfU : IsChartSobolev U 0 (ENNReal.ofReal (3 : ℝ)) f)
    (hzero : ∀ y ∈ U, y ∉ U' → f y = 0) :
    IsChartSobolev U' 0 (ENNReal.ofReal (3 : ℝ)) f ∧
    chartSobolevNorm U 0 (ENNReal.ofReal (3 : ℝ)) f =
      chartSobolevNorm U' 0 (ENNReal.ofReal (3 : ℝ)) f := by
  have hmemU : Memℒp f (ENNReal.ofReal (3 : ℝ)) (volume.restrict U) :=
    isChartSobolev_zero_iff.mp hfU
  have hmemU' : Memℒp f (ENNReal.ofReal (3 : ℝ)) (volume.restrict U') :=
    hmemU.mono_measure (Measure.restrict_mono hsub le_rfl)
  refine ⟨isChartSobolev_zero_iff.mpr hmemU', ?_⟩
  rw [chartSobolevNorm_zero_eq_eLpNorm hp3 hmemU, chartSobolevNorm_zero_eq_eLpNorm hp3 hmemU']
  congr 1
  have hp0 : (ENNReal.ofReal (3 : ℝ)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have hpt : (ENNReal.ofReal (3 : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal (3 : ℝ)).toReal = 3 := ENNReal.toReal_ofReal (by norm_num)
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, hp_toReal]
  congr 1
  rw [← lintegral_indicator hU.measurableSet, ← lintegral_indicator hU'.measurableSet]
  refine lintegral_congr fun y => ?_
  by_cases hy' : y ∈ U'
  · simp [Set.indicator, hy', hsub hy']
  · by_cases hy : y ∈ U
    · simp [Set.indicator, hy, hy', hzero y hy hy', ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]
    · simp [Set.indicator, hy, hy']

/-- On an open set `U ⊆ PlaneCoord`, any `L³(U)` function supported in a compact `K ⊆ W ⊆ U`
(with `W` open) can be approximated in `L³(U)` by a `C^∞` function supported in a compact subset
`K' ⊆ W` disjoint from any given finite set `F`. -/
lemma exists_smooth_approx_away_plane {U W K F : Set PlaneCoord}
    (hU : IsOpen U) (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (hWU : W ⊆ U)
    (hF : F.Finite) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U 0 (ENNReal.ofReal (3 : ℝ)) f)
    (hsupp : ∀ y ∈ U, y ∉ K → f y = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ (g : PlaneCoord → ℝ) (K' : Set PlaneCoord),
      ContDiff ℝ ∞ g ∧ IsCompact K' ∧ K' ⊆ W ∧ Disjoint K' F ∧
      (∀ y ∉ K', g y = 0) ∧
      chartSobolevNorm U 0 (ENNReal.ofReal (3 : ℝ)) (fun y => g y - f y) < η := by
  have hmem : Memℒp f (ENNReal.ofReal (3 : ℝ)) (volume.restrict U) :=
    isChartSobolev_zero_iff.mp hf
  have hp0 : (ENNReal.ofReal (3 : ℝ)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have hpt : (ENNReal.ofReal (3 : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal (3 : ℝ)).toReal = 3 := ENNReal.toReal_ofReal (by norm_num)
  -- Step 1: Cut out small open balls around `F` so that the `L³` error is `< η / 2`.
  let B : ℕ → Set PlaneCoord := fun k => ⋃ p ∈ F, Metric.ball p (1 / ((k : ℝ) + 1))
  have hB_open : ∀ k, IsOpen (B k) := fun k => isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hcut_tend : Tendsto (fun k =>
      ∫⁻ y in U, (B k).indicator (fun y => ‖f y‖ₑ ^ (3 : ℝ)) y) atTop (𝓝 0) := by
    have hbound_fin : ∫⁻ y in U, ‖f y‖ₑ ^ (3 : ℝ) ≠ ⊤ := by
      have hlt := hmem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, hp_toReal] at hlt
      intro heq
      rw [heq, ENNReal.top_rpow_of_pos (by norm_num)] at hlt
      exact lt_irrefl _ hlt
    have hmeas_f : AEMeasurable (fun y => ‖f y‖ₑ ^ (3 : ℝ)) (volume.restrict U) :=
      (hmem.1.enorm).pow_const (3 : ℝ)
    have hF_zero : volume F = 0 := hF.measure_zero volume
    have hF_zero_U : (volume.restrict U) F = 0 :=
      le_antisymm ((Measure.restrict_apply_le U F).trans hF_zero.le) (zero_le _)
    have hae_zero : ∀ᵐ y ∂(volume.restrict U),
        Tendsto (fun k => (B k).indicator (fun y => ‖f y‖ₑ ^ (3 : ℝ)) y) atTop (𝓝 0) := by
      have hnotF : ∀ᵐ y ∂(volume.restrict U), y ∉ F := by
        rw [ae_iff]; simpa using hF_zero_U
      filter_upwards [hnotF] with y hy
      have hev : ∀ᶠ k in atTop, y ∉ B k := by
        by_cases hFe : F = ∅
        · exact Eventually.of_forall fun k => by simp [B, hFe]
        · have hne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hFe
          have hpos : ∀ p ∈ F, 0 < dist y p := fun p hp =>
            dist_pos.mpr fun h => hy (h ▸ hp)
          let rmin : ℝ := (hF.toFinset.image (fun p => dist y p)).min'
            (Finset.image_nonempty.mpr (hF.toFinset_nonempty.mpr hne))
          have hrmin_pos : 0 < rmin := by
            have hmem_min := Finset.min'_mem (hF.toFinset.image (fun p => dist y p))
              (Finset.image_nonempty.mpr (hF.toFinset_nonempty.mpr hne))
            rw [Finset.mem_image] at hmem_min
            obtain ⟨p, hp, hp_eq⟩ := hmem_min
            have hdp : 0 < dist y p := hpos p (hF.mem_toFinset.mp hp)
            show 0 < (hF.toFinset.image (fun p => dist y p)).min' _; rw [← hp_eq]; exact hdp
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hrmin_pos
          refine eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
          simp only [B, Set.mem_iUnion, Metric.mem_ball, not_exists]
          intro p hp hlt
          have hle1 : rmin ≤ dist y p := Finset.min'_le _ _
            (Finset.mem_image.mpr ⟨p, hF.mem_toFinset.mpr hp, rfl⟩)
          have hle2 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
          linarith
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      simp [Set.indicator, hk]
    let gm : PlaneCoord → ℝ≥0∞ := hmeas_f.mk (fun y => ‖f y‖ₑ ^ (3 : ℝ))
    have hgm_meas : Measurable gm := hmeas_f.measurable_mk
    have hgm_ae : (fun y => ‖f y‖ₑ ^ (3 : ℝ)) =ᵐ[volume.restrict U] gm := hmeas_f.ae_eq_mk
    have hgm_fin : ∫⁻ y in U, gm y ≠ ⊤ := by
      rw [← lintegral_congr_ae hgm_ae]
      exact hbound_fin
    have hgm_zero : ∀ᵐ y ∂volume.restrict U,
        Tendsto (fun k => (B k).indicator gm y) atTop (𝓝 0) := by
      filter_upwards [hae_zero, hgm_ae] with y hy0 hyeq
      refine hy0.congr fun k => ?_
      by_cases hyB : y ∈ B k <;> simp [Set.indicator, hyB, hyeq]
    have hlim := tendsto_lintegral_of_dominated_convergence gm
      (fun k => hgm_meas.indicator (hB_open k).measurableSet)
      (fun k => Eventually.of_forall fun y => by
        by_cases hy : y ∈ B k <;> simp [Set.indicator, hy])
      hgm_fin hgm_zero
    have heq_int_k : ∀ k, (∫⁻ y in U, (B k).indicator (fun y => ‖f y‖ₑ ^ (3 : ℝ)) y) =
        ∫⁻ y in U, (B k).indicator gm y := fun k => by
      refine lintegral_congr_ae ?_
      filter_upwards [hgm_ae] with y hyeq
      by_cases hyB : y ∈ B k <;> simp [Set.indicator, hyB, hyeq]
    rw [MeasureTheory.lintegral_zero] at hlim; exact hlim.congr fun k => (heq_int_k k).symm
  have hcut_norm_tend : Tendsto (fun k =>
      ((∫⁻ y in U, (B k).indicator (fun y => ‖f y‖ₑ ^ (3 : ℝ)) y) ^ (1 / 3 : ℝ)).toReal)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ≥0∞ => (x ^ (1 / 3 : ℝ)).toReal) (𝓝 0) (𝓝 ((0 : ℝ≥0∞) ^ (1 / 3 : ℝ)).toReal) :=
      ((ENNReal.continuousAt_toReal (by simp [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 3)])).comp
        (ENNReal.continuous_rpow_const.continuousAt))
    simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] using h1.comp hcut_tend
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hcut_norm_tend) (η / 2) (half_pos hη)
  have hcut_lt : ((∫⁻ y in U, (B k).indicator (fun y => ‖f y‖ₑ ^ (3 : ℝ)) y) ^ (1 / 3 : ℝ)).toReal < η / 2 := by
    have h := hk k le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
  -- Define `r = 1 / (k + 1)`, `f_cut = (B k)ᶜ.indicator f`, and `U' = W \ ⋃ p ∈ F, closedBall p (r / 2)`.
  let r : ℝ := 1 / ((k : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  let f_cut : PlaneCoord → ℝ := (B k)ᶜ.indicator f
  have hf_cut_mem : Memℒp f_cut (ENNReal.ofReal (3 : ℝ)) (volume.restrict U) :=
    hmem.indicator (hB_open k).isClosed_compl.measurableSet
  have hf_cut_sob : IsChartSobolev U 0 (ENNReal.ofReal (3 : ℝ)) f_cut :=
    isChartSobolev_zero_iff.mpr hf_cut_mem
  have hcut_diff_lt : chartSobolevNorm U 0 (ENNReal.ofReal (3 : ℝ)) (fun y => f_cut y - f y) < η / 2 := by
    have hdiff_mem : Memℒp (fun y => f_cut y - f y) (ENNReal.ofReal (3 : ℝ)) (volume.restrict U) :=
      hf_cut_mem.sub hmem
    rw [chartSobolevNorm_zero_eq_eLpNorm hp3 hdiff_mem,
      eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, hp_toReal]
    have heq_int : ∫⁻ y in U, ‖f_cut y - f y‖ₑ ^ (3 : ℝ) =
        ∫⁻ y in U, (B k).indicator (fun y => ‖f y‖ₑ ^ (3 : ℝ)) y := by
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ B k
      · simp [f_cut, Set.indicator, hy]
      · simp [f_cut, Set.indicator, hy, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [heq_int]
    exact hcut_lt
  -- Step 2: Mollify `f_cut` on `U' := W \ (⋃ p ∈ F, closedBall p (r / 2))`.
  let C_F : Set PlaneCoord := ⋃ p ∈ F, Metric.closedBall p (r / 2)
  have hCF_closed : IsClosed C_F := hF.isClosed_biUnion fun _ _ => Metric.isClosed_ball
  let U' : Set PlaneCoord := W \ C_F
  have hU'_open : IsOpen U' := hW.sdiff hCF_closed
  have hU'_sub_W : U' ⊆ W := Set.diff_subset
  have hU'_sub_U : U' ⊆ U := hU'_sub_W.trans hWU
  let K_cut : Set PlaneCoord := K \ B k
  have hK_cut_comp : IsCompact K_cut := hK.diff (hB_open k)
  have hK_cut_sub : K_cut ⊆ U' := by
    rintro y ⟨hyK, hyB⟩
    refine ⟨hKW hyK, ?_⟩
    simp only [C_F, Set.mem_iUnion, Metric.mem_closedBall, not_exists]
    intro p hp hle
    apply hyB
    simp only [B, Set.mem_iUnion, Metric.mem_ball]
    exact ⟨p, hp, hle.trans_lt (by linarith)⟩
  have hsupp_cut : ∀ y ∈ U', y ∉ K_cut → f_cut y = 0 := by
    intro y hyU' hyK_cut
    by_cases hyB : y ∈ B k
    · simp [f_cut, Set.indicator, hyB]
    · have hyK : y ∉ K := fun h => hyK_cut ⟨h, hyB⟩
      simp [f_cut, Set.indicator, hyB, hsupp y (hU'_sub_U hyU') hyK]
  have hf_cut_U' : IsChartSobolev U' 0 (ENNReal.ofReal (3 : ℝ)) f_cut :=
    isChartSobolev_zero_iff.mpr (hf_cut_mem.mono_measure (Measure.restrict_mono hU'_sub_U le_rfl))
  obtain ⟨K', ε₀, hK'_comp, hK'_U', hε₀_pos, hK'_supp, hmoll_tend⟩ :=
    mollify_tendsto_sobolevNorm hU'_open hK_cut_comp hK_cut_sub hp3 hf_cut_U' hsupp_cut
  -- Pick `δ ∈ (0, ε₀)` so that `chartSobolevNorm U' 0 3 (mollify U' δ f_cut - f_cut) < η / 2`.
  have hlt_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      chartSobolevNorm U' 0 (ENNReal.ofReal (3 : ℝ)) (fun y => mollify U' δ f_cut y - f_cut y) < η / 2 :=
    (Metric.tendsto_nhds.mp hmoll_tend (η / 2) (half_pos hη)).mono fun δ hδ => by
      have hnn : 0 ≤ chartSobolevNorm U' 0 (ENNReal.ofReal (3 : ℝ))
          (fun y => mollify U' δ f_cut y - f_cut y) := by
        unfold chartSobolevNorm
        exact ENNReal.toReal_nonneg
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hδ
  have hIoo_ev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioo (0 : ℝ) ε₀ :=
    Ioo_mem_nhdsGT hε₀_pos
  obtain ⟨δ, hδ_Ioo, hδ_lt⟩ := (hIoo_ev.and hlt_ev).exists
  let g : PlaneCoord → ℝ := mollify U' δ f_cut
  have hg_cd : ContDiff ℝ ∞ g := by
    have hli : LocallyIntegrableOn f_cut U' volume := by
      intro x hx
      refine ⟨U' ∩ Metric.closedBall x 1,
        inter_mem_nhdsWithin U' (Metric.closedBall_mem_nhds x zero_lt_one), ?_⟩
      have hfin : volume (U' ∩ Metric.closedBall x 1) < (⊤ : ℝ≥0∞) :=
        (measure_mono Set.inter_subset_right).trans_lt (isCompact_closedBall x 1).measure_lt_top
      haveI : IsFiniteMeasure (volume.restrict (U' ∩ Metric.closedBall x 1)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      have h3 : Memℒp f_cut (ENNReal.ofReal (3 : ℝ)) (volume.restrict (U' ∩ Metric.closedBall x 1)) :=
        (isChartSobolev_zero_iff.mp hf_cut_U').mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
      have h1 : Memℒp f_cut 1 (volume.restrict (U' ∩ Metric.closedBall x 1)) :=
        h3.mono_exponent (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
      exact memℒp_one_iff_integrable.mp h1
    exact contDiff_infty.mpr fun m => mollify_contDiff U' hU'_open δ hδ_Ioo.1 f_cut hli m
  have hK'_disj : Disjoint K' F := by
    rw [Set.disjoint_left]
    intro y hyK' hyF
    have hyU' := hK'_U' hyK'
    exact hyU'.2 (Set.mem_biUnion hyF (Metric.mem_closedBall_self (by positivity)))
  have hdiff_zero_out : ∀ y ∈ U, y ∉ U' → g y - f_cut y = 0 := by
    intro y hyU hyU'
    have hg0 : g y = 0 := hK'_supp δ hδ_Ioo y fun h => hyU' (hK'_U' h)
    have hf0 : f_cut y = 0 := by
      by_cases hyB : y ∈ B k
      · simp [f_cut, Set.indicator, hyB]
      · have hyK : y ∉ K := fun h => hyU' (hK_cut_sub ⟨h, hyB⟩)
        simp [f_cut, Set.indicator, hyB, hsupp y hyU hyK]
    rw [hg0, hf0, sub_self]
  have hg_sob_U : IsChartSobolev U 0 (ENNReal.ofReal (3 : ℝ)) g := by
    refine isChartSobolev_zero_iff.mpr ?_
    have hcont : ContinuousOn g (K') := hg_cd.continuous.continuousOn
    obtain ⟨B_g, hBg⟩ := hK'_comp.exists_bound_of_continuousOn hcont
    have hfin : volume K' < (⊤ : ℝ≥0∞) := hK'_comp.measure_lt_top
    have hmemK' : Memℒp g (ENNReal.ofReal (3 : ℝ)) (volume.restrict K') := by
      haveI : IsFiniteMeasure (volume.restrict K') :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      exact Memℒp.of_bound (hg_cd.continuous.aestronglyMeasurable) B_g
        ((ae_restrict_iff' hK'_comp.isClosed.measurableSet).2 (Eventually.of_forall hBg))
    refine ⟨hg_cd.continuous.aestronglyMeasurable, ?_⟩
    have heq_lp : eLpNorm g (ENNReal.ofReal (3 : ℝ)) (volume.restrict U) =
        eLpNorm g (ENNReal.ofReal (3 : ℝ)) (volume.restrict K') := by
      rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, hp_toReal]
      congr 1
      rw [← lintegral_indicator hU.measurableSet, ← lintegral_indicator hK'_comp.isClosed.measurableSet]
      refine lintegral_congr fun y => ?_
      by_cases hyK' : y ∈ K'
      · simp [Set.indicator, hyK', hU'_sub_U (hK'_U' hyK')]
      · have hg0 : g y = 0 := hK'_supp δ hδ_Ioo y hyK'
        simp [Set.indicator, hyK', hg0,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [heq_lp]
    exact hmemK'.eLpNorm_lt_top
  have hdiff_eq : chartSobolevNorm U 0 (ENNReal.ofReal (3 : ℝ)) (fun y => g y - f_cut y) =
      chartSobolevNorm U' 0 (ENNReal.ofReal (3 : ℝ)) (fun y => g y - f_cut y) :=
    (chartSobolevNorm_zero_eq_of_subset hU'_open hU hU'_sub_U
      (isChartSobolev_zero_iff.mpr ((isChartSobolev_zero_iff.mp hg_sob_U).sub hf_cut_mem))
      hdiff_zero_out).2
  have htri : chartSobolevNorm U 0 (ENNReal.ofReal (3 : ℝ)) (fun y => g y - f y) ≤
      chartSobolevNorm U 0 (ENNReal.ofReal (3 : ℝ)) (fun y => g y - f_cut y) +
        chartSobolevNorm U 0 (ENNReal.ofReal (3 : ℝ)) (fun y => f_cut y - f y) := by
    have h1 : Memℒp (fun y => g y - f_cut y) (ENNReal.ofReal (3 : ℝ)) (volume.restrict U) :=
      (isChartSobolev_zero_iff.mp hg_sob_U).sub hf_cut_mem
    have h2 : Memℒp (fun y => f_cut y - f y) (ENNReal.ofReal (3 : ℝ)) (volume.restrict U) :=
      hf_cut_mem.sub hmem
    have h3 : Memℒp (fun y => g y - f y) (ENNReal.ofReal (3 : ℝ)) (volume.restrict U) :=
      (isChartSobolev_zero_iff.mp hg_sob_U).sub hmem
    rw [chartSobolevNorm_zero_eq_eLpNorm hp3 h3,
      chartSobolevNorm_zero_eq_eLpNorm hp3 h1,
      chartSobolevNorm_zero_eq_eLpNorm hp3 h2]
    have hadd : (fun y => g y - f y) = (fun y => g y - f_cut y) + (fun y => f_cut y - f y) := by
      funext y; simp [Pi.add_apply]
    rw [hadd]
    have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 : ℝ) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hle := eLpNorm_add_le h1.1 h2.1 hp1
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_lt_top.ne, h2.eLpNorm_lt_top.ne⟩) hle).trans_eq
      (ENNReal.toReal_add h1.eLpNorm_lt_top.ne h2.eLpNorm_lt_top.ne)
  exact ⟨g, K', hg_cd, hK'_comp, hK'_U'.trans hU'_sub_W, hK'_disj, hK'_supp δ hδ_Ioo,
    htri.trans_lt (by linarith)⟩

/-! ### Global smooth approximation away from a finite set -/

/-- Any `SobolevForm H 1 3 ζ` can be approximated arbitrarily closely in `formNorm H 1 3` by a
`SmoothForm a φ` that vanishes on an open neighborhood `O` of any given finite set `F`. -/
theorem exists_smooth_approx_away {ι : Type} [Fintype ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}
    (H : Cover a) {ζ : NormalizedSections J a.domain a.u}
    (hζ : SobolevForm H 1 3 ζ)
    {F : Set a.domain.curve.N} (hF : F.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : NormalizedSections J a.domain a.u) (O : Set a.domain.curve.N),
      Form a φ ∧ (∀ l' i' j', ContDiffOn ℝ ∞ (H.target φ l' i' j') (H.core i')) ∧
      IsOpen O ∧ F ⊆ O ∧ (∀ z ∈ O, φ z = 0) ∧
      SobolevForm H 1 3 φ ∧ formNorm H 1 3 (φ - ζ) < ε := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : T2Space a.domain.curve.N := a.domain.curve.surface.hausdorff
  obtain ⟨χ, K, hχ_cd, hK_comp, hK_core, hχ_supp, hχ_sum⟩ := exists_smooth_partition_of_unity H
  let s : Fin H.count → NormalizedSections J a.domain a.u :=
    fun i z v => χ i z • ζ z v
  have hs_form : ∀ i, Form a (s i) := fun i z => by
    obtain ⟨⟨L, hL⟩, hanti⟩ := hζ.1 z
    refine ⟨⟨χ i z • L, funext fun v => by simp [s, hL]⟩, fun v => ?_⟩
    simp only [s, hanti v, _root_.map_smul, smul_neg]
  have hζ_eq_sum : ζ = ∑ i : Fin H.count, s i := by
    funext z v
    have heval : (∑ i : Fin H.count, s i) z v = ∑ i : Fin H.count, s i z v := by
      induction (Finset.univ : Finset (Fin H.count)) using Finset.induction_on with
      | empty => simp
      | @insert a' s' ha' ih => simp [Finset.sum_insert ha', ih]
    rw [heval]
    simp only [s]
    rw [← Finset.sum_smul, hχ_sum z, one_smul]
  have hs_supp : ∀ i z, z ∉ (H.coord i).symm '' K i → ∀ v, s i z v = 0 := by
    intro i z hz v
    have h0 : χ i z = 0 := by
      by_contra hne
      obtain ⟨hz_src, hyK⟩ := hχ_supp i z hne
      exact hz ⟨H.coord i z, hyK, (H.coord i).left_inv hz_src⟩
    simp [s, h0]
  have hs_sob : ∀ i, SobolevForm H 1 3 (s i) := fun i => by
    refine ⟨hs_form i, fun l i' j => ?_⟩
    rw [Nat.sub_self, isChartSobolev_zero_iff]
    have hχ_cont : ContinuousOn (fun y => χ i ((H.coord i').symm y)) (closure (H.core i')) :=
      (hχ_cd i).continuous.comp_continuousOn ((H.coord i').continuousOn_symm.mono (H.compact i').2)
    obtain ⟨Bχ, hBχ⟩ := (H.compact i').1.exists_bound_of_continuousOn hχ_cont
    have hζ_mem : Memℒp (H.target ζ l i' j) (ENNReal.ofReal (3 : ℝ)) (volume.restrict (H.core i')) :=
      isChartSobolev_zero_iff.mp (by simpa using hζ.2 l i' j)
    have hmul : Memℒp (fun y => χ i ((H.coord i').symm y) * H.target ζ l i' j y)
        (ENNReal.ofReal (3 : ℝ)) (volume.restrict (H.core i')) := by
      refine (hζ_mem.const_mul (max Bχ 0)).mono ?_ ?_
      · exact ((hχ_cont.mono subset_closure).aestronglyMeasurable (H.isOpen i').measurableSet).mul hζ_mem.1
      · refine (ae_restrict_iff' (H.isOpen i').measurableSet).2
          (Eventually.of_forall fun y hy => ?_)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right Bχ 0)]
        exact mul_le_mul_of_nonneg_right ((hBχ y (subset_closure hy)).trans (le_max_left Bχ 0)) (norm_nonneg _)
    refine hmul.ae_eq ?_
    refine (ae_restrict_iff' (H.isOpen i').measurableSet).2 (Eventually.of_forall fun y _ => ?_)
    simp only [Cover.target, Cover.components, s, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
  -- Approximate each `s i` by a smooth form `t i` vanishing on an open `O i ⊇ F`.
  let δ_i : ℝ := ε / ((H.count : ℝ) + 1)
  have hδ_i_pos : 0 < δ_i := div_pos hε (by positivity)
  have happrox_i : ∀ i : Fin H.count,
      ∃ (t : NormalizedSections J a.domain a.u) (O : Set a.domain.curve.N),
        Form a t ∧
        (∀ l' i' j', ContDiffOn ℝ ∞ (H.target t l' i' j') (H.core i')) ∧
        IsOpen O ∧ F ⊆ O ∧ (∀ z ∈ O, t z = 0) ∧
        SobolevForm H 1 3 t ∧
        formNorm H 1 3 (t - s i) < δ_i := by
    intro i
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := (hK_comp i).exists_cthickening_subset_open (H.isOpen i) (hK_core i)
    let W_i : Set PlaneCoord := Metric.thickening (r₀ / 2) (K i)
    let K_th : Set PlaneCoord := Metric.cthickening (r₀ / 2) (K i)
    have hWi_open : IsOpen W_i := Metric.isOpen_thickening
    have hK_Wi : K i ⊆ W_i := Metric.self_subset_thickening (half_pos hr₀_pos) _
    have hWi_Kth : W_i ⊆ K_th := Metric.thickening_subset_cthickening _ _
    have hKth_comp : IsCompact K_th := (hK_comp i).cthickening
    have hKth_core : K_th ⊆ H.core i :=
      (Metric.cthickening_mono (by linarith) _).trans hr₀_sub
    -- Uniform bound for `t - s i` supported in `K_th`.
    have hC_tr_ex : ∀ i' : Fin H.count, ∃ C : ℝ, 0 < C ∧
        ∀ u : NormalizedSections J a.domain a.u,
          (∀ z, ∃ L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)),
            u z = ⇑L) →
          (∀ z, z ∉ (H.coord i).symm '' K_th → ∀ v, u z v = 0) →
          (∀ l j, IsChartSobolev (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target u l i j)) →
          ∀ l' j', IsChartSobolev (H.core i') 0 (ENNReal.ofReal (3 : ℝ)) (H.target u l' i' j') ∧
            chartSobolevNorm (H.core i') 0 (ENNReal.ofReal (3 : ℝ)) (H.target u l' i' j') ≤
              C * ∑ l : Fin 2, ∑ j : Fin H.dim,
                chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target u l i j) :=
      fun i' => supported_target_norm_le H i i' hKth_comp hKth_core 0 hp3
    choose C_tr hC_tr_pos hC_tr using hC_tr_ex
    let U₀ : Set PlaneCoord :=
      (H.coord i).target ∩
        (fun y => a.u (a.domain.curve.ν ((H.coord i).symm y))) ⁻¹' (chartAt V (H.center i)).source
    have hU₀ : IsOpen U₀ :=
      (a.smooth.continuous.comp_continuousOn (H.coord i).continuousOn_symm).isOpen_inter_preimage
        (H.coord i).open_target (chartAt V (H.center i)).open_source
    have hrel : IsChartRelCompact (H.core i) U₀ :=
      ⟨(H.compact i).1, fun y hy => ⟨(H.compact i).2 hy, H.fits i y hy⟩⟩
    have hA_cd : ∀ r : ℕ,
        ContDiffOn ℝ (r : WithTop ℕ∞) (fun y p q => antiProjMatrix H i y p q) U₀ := fun r =>
      contDiffOn_pi.mpr fun p => contDiffOn_pi.mpr fun q =>
        (antiProjMatrix_contDiffOn H i p q).of_le (by exact_mod_cast le_top)
    obtain ⟨C_m, hC_m_pos, hM_mul⟩ := chartCalculus.2.2.1 (Fin 2 × Fin H.dim) U₀ hU₀
      (antiProjMatrix H i) hA_cd 0 (ENNReal.ofReal (3 : ℝ)) hp3 (H.core i) (H.isOpen i) hrel
    let B_i : ℝ := 2 * (H.dim : ℝ) * (∑ i' : Fin H.count, C_tr i') * C_m + 1
    have hBi_pos : 0 < B_i := by
      have hsum : 0 ≤ ∑ i' : Fin H.count, C_tr i' :=
        Finset.sum_nonneg fun i' _ => (hC_tr_pos i').le
      positivity
    -- Finite set in chart `i`.
    let F_i : Set PlaneCoord := (H.coord i) '' (F ∩ (H.coord i).source)
    have hFi_fin : F_i.Finite := (hF.subset Set.inter_subset_left).image _
    -- Approximate each component `H.target (s i) l i j` away from `F_i`.
    let η_comp : ℝ := δ_i / (B_i * (2 * (H.dim : ℝ) + 1))
    have hη_comp_pos : 0 < η_comp := div_pos hδ_i_pos (by positivity)
    have hcomp_approx : ∀ (l : Fin 2) (j : Fin H.dim),
        ∃ (g : PlaneCoord → ℝ) (K' : Set PlaneCoord),
          ContDiff ℝ ∞ g ∧ IsCompact K' ∧ K' ⊆ W_i ∧ Disjoint K' F_i ∧
          (∀ y ∉ K', g y = 0) ∧
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
            (fun y => g y - H.target (s i) l i j y) < η_comp := by
      intro l j
      have hsupp_ij : ∀ y ∈ H.core i, y ∉ K i → H.target (s i) l i j y = 0 := by
        intro y hy_core hyK
        have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure hy_core)
        have hnot : (H.coord i).symm y ∉ (H.coord i).symm '' K i := by
          rintro ⟨y', hy'K, heq⟩
          have hy'_tgt : y' ∈ (H.coord i).target := (H.compact i).2 (subset_closure (hK_core i hy'K))
          have h1 := congrArg (H.coord i) heq
          rw [(H.coord i).right_inv hy'_tgt, (H.coord i).right_inv hy_tgt] at h1
          exact hyK (h1 ▸ hy'K)
        simp only [Cover.target, Cover.components, hs_supp i _ hnot, map_zero, Pi.zero_apply]
      exact exists_smooth_approx_away_plane (H.isOpen i) hWi_open (hK_comp i) hK_Wi
        (hWi_Kth.trans hKth_core) hFi_fin (by simpa using (hs_sob i).2 l i j) hsupp_ij hη_comp_pos
    choose g K' hg_cd hK'_comp hK'_Wi hK'_disj hK'_supp hg_lt using hcomp_approx
    -- Combine compact supports `K_moll := ⋃ l, ⋃ j, K' l j ⊆ W_i ⊆ K_th`.
    let K_moll : Set PlaneCoord := ⋃ l : Fin 2, ⋃ j : Fin H.dim, K' l j
    have hKmoll_comp : IsCompact K_moll :=
      isCompact_iUnion fun l => isCompact_iUnion fun j => hK'_comp l j
    have hKmoll_Wi : K_moll ⊆ W_i :=
      Set.iUnion_subset fun l => Set.iUnion_subset fun j => hK'_Wi l j
    have hKmoll_Kth : K_moll ⊆ K_th := hKmoll_Wi.trans hWi_Kth
    have hKmoll_core : K_moll ⊆ H.core i := hKmoll_Kth.trans hKth_core
    have hKmoll_disj : Disjoint K_moll F_i := by
      rw [Set.disjoint_iUnion_left]
      intro l
      rw [Set.disjoint_iUnion_left]
      intro j
      exact hK'_disj l j
    -- Define `t := antiProj (reconstructSection H i g)` and `O := ((H.coord i).symm '' K_moll)ᶜ`.
    let t : NormalizedSections J a.domain a.u := antiProj (reconstructSection H i g)
    let O : Set a.domain.curve.N := ((H.coord i).symm '' K_moll)ᶜ
    have ht_form : Form a t := antiProj_form (reconstructSection_linear H i g)
    have hKmoll_img_closed : IsClosed ((H.coord i).symm '' K_moll) :=
      (hKmoll_comp.image_of_continuousOn ((H.coord i).continuousOn_symm.mono
        (hKmoll_core.trans (subset_closure.trans (H.compact i).2)))).isClosed
    have hO_open : IsOpen O := hKmoll_img_closed.isOpen_compl
    have hF_sub_O : F ⊆ O := by
      intro z hzF hz_img
      obtain ⟨y, hyKmoll, rfl⟩ := hz_img
      have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure (hKmoll_core hyKmoll))
      have hz_src : (H.coord i).symm y ∈ (H.coord i).source := (H.coord i).map_target hy_tgt
      have hy_Fi : y ∈ F_i := ⟨(H.coord i).symm y, ⟨hzF, hz_src⟩, (H.coord i).right_inv hy_tgt⟩
      exact Set.disjoint_left.mp hKmoll_disj hyKmoll hy_Fi
    have ht_supp : ∀ z, z ∉ (H.coord i).symm '' K_moll → ∀ v, t z v = 0 := by
      intro z hz v
      have hrec0 : ∀ w, reconstructSection H i g z w = 0 := by
        intro w
        by_cases hmem : z ∈ (H.coord i).source ∧ H.coord i z ∈ H.core i
        · have hy_not : H.coord i z ∉ K_moll := fun h =>
            hz ⟨H.coord i z, h, (H.coord i).left_inv hmem.1⟩
          have hg0 : ∀ l j, g l j (H.coord i z) = 0 := fun l j =>
            hK'_supp l j _ fun h => hy_not (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨j, h⟩⟩)
          simp only [reconstructSection, hmem.1, hmem.2, and_self, ite_true]
          have hvec0 : ∀ l, (fun j => g l j (H.coord i z)) = 0 := fun l => funext fun j => hg0 l j
          simp [hvec0]
        · simp [reconstructSection, hmem]
      simp [t, antiProj, hrec0]
    have ht_zero_O : ∀ z ∈ O, t z = 0 := fun z hz => funext fun v => ht_supp z hz v
    -- Smoothness of `t` on `H.core i`.
    have ht_cd_i : ∀ l j, ContDiffOn ℝ ∞ (H.target t l i j) (H.core i) := by
      intro l j
      have hsum_cd : ContDiffOn ℝ ∞
          (fun y => ∑ q : Fin 2 × Fin H.dim, antiProjMatrix H i y (l, j) q * g q.1 q.2 y)
          (H.core i) := by
        refine ContDiffOn.sum fun q _ => ?_
        have hM : ContDiffOn ℝ ∞ (fun y => antiProjMatrix H i y (l, j) q) (H.core i) :=
          (antiProjMatrix_contDiffOn H i (l, j) q).mono
            (fun y hy => ⟨(H.compact i).2 (subset_closure hy), H.fits i y (subset_closure hy)⟩)
        exact hM.mul (hg_cd q.1 q.2).contDiffOn
      refine hsum_cd.congr fun y hy => ?_
      rw [target_antiProj_eq_mulVec H i (reconstructSection_linear H i g) hy l j]; simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [target_reconstructSection H i g hy q.1 q.2]
    -- Smoothness of `t` on every `H.core i'`.
    have ht_cd_all : ∀ l' i' j', ContDiffOn ℝ ∞ (H.target t l' i' j') (H.core i') := by
      intro l' i' j' y' hy'
      refine (ContDiffAt.contDiffWithinAt ?_)
      by_cases hmem : (H.coord i').symm y' ∈ (H.coord i).symm '' K_moll
      · obtain ⟨y, hyKmoll, hzy⟩ := hmem
        have hy_tgt : y ∈ (H.coord i).target := (H.compact i).2 (subset_closure (hKmoll_core hyKmoll))
        have hy'_tgt : y' ∈ (H.coord i').target := (H.compact i').2 (subset_closure hy')
        have hy'_ov : y' ∈ overlapDomain H H i i' := by
          refine ⟨hy'_tgt, ?_, ?_, H.fits i' y' (subset_closure hy')⟩
          · rw [← hzy]; exact (H.coord i).map_target hy_tgt
          · rw [← hzy, (H.coord i).right_inv hy_tgt]; exact hKmoll_core hyKmoll
        have hΦ_cd : ContDiffAt ℝ ∞ (fun u => H.coord i ((H.coord i').symm u)) y' := by
          have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (H.coord i').symm y' :=
            (H.inv i').contMDiffAt ((H.coord i').open_target.mem_nhds hy'_tgt)
          have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (H.coord i) ((H.coord i').symm y') :=
            (H.smooth i).contMDiffAt ((H.coord i).open_source.mem_nhds hy'_ov.2.1)
          exact contMDiffAt_iff_contDiffAt.mp (h2.comp y' h1)
        have hsum_at : ContDiffAt ℝ ∞
            (fun u => ∑ q : Fin 2 × Fin H.dim,
              targetTransMatrix H H i i' u (l', j') q *
                H.target t q.1 i q.2 (H.coord i ((H.coord i').symm u))) y' := by
          refine ContDiffAt.sum fun q _ => ?_
          have hM : ContDiffAt ℝ ∞ (fun u => targetTransMatrix H H i i' u (l', j') q) y' :=
            (targetTransMatrix_contDiffOn H H i i' (l', j') q).contDiffAt
              ((isOpen_overlapDomain H H i i').mem_nhds hy'_ov)
          have hf : ContDiffAt ℝ ∞
              (fun u => H.target t q.1 i q.2 (H.coord i ((H.coord i').symm u))) y' :=
            ContDiffAt.comp (g := H.target t q.1 i q.2) y' ((ht_cd_i q.1 q.2).contDiffAt ((H.isOpen i).mem_nhds hy'_ov.2.2.1)) hΦ_cd
          exact hM.mul hf
        refine hsum_at.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_overlapDomain H H i i').mem_nhds hy'_ov] with u hu
        exact target_eq_mulVec H H i i' (fun z => (ht_form z).1) hu l' j'
      · have hnbd : {u | (H.coord i').symm u ∈ O} ∈ 𝓝 y' :=
          ((H.coord i').continuousOn_symm.continuousAt
            ((H.coord i').open_target.mem_nhds ((H.compact i').2 (subset_closure hy')))).preimage_mem_nhds
            (hO_open.mem_nhds hmem)
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hnbd] with u hu
        simp only [Cover.target, Cover.components, ht_supp _ hu, map_zero, Pi.zero_apply]
    have ht_sob : SobolevForm H 1 3 t :=
      sobolevForm_of_continuousOn H ht_form fun l' i' j' => (ht_cd_all l' i' j').continuousOn
    -- Estimate `formNorm H 1 3 (t - s i) < δ_i`.
    have hdiff_form : Form a (t - s i) := (sobolevForm_sub H ht_sob (hs_sob i)).1
    have hdiff_supp : ∀ z, z ∉ (H.coord i).symm '' K_th → ∀ v, (t - s i) z v = 0 := by
      intro z hz v
      have hz1 : z ∉ (H.coord i).symm '' K_moll := fun h => hz (Set.image_mono hKmoll_Kth h)
      have hz2 : z ∉ (H.coord i).symm '' K i := fun h =>
        hz (Set.image_mono (hK_Wi.trans hWi_Kth) h)
      change t z v - s i z v = 0
      rw [ht_supp z hz1 v, hs_supp i z hz2 v, sub_self]
    have hdiff_vec_sob : IsChartSobolevVec (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
        (fun u (q : Fin 2 × Fin H.dim) => g q.1 q.2 u - H.target (s i) q.1 i q.2 u) := fun q =>
      isChartSobolev_zero_iff.mpr
        ((isChartSobolev_zero_iff.mp (by
          have h := sobolevForm_of_continuousOn H (antiProj_form (reconstructSection_linear H i g))
            (fun l' i' j' => (ht_cd_all l' i' j').continuousOn)
          exact isChartSobolev_zero_iff.mpr (by
            have hcont : ContinuousOn (g q.1 q.2) (closure (H.core i)) :=
              (hg_cd q.1 q.2).continuous.continuousOn
            obtain ⟨Bg, hBg⟩ := (H.compact i).1.exists_bound_of_continuousOn hcont
            have hfin : volume (H.core i) < (⊤ : ℝ≥0∞) :=
              (measure_mono subset_closure).trans_lt (H.compact i).1.measure_lt_top
            haveI : IsFiniteMeasure (volume.restrict (H.core i)) :=
              ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
            exact Memℒp.of_bound (hg_cd q.1 q.2).continuous.aestronglyMeasurable Bg
              ((ae_restrict_iff' (H.isOpen i).measurableSet).2
                (Eventually.of_forall fun y hy => hBg y (subset_closure hy)))))).sub
          (isChartSobolev_zero_iff.mp (by simpa using (hs_sob i).2 q.1 i q.2)))
    obtain ⟨hm_sob, hm_le⟩ := hM_mul _ hdiff_vec_sob
    have heq_target : ∀ q : Fin 2 × Fin H.dim,
        (fun u => Matrix.mulVec (antiProjMatrix H i u)
          (fun r => g r.1 r.2 u - H.target (s i) r.1 i r.2 u) q) =ᵐ[volume.restrict (H.core i)]
          H.target (t - s i) q.1 i q.2 := fun q =>
      (ae_restrict_iff' (H.isOpen i).measurableSet).2 (Eventually.of_forall fun u hu => by
        have hts : H.target (t - s i) q.1 i q.2 u =
            H.target t q.1 i q.2 u - H.target (s i) q.1 i q.2 u := by
          simp only [Cover.target, Cover.components, Pi.sub_apply, map_sub]
        have hs_eq : H.target (s i) q.1 i q.2 u =
            ∑ r : Fin 2 × Fin H.dim, antiProjMatrix H i u q r * H.target (s i) r.1 i r.2 u := by
          have hanti_s : H.target (antiProj (s i)) q.1 i q.2 u = H.target (s i) q.1 i q.2 u := by
            simp only [Cover.target, Cover.components, antiProj_eq_self (hs_form i)]
          rw [← hanti_s, target_antiProj_eq_mulVec H i (fun z => (hs_form i z).1) hu q.1 q.2]; simp only [Matrix.mulVec, dotProduct]
        have ht_eq : H.target t q.1 i q.2 u =
            ∑ r : Fin 2 × Fin H.dim, antiProjMatrix H i u q r * g r.1 r.2 u := by
          rw [target_antiProj_eq_mulVec H i (reconstructSection_linear H i g) hu q.1 q.2]; simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [target_reconstructSection H i g hu r.1 r.2]
        rw [hts, ht_eq, hs_eq]
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib])
    have hdiff_sob_i : ∀ l j, IsChartSobolev (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
        (H.target (t - s i) l i j) := fun l j =>
      (chartCalculus.1 (H.core i) (H.isOpen i) 0 _ hp3 _ _ (heq_target (l, j)) (hm_sob (l, j))).1
    have hsum_i : ∑ l : Fin 2, ∑ j : Fin H.dim,
        chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target (t - s i) l i j) ≤
        C_m * ∑ l : Fin 2, ∑ j : Fin H.dim,
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
            (fun u => g l j u - H.target (s i) l i j u) := by
      rw [← Fintype.sum_prod_type (f := fun q : Fin 2 × Fin H.dim =>
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target (t - s i) q.1 i q.2)),
        ← Fintype.sum_prod_type (f := fun q : Fin 2 × Fin H.dim =>
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
            (fun u => g q.1 q.2 u - H.target (s i) q.1 i q.2 u))]
      have h1 : ∑ q : Fin 2 × Fin H.dim,
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ)) (H.target (t - s i) q.1 i q.2) =
          chartSobolevNormVec (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
            (fun u => Matrix.mulVec (antiProjMatrix H i u)
              (fun r => g r.1 r.2 u - H.target (s i) r.1 i r.2 u)) :=
        Finset.sum_congr rfl fun q _ =>
          (chartCalculus.1 (H.core i) (H.isOpen i) 0 _ hp3 _ _ (heq_target q) (hm_sob q)).2.2.symm
      rw [h1]
      exact hm_le
    have hform_le : formNorm H 1 3 (t - s i) ≤
        B_i * ∑ l : Fin 2, ∑ j : Fin H.dim,
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
            (fun u => g l j u - H.target (s i) l i j u) := by
      have hS_nn : 0 ≤ ∑ l : Fin 2, ∑ j : Fin H.dim,
          chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
            (fun u => g l j u - H.target (s i) l i j u) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      calc formNorm H 1 3 (t - s i)
          = ∑ l' : Fin 2, ∑ i' : Fin H.count, ∑ j' : Fin H.dim,
              chartSobolevNorm (H.core i') 0 (ENNReal.ofReal (3 : ℝ))
                (H.target (t - s i) l' i' j') := by
            simp only [formNorm, Cover.norm, Nat.sub_self]
        _ ≤ ∑ _l' : Fin 2, ∑ i' : Fin H.count, ∑ _j' : Fin H.dim,
              (C_tr i' * ∑ l : Fin 2, ∑ j : Fin H.dim,
                chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
                  (H.target (t - s i) l i j)) := by
            refine Finset.sum_le_sum fun l' _ => Finset.sum_le_sum fun i' _ =>
              Finset.sum_le_sum fun j' _ => ?_
            exact (hC_tr i' (t - s i) (fun z => (hdiff_form z).1) hdiff_supp hdiff_sob_i l' j').2
        _ = (2 * (H.dim : ℝ) * ∑ i' : Fin H.count, C_tr i') *
              (∑ l : Fin 2, ∑ j : Fin H.dim,
                chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
                  (H.target (t - s i) l i j)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
            push_cast
            ring
        _ ≤ (2 * (H.dim : ℝ) * ∑ i' : Fin H.count, C_tr i') *
              (C_m * ∑ l : Fin 2, ∑ j : Fin H.dim,
                chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
                  (fun u => g l j u - H.target (s i) l i j u)) :=
            mul_le_mul_of_nonneg_left hsum_i
              (by have := Finset.sum_nonneg fun i' (_ : i' ∈ Finset.univ) => (hC_tr_pos i').le; positivity)
        _ = (2 * (H.dim : ℝ) * (∑ i' : Fin H.count, C_tr i') * C_m) *
              (∑ l : Fin 2, ∑ j : Fin H.dim,
                chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
                  (fun u => g l j u - H.target (s i) l i j u)) := by ring
        _ ≤ B_i * ∑ l : Fin 2, ∑ j : Fin H.dim,
              chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
                (fun u => g l j u - H.target (s i) l i j u) :=
            mul_le_mul_of_nonneg_right (by dsimp only [B_i]; linarith) hS_nn
    have hsum_comp_le : ∑ l : Fin 2, ∑ j : Fin H.dim,
        chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
          (fun u => g l j u - H.target (s i) l i j u) ≤ (2 * (H.dim : ℝ)) * η_comp := by
      calc ∑ l : Fin 2, ∑ j : Fin H.dim,
            chartSobolevNorm (H.core i) 0 (ENNReal.ofReal (3 : ℝ))
              (fun u => g l j u - H.target (s i) l i j u)
          ≤ ∑ _l : Fin 2, ∑ _j : Fin H.dim, η_comp :=
            Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => (hg_lt l j).le
        _ = (2 * (H.dim : ℝ)) * η_comp := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have hform_lt : formNorm H 1 3 (t - s i) < δ_i := by
      calc formNorm H 1 3 (t - s i)
          ≤ B_i * ((2 * (H.dim : ℝ)) * η_comp) :=
            hform_le.trans (mul_le_mul_of_nonneg_left hsum_comp_le hBi_pos.le)
        _ < B_i * ((2 * (H.dim : ℝ) + 1) * η_comp) := by
            refine mul_lt_mul_of_pos_left ?_ hBi_pos
            exact mul_lt_mul_of_pos_right (by linarith) hη_comp_pos
        _ = δ_i := by
            dsimp only [η_comp]
            field_simp [hBi_pos.ne']; ring
    exact ⟨t, O, ht_form, ht_cd_all, hO_open, hF_sub_O, ht_zero_O, ht_sob, hform_lt⟩
  choose t O ht_form ht_cd hO_open hF_sub ht_zero ht_sob ht_lt using happrox_i
  -- Sum `φ := ∑ i, t i` and intersect `O_all := ⋂ i, O i`.
  let φ : NormalizedSections J a.domain a.u := ∑ i : Fin H.count, t i
  let O_all : Set a.domain.curve.N := ⋂ i : Fin H.count, O i
  have hφ_sob : SobolevForm H 1 3 φ := sobolevForm_sum Finset.univ H t fun i _ => ht_sob i
  have hφ_cd : ∀ l' i' j', ContDiffOn ℝ ∞ (H.target φ l' i' j') (H.core i') := by
    intro l' i' j'
    have hsum_eq : H.target φ l' i' j' = fun y => ∑ i : Fin H.count, H.target (t i) l' i' j' y := by
      funext y
      simp only [Cover.target, Cover.components, φ]
      have heval : ∀ (S : Finset (Fin H.count)) (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z),
          (∑ i ∈ S, t i) z v = ∑ i ∈ S, t i z v := by
        intro S z v
        induction S using Finset.induction_on with
        | empty => simp
        | @insert i S hi ih => simp [Finset.sum_insert hi, ih]
      rw [heval, map_sum, map_sum, Finset.sum_apply]
    rw [hsum_eq]
    exact ContDiffOn.sum fun i _ => ht_cd i l' i' j'
  have hO_all_open : IsOpen O_all := isOpen_iInter_of_finite hO_open
  have hF_all : F ⊆ O_all := Set.subset_iInter hF_sub
  have hφ_zero : ∀ z ∈ O_all, φ z = 0 := by
    intro z hz
    funext v
    have heval : (∑ i : Fin H.count, t i) z v = ∑ i : Fin H.count, t i z v := by
      induction (Finset.univ : Finset (Fin H.count)) using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih => simp [Finset.sum_insert hi, ih]
    change (∑ i : Fin H.count, t i) z v = 0
    rw [heval]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz_i : z ∈ O i := Set.mem_iInter.mp hz i
    rw [ht_zero i z hz_i]
    rfl
  have hφ_close : formNorm H 1 3 (φ - ζ) < ε := by
    have hsub_eq : φ - ζ = ∑ i : Fin H.count, (t i - s i) := by
      conv_lhs => rw [hζ_eq_sum]
      dsimp only [φ]
      rw [← Finset.sum_sub_distrib]
    have hsum_amb : toAmbient H (φ - ζ) (sobolevForm_sub H hφ_sob hζ) =
        ∑ i : Fin H.count, toAmbient H (t i - s i) (sobolevForm_sub H (ht_sob i) (hs_sob i)) :=
      (toAmbient_congr H _ _ hsub_eq).trans
        (toAmbient_sum Finset.univ H (fun i => t i - s i) fun i => sobolevForm_sub H (ht_sob i) (hs_sob i))
    have htri : formNorm H 1 3 (φ - ζ) ≤ ∑ i : Fin H.count, formNorm H 1 3 (t i - s i) := by
      rw [formNorm_eq_sum_toAmbient H (sobolevForm_sub H hφ_sob hζ), hsum_amb]
      calc ∑ q : Fin 2 × Fin H.count × Fin H.dim,
            ‖(∑ i : Fin H.count,
              toAmbient H (t i - s i) (sobolevForm_sub H (ht_sob i) (hs_sob i))) q‖
          ≤ ∑ q : Fin 2 × Fin H.count × Fin H.dim, ∑ i : Fin H.count,
              ‖toAmbient H (t i - s i) (sobolevForm_sub H (ht_sob i) (hs_sob i)) q‖ := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [Finset.sum_apply]
            exact norm_sum_le _ _
        _ = ∑ i : Fin H.count, ∑ q : Fin 2 × Fin H.count × Fin H.dim,
              ‖toAmbient H (t i - s i) (sobolevForm_sub H (ht_sob i) (hs_sob i)) q‖ := Finset.sum_comm
        _ = ∑ i : Fin H.count, formNorm H 1 3 (t i - s i) :=
            Finset.sum_congr rfl fun i _ => (formNorm_eq_sum_toAmbient H _).symm
    calc formNorm H 1 3 (φ - ζ)
        ≤ ∑ i : Fin H.count, formNorm H 1 3 (t i - s i) := htri
      _ ≤ ∑ _i : Fin H.count, δ_i := Finset.sum_le_sum fun i _ => (ht_lt i).le
      _ = (H.count : ℝ) * δ_i := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ < ((H.count : ℝ) + 1) * δ_i := mul_lt_mul_of_pos_right (by linarith) hδ_i_pos
      _ = ε := mul_div_cancel₀ ε (by positivity)
  exact ⟨φ, O_all, hφ_sob.1, hφ_cd, hO_all_open, hF_all, hφ_zero, hφ_sob, hφ_close⟩

end ImplicitAtlas.Impl.Full.GW.PerturbationExists
end
