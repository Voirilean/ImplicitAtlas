import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.NeckCutStages
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.ConstOrbitStage
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.MetricContinuity

/-!
# Uniform `L²` upper bounds and endpoint metric comparison (`EndpointL2Metric.lean`)

Provides the `L`-independent `L²` quadratic form bounds on the gluing-adapted space
`Aux (C₁.n + C₂.n) × D.F.transport.W`:
1. `exists_constOrbit_metric_close`: open neighborhood `O` of the diagonal in `T.M × T.M`
   where `S_q.g.transport.map` distorts the constant-orbit metric `g_q` by at most `1/2`.
2. `exists_neck_unif_diag`: threshold `L_O` so that for all `L ≥ L_O`, `τ : unitInterval`,
   and `|y 1| < 1`, `(q.loop (y 0), floerPoint (neckDeformStage P L hL τ).map y) ∈ O`.
3. `exists_fixed_stage_l2_bound`: fixed `L²`-vs-`W^{k,2}` bound for any `FloerStage` and
   `FloerSourceModel` (applied to `m₁.src`, `m₂.src`, and `S_q.g.toTrivialization.srcRef`).
4. `exists_uniform_l2_bounds`: `L`-independent `C_L2 > 0` and `L_met` such that for `L ≥ L_met`,
   `B₁ e e ≤ (C_L2 * ‖e‖)^2`, `B₂ e e ≤ 3 * B₁ e e`, and `B₂ e e ≤ (2 * C_L2 * ‖e‖)^2`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal ContDiff Manifold

section EndpointL2MetricHelpers

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Local `L²` integral bound by `chartSobolevNorm` squared on an open set `V`. -/
private theorem lintegral_sq_le_chartSobolevNorm_sq' {V : Set PlaneCoord} (hV : IsOpen V)
    {m : ℕ} {f : PlaneCoord → ℝ} (hf : IsChartSobolev V m 2 f) :
    ∫⁻ y in V, ENNReal.ofReal ((f y) ^ 2) ≤ ENNReal.ofReal ((chartSobolevNorm V m 2 f) ^ 2) := by
  have hne : chartSobolevENorm V m 2 f ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hV hf
  have hpow : (chartSobolevENorm V m 2 f) ^ (2 : ℝ) = chartSobolevNormPow V m 2 f := by
    unfold chartSobolevENorm; rw [← ENNReal.rpow_mul]; norm_num
  have hle : ∫⁻ y in V, ENNReal.ofReal ((f y) ^ 2) ≤ chartSobolevNormPow V m 2 f := by
    refine le_iInf₂ fun G hG => ?_
    rw [Tube.jetPow_eq]
    have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
    have hae : f =ᵐ[volume.restrict V] G (0, 0) := (hG (0, 0) h00).1
    have heq : ∫⁻ y in V, ENNReal.ofReal ((f y) ^ 2) = ∫⁻ y in V, ENNReal.ofReal ((G (0, 0) y) ^ 2) :=
      lintegral_congr_ae (hae.mono fun y hy => by dsimp only; rw [hy])
    rw [heq]
    exact Finset.single_le_sum (f := fun ab => ∫⁻ y in V, ENNReal.ofReal ((G ab y) ^ 2))
      (fun _ _ => zero_le _) h00
  refine hle.trans_eq ?_
  rw [← hpow, ← ENNReal.ofReal_toReal hne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
  norm_cast

/-- Tail `L²` integral bound by `floerTailNorm` squared on `endPeriod cut` (`0 ≤ δ, 0 ≤ cut`). -/
private theorem lintegral_tail_sq_le_floerTailNorm_sq' {n m : ℕ} {δ₀ cut : ℝ}
    (hδ : 0 ≤ δ₀) (hcut : 0 ≤ cut) {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ₀ cut f) :
    ∑ i : Fin n, ∫⁻ y in endPeriod cut, ENNReal.ofReal ((f y i) ^ 2) ≤
      ENNReal.ofReal ((floerTailNorm m δ₀ cut f) ^ 2) := by
  have hpow_lt : (⨅ G, ⨅ (_ : FloerTailJet m cut f G), floerTailJetPow m δ₀ cut G) < ⊤ := by
    obtain ⟨G, hG, hlt⟩ := hf
    exact lt_of_le_of_lt (iInf₂_le G hG) hlt
  have hle : (∑ i : Fin n, ∫⁻ y in endPeriod cut, ENNReal.ofReal ((f y i) ^ 2)) ≤
      ⨅ G, ⨅ (_ : FloerTailJet m cut f G), floerTailJetPow m δ₀ cut G := by
    refine le_iInf₂ fun G hG => Finset.sum_le_sum fun i _ => ?_
    have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
    have hsub_m : volume.restrict (endPeriod cut) ≤ volume.restrict (endStrip cut) := by
      have hnull : volume {y : PlaneCoord | y 1 = cut} = 0 := by
        let S : Submodule ℝ PlaneCoord := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
        have hSne : S ≠ ⊤ := by
          intro htop
          have hmem : (planeDir 1 : PlaneCoord) ∈ S := by rw [htop]; trivial
          have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hmem
          simp [planeDir] at h1
        have heq : {y : PlaneCoord | y 1 = cut} = (fun y => y + -(cut • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
          ext y; change y 1 = cut ↔ (y + -(cut • planeDir 1)) 1 = 0
          have : (y + -(cut • planeDir 1) : PlaneCoord) 1 = y 1 - cut := by simp [planeDir, sub_eq_add_neg]
          rw [this, sub_eq_zero]
        rw [heq, measure_preimage_add_right]
        exact Measure.addHaar_submodule volume S hSne
      refine Measure.le_iff.2 fun s _ => ?_
      rw [Measure.restrict_apply', Measure.restrict_apply']
      · calc volume (s ∩ endPeriod cut)
            ≤ volume ((s ∩ endStrip cut) ∪ {y : PlaneCoord | y 1 = cut}) := measure_mono fun y ⟨hys, hyp⟩ => by
              rcases lt_or_eq_of_le hyp.2.2 with hlt | heq
              · exact Or.inl ⟨hys, hlt⟩
              · exact Or.inr heq.symm
          _ ≤ volume (s ∩ endStrip cut) + volume {y : PlaneCoord | y 1 = cut} := measure_union_le _ _
          _ = volume (s ∩ endStrip cut) := by rw [hnull, add_zero]
      · exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
      · exact measurableSet_endPeriod' cut
    have hae : (fun y => f y i) =ᵐ[volume.restrict (endPeriod cut)] G i (0, 0) :=
      ae_mono hsub_m (hG i (0, 0) h00).1
    have h1 : ∫⁻ y in endPeriod cut, ENNReal.ofReal ((f y i) ^ 2) =
        ∫⁻ y in endPeriod cut, ENNReal.ofReal ((G i (0, 0) y) ^ 2) :=
      lintegral_congr_ae (hae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
    rw [h1]
    have h2 : ∫⁻ y in endPeriod cut, ENNReal.ofReal ((G i (0, 0) y) ^ 2) ≤
        ∫⁻ y in endPeriod cut, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ₀ * y 1)) := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_endPeriod' cut) fun y hy => ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 1 ≤ Real.exp (2 * δ₀ * y 1) := Real.one_le_exp (by nlinarith [hy.2.2])
      nlinarith [sq_nonneg (G i (0, 0) y)]
    exact h2.trans (Finset.single_le_sum
      (f := fun ab => ∫⁻ y in endPeriod cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ₀ * y 1)))
      (fun _ _ => zero_le _) h00)
  refine hle.trans_eq ?_
  unfold floerTailNorm
  set I := ⨅ G, ⨅ (_ : FloerTailJet m cut f G), floerTailJetPow m δ₀ cut G
  have hI_ne : I ≠ ⊤ := hpow_lt.ne
  have hrt_ne : I ^ (1 / (2 : ℝ)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hI_ne
  rw [show (I ^ (1 / (2 : ℝ))).toReal ^ 2 = (I ^ (1 / (2 : ℝ))).toReal ^ (2 : ℝ) by norm_cast,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hrt_ne, ← ENNReal.rpow_mul]
  norm_num

/-- Open neighborhood `O` of the diagonal in `T.M × T.M` on which parallel transport `tr.map`
distorts the constant-orbit metric `g_q(x)(v, v) = (constOrbitStage m₁ A₁).floerMetric 0 x v v`
by at most `1 / 2`, giving `(1/2) g_q(x₀)(v, v) ≤ g_q(x₁)(tr v, tr v) ≤ (3/2) g_q(x₀)(v, v)`. -/
private theorem exists_input_metric_close
    (F : FloerCylinderInput) (tr : FloerRealTransport F.target)
    (hmet_ex : ∀ (a : F.target.M) {K : Set F.target.E}, IsCompact K →
      K ⊆ (extChartAt F.target.I a).target →
      ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
        ∀ (s : ℝ), ∀ y ∈ K, ∀ v : F.target.E,
          c_lo * ‖v‖ ^ 2 ≤ gAt F s a y v v ∧ gAt F s a y v v ≤ c_hi * ‖v‖ ^ 2) :
    ∃ O : Set (F.target.M × F.target.M), IsOpen O ∧ (∀ x : F.target.M, (x, x) ∈ O) ∧
      ∀ (x₀ x₁ : F.target.M), (x₀, x₁) ∈ O → ∀ v : F.target.E,
        (1 / 2 : ℝ) * F.floerMetric 0 x₀ v v ≤ F.floerMetric 0 x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ v) ∧
        F.floerMetric 0 x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ v) ≤ (3 / 2 : ℝ) * F.floerMetric 0 x₀ v v := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  haveI := F.target.σ.manifold
  haveI := F.target.compact
  haveI := F.target.hausdorff
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  have hloc : ∀ a : F.target.M, ∃ U_a : Set F.target.M, IsOpen U_a ∧ a ∈ U_a ∧
      ∀ x₀ ∈ U_a, ∀ x₁ ∈ U_a, ∀ v : F.target.E,
        |F.floerMetric 0 x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ v) - F.floerMetric 0 x₀ v v| ≤
          (1 / 2 : ℝ) * F.floerMetric 0 x₀ v v := by
    intro a
    by_cases hE_triv : Subsingleton F.target.E
    · refine ⟨Set.univ, isOpen_univ, mem_univ a, fun x₀ _ x₁ _ v => ?_⟩
      have hv0 : v = 0 := Subsingleton.elim v 0
      subst hv0
      simp [FloerCylinderInput.floerMetric]
    · obtain ⟨W₁, W₂, hW₁, hW₂, haW₁, haW₂, hsmP⟩ :=
        tr.smooth_in_charts a a (tr.diag_mem a) a a (mem_extChartAt_source a) (mem_extChartAt_source a)
      let W_int : Set F.target.E := W₁ ∩ W₂ ∩ (extChartAt F.target.I a).target
      have hW_int_open : IsOpen W_int := (hW₁.inter hW₂).inter (isOpen_extChartAt_target a)
      have ha_int : extChartAt F.target.I a a ∈ W_int := ⟨⟨haW₁, haW₂⟩, mem_extChartAt_target a⟩
      obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.1 hW_int_open (extChartAt F.target.I a a) ha_int
      let K_e : Set F.target.E := Metric.closedBall (extChartAt F.target.I a a) (r₀ / 2)
      have hKe_cpt : IsCompact K_e := isCompact_closedBall _ _
      have hKe_sub : K_e ⊆ W_int := (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball_sub
      have hKe_tgt : K_e ⊆ (extChartAt F.target.I a).target := fun _ hz => (hKe_sub hz).2
      obtain ⟨c_lo, _, hc_lo, _, hmet_bd⟩ := hmet_ex a hKe_cpt hKe_tgt
      let P_chart : F.target.E × F.target.E → (F.target.E →L[ℝ] F.target.E) := fun p =>
        let w₁ := (extChartAt F.target.I a).symm p.1
        let w₂ := (extChartAt F.target.I a).symm p.2
        (F.target.toCoords a w₂).comp ((tr.map w₁ w₂).comp (F.target.fromCoords a w₁))
      have hP_cont : ContinuousOn P_chart (W_int ×ˢ W_int) :=
        hsmP.continuousOn.mono fun z hz => ⟨hz.1.1.1, hz.2.1.2⟩
      let g_c : ℝ × F.target.E → (F.target.E →L[ℝ] F.target.E →L[ℝ] ℝ) := fun p => gAt F p.1 a p.2
      have hgc_cont : ContinuousOn g_c (Set.univ ×ˢ (extChartAt F.target.I a).target) :=
        continuousOn_gAt F a
      let E_fun : (F.target.E × F.target.E) × F.target.E → ℝ := fun z =>
        |g_c (0, z.1.2) (P_chart z.1 z.2) (P_chart z.1 z.2) - g_c (0, z.1.1) z.2 z.2| / g_c (0, z.1.1) z.2 z.2
      let S_dom : Set ((F.target.E × F.target.E) × F.target.E) :=
        (K_e ×ˢ K_e) ×ˢ Metric.sphere (0 : F.target.E) 1
      have hE_cont : ContinuousOn E_fun S_dom := by
        have hg1 : ContinuousOn (fun z : (F.target.E × F.target.E) × F.target.E => g_c (0, z.1.1)) S_dom :=
          hgc_cont.comp ((continuous_const (y := (0 : ℝ))).prod_mk (continuous_fst.comp continuous_fst)).continuousOn
            fun _ hz => ⟨mem_univ _, hKe_tgt hz.1.1⟩
        have hg2 : ContinuousOn (fun z : (F.target.E × F.target.E) × F.target.E => g_c (0, z.1.2)) S_dom :=
          hgc_cont.comp ((continuous_const (y := (0 : ℝ))).prod_mk (continuous_snd.comp continuous_fst)).continuousOn
            fun _ hz => ⟨mem_univ _, hKe_tgt hz.1.2⟩
        have hPc : ContinuousOn (fun z : (F.target.E × F.target.E) × F.target.E => P_chart z.1) S_dom :=
          hP_cont.comp continuous_fst.continuousOn fun _ hz => ⟨hKe_sub hz.1.1, hKe_sub hz.1.2⟩
        have hv : ContinuousOn (fun z : (F.target.E × F.target.E) × F.target.E => z.2) S_dom :=
          continuous_snd.continuousOn
        have hnum : ContinuousOn (fun z => |g_c (0, z.1.2) (P_chart z.1 z.2) (P_chart z.1 z.2) - g_c (0, z.1.1) z.2 z.2|) S_dom :=
          continuous_abs.comp_continuousOn (((hg2.clm_apply (hPc.clm_apply hv)).clm_apply (hPc.clm_apply hv)).sub
            ((hg1.clm_apply hv).clm_apply hv))
        have hden : ContinuousOn (fun z => g_c (0, z.1.1) z.2 z.2) S_dom :=
          (hg1.clm_apply hv).clm_apply hv
        refine hnum.div hden fun z hz => ?_
        have hnorm1 : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz.2
        have hge : c_lo * ‖z.2‖ ^ 2 ≤ g_c (0, z.1.1) z.2 z.2 := (hmet_bd 0 z.1.1 hz.1.1 z.2).1
        rw [hnorm1, one_pow, mul_one] at hge
        linarith
      have hE_pt : ∀ v ∈ Metric.sphere (0 : F.target.E) 1,
          ∃ ρ > 0, ∀ y₁ ∈ Metric.ball (extChartAt F.target.I a a) ρ,
            ∀ y₂ ∈ Metric.ball (extChartAt F.target.I a a) ρ,
            ∀ v' ∈ Metric.ball v ρ ∩ Metric.sphere (0 : F.target.E) 1,
            y₁ ∈ K_e → y₂ ∈ K_e → E_fun ((y₁, y₂), v') < 1 / 2 := by
        intro v hv
        have hmem : ((extChartAt F.target.I a a, extChartAt F.target.I a a), v) ∈ S_dom :=
          ⟨⟨Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self (by positivity)⟩, hv⟩
        have hval0 : E_fun ((extChartAt F.target.I a a, extChartAt F.target.I a a), v) = 0 := by
          have hPid : P_chart (extChartAt F.target.I a a, extChartAt F.target.I a a) =
              ContinuousLinearMap.id ℝ F.target.E := by
            dsimp only [P_chart]
            rw [(extChartAt F.target.I a).left_inv (mem_extChartAt_source a), tr.map_diag, ContinuousLinearMap.id_comp]
            exact toCoords_comp_fromCoords a a (mem_extChartAt_source a)
          dsimp only [E_fun]
          rw [hPid, ContinuousLinearMap.id_apply, sub_self, abs_zero, zero_div]
        have hc := hE_cont _ hmem
        rw [Metric.continuousWithinAt_iff] at hc
        obtain ⟨ρ, hρ, hbd⟩ := hc (1 / 2) (by norm_num)
        refine ⟨ρ, hρ, fun y₁ hy₁ y₂ hy₂ v' hv' hy₁K hy₂K => ?_⟩
        have hmem' : ((y₁, y₂), v') ∈ S_dom := ⟨⟨hy₁K, hy₂K⟩, hv'.2⟩
        have hdist : dist ((y₁, y₂), v') ((extChartAt F.target.I a a, extChartAt F.target.I a a), v) < ρ := by
          rw [Prod.dist_eq, Prod.dist_eq]
          exact max_lt (max_lt (Metric.mem_ball.1 hy₁) (Metric.mem_ball.1 hy₂)) (Metric.mem_ball.1 hv'.1)
        have hlt := hbd hmem' hdist
        rw [hval0, Real.dist_eq, sub_zero] at hlt
        exact (le_abs_self _).trans_lt hlt
      choose ρ hρ_pos hρ_bd using hE_pt
      obtain ⟨s_v, hs_v⟩ := (isCompact_sphere (0 : F.target.E) 1).elim_finite_subcover
        (fun v : Metric.sphere (0 : F.target.E) 1 => Metric.ball v.1 (ρ v.1 v.2))
        (fun _ => isOpen_ball) (fun v hv => Set.mem_iUnion.2 ⟨⟨v, hv⟩, Metric.mem_ball_self (hρ_pos v hv)⟩)
      have hs_ne : s_v.Nonempty := by
        obtain ⟨v₀, hv₀⟩ : ∃ v : F.target.E, v ≠ 0 := by
          by_contra h; push_neg at h; exact hE_triv ⟨fun x y => by rw [h x, h y]⟩
        have hv_sph : (‖v₀‖⁻¹ : ℝ) • v₀ ∈ Metric.sphere (0 : F.target.E) 1 := by
          simp [Metric.mem_sphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
        obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.1 (hs_v hv_sph)
        exact ⟨w, hw⟩
      obtain ⟨w_min, hw_min, hw_le⟩ := s_v.exists_min_image (fun v : Metric.sphere (0 : F.target.E) 1 => ρ v.1 v.2) hs_ne
      let r_a : ℝ := min (r₀ / 2) (ρ w_min.1 w_min.2)
      have hr_a : 0 < r_a := lt_min (half_pos hr₀) (hρ_pos w_min.1 w_min.2)
      let U_a : Set F.target.M :=
        (extChartAt F.target.I a).source ∩ (extChartAt F.target.I a) ⁻¹' Metric.ball (extChartAt F.target.I a a) r_a
      have hUa_open : IsOpen U_a :=
        (continuousOn_extChartAt (I := F.target.I) (x := a)).isOpen_inter_preimage
          (isOpen_extChartAt_source a) isOpen_ball
      have ha_Ua : a ∈ U_a := ⟨mem_extChartAt_source a, Metric.mem_ball_self hr_a⟩
      refine ⟨U_a, hUa_open, ha_Ua, fun x₀ hx₀ x₁ hx₁ v => ?_⟩
      by_cases hv0 : v = 0
      · subst hv0; simp [FloerCylinderInput.floerMetric]
      · let y₀ : F.target.E := extChartAt F.target.I a x₀
        let y₁ : F.target.E := extChartAt F.target.I a x₁
        have hy₀K : y₀ ∈ K_e := Metric.mem_closedBall.2 ((Metric.mem_ball.1 hx₀.2).le.trans (min_le_left _ _))
        have hy₁K : y₁ ∈ K_e := Metric.mem_closedBall.2 ((Metric.mem_ball.1 hx₁.2).le.trans (min_le_left _ _))
        let u : F.target.E := F.target.toCoords a x₀ v
        have hu0 : u ≠ 0 := by
          intro h0
          have hfv := DFunLike.congr_fun (fromCoords_comp_toCoords a x₀ hx₀.1) v
          change F.target.fromCoords a x₀ u = v at hfv
          rw [h0, map_zero] at hfv
          exact hv0 hfv.symm
        let u₁ : F.target.E := (‖u‖⁻¹ : ℝ) • u
        have hu₁_sph : u₁ ∈ Metric.sphere (0 : F.target.E) 1 := by
          simp [u₁, Metric.mem_sphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
        obtain ⟨w, hw_s, hu₁_w⟩ := Set.mem_iUnion₂.1 (hs_v hu₁_sph)
        have hlt_ρ : r_a ≤ ρ w.1 w.2 := (min_le_right _ _).trans (hw_le w hw_s)
        have hy₀_b : y₀ ∈ Metric.ball (extChartAt F.target.I a a) (ρ w.1 w.2) :=
          Metric.mem_ball.2 ((Metric.mem_ball.1 hx₀.2).trans_le hlt_ρ)
        have hy₁_b : y₁ ∈ Metric.ball (extChartAt F.target.I a a) (ρ w.1 w.2) :=
          Metric.mem_ball.2 ((Metric.mem_ball.1 hx₁.2).trans_le hlt_ρ)
        have hE_lt := hρ_bd w.1 w.2 y₀ hy₀_b y₁ hy₁_b u₁ ⟨hu₁_w, hu₁_sph⟩ hy₀K hy₁K
        have hg_pos : 0 < g_c (0, y₀) u₁ u₁ := by
          have hge : c_lo * ‖u₁‖ ^ 2 ≤ g_c (0, y₀) u₁ u₁ := (hmet_bd 0 y₀ hy₀K u₁).1
          have hnu1 : ‖u₁‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₁_sph
          rw [hnu1, one_pow, mul_one] at hge; linarith
        have hunit_bd : |g_c (0, y₁) (P_chart (y₀, y₁) u₁) (P_chart (y₀, y₁) u₁) - g_c (0, y₀) u₁ u₁| ≤
            (1 / 2 : ℝ) * g_c (0, y₀) u₁ u₁ :=
          (div_le_iff₀ hg_pos).1 hE_lt.le
        have hP_app : P_chart (y₀, y₁) u = F.target.toCoords a x₁ (tr.map x₀ x₁ v) := by
          dsimp only [P_chart, y₀, y₁, u]
          rw [(extChartAt F.target.I a).left_inv hx₀.1, (extChartAt F.target.I a).left_inv hx₁.1]
          simp only [ContinuousLinearMap.comp_apply]
          congr 2
          exact DFunLike.congr_fun (fromCoords_comp_toCoords a x₀ hx₀.1) v
        rw [floerMetric_eq_gAt F 0 a x₁ hx₁.1, floerMetric_eq_gAt F 0 a x₀ hx₀.1]
        change |g_c (0, y₁) (F.target.toCoords a x₁ (tr.map x₀ x₁ v)) (F.target.toCoords a x₁ (tr.map x₀ x₁ v)) -
            g_c (0, y₀) u u| ≤ (1 / 2 : ℝ) * g_c (0, y₀) u u
        rw [← hP_app]
        have hu_eq : u = ‖u‖ • u₁ := by
          simp [u₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu0)]
        have hsc1 : g_c (0, y₁) (P_chart (y₀, y₁) u) (P_chart (y₀, y₁) u) =
            ‖u‖ ^ 2 * g_c (0, y₁) (P_chart (y₀, y₁) u₁) (P_chart (y₀, y₁) u₁) := by
          conv_lhs => rw [hu_eq]
          simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
        have hsc0 : g_c (0, y₀) u u = ‖u‖ ^ 2 * g_c (0, y₀) u₁ u₁ := by
          conv_lhs => rw [hu_eq]
          simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
        rw [hsc1, hsc0, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
        nlinarith [sq_nonneg ‖u‖]
  choose U_a hUa_open ha_Ua hUa_bd using hloc
  obtain ⟨s_fin, hs_fin⟩ := isCompact_univ.elim_finite_subcover U_a hUa_open
    (fun x _ => Set.mem_iUnion.2 ⟨x, ha_Ua x⟩)
  let O : Set (F.target.M × F.target.M) := ⋃ a ∈ s_fin, U_a a ×ˢ U_a a
  refine ⟨O, isOpen_biUnion fun a _ => (hUa_open a).prod (hUa_open a), fun x => ?_, fun x₀ x₁ hx v => ?_⟩
  · obtain ⟨a, ha_s, hxa⟩ := Set.mem_iUnion₂.1 (hs_fin (mem_univ x))
    exact Set.mem_iUnion₂.2 ⟨a, ha_s, hxa, hxa⟩
  · obtain ⟨a, _, hx₀, hx₁⟩ := Set.mem_iUnion₂.1 hx
    have hbd := hUa_bd a x₀ hx₀ x₁ hx₁ v
    have habs := abs_le.1 hbd
    exact ⟨by linarith, by linarith⟩

/-- Open neighborhood `O` of the diagonal in `T.M × T.M` on which parallel transport `tr.map`
distorts the constant-orbit metric `g_q(x)(v, v) = (constOrbitStage m₁ A₁).floerMetric 0 x v v`
by at most `1 / 2`. -/
theorem exists_constOrbit_metric_close
    (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q) (tr : FloerRealTransport T) :
    ∃ O : Set (T.M × T.M), IsOpen O ∧ (∀ x : T.M, (x, x) ∈ O) ∧
      ∀ (x₀ x₁ : T.M), (x₀, x₁) ∈ O → ∀ v : T.E,
        let F := (constOrbitStage m₁ A₁).includeData.1.raw
        (1 / 2 : ℝ) * F.floerMetric 0 x₀ v v ≤ F.floerMetric 0 x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ v) ∧
        F.floerMetric 0 x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ v) ≤ (3 / 2 : ℝ) * F.floerMetric 0 x₀ v v :=
  exists_input_metric_close (constOrbitStage m₁ A₁).includeData.1.raw tr
    (fun a _ hKc hKs => exists_chart_metric_bounds (constOrbitStage m₁ A₁) a hKc hKs)

/-- For any open neighborhood `O` of the diagonal in `T.M × T.M`, there exists `L_O ≥ neckDeformMinL P`
such that for all `L ≥ L_O`, `τ : unitInterval`, and `|y 1| < 1`,
`(q.loop (y 0), floerPoint (neckDeformStage P L hL τ).map y) ∈ O`. -/
theorem exists_neck_unif_diag
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    {O : Set (T.M × T.M)} (hO : IsOpen O) (hO_diag : ∀ x : T.M, (x, x) ∈ O) :
    ∃ L_O : ℝ, neckDeformMinL P ≤ L_O ∧
      ∀ (L : ℝ) (hL : neckDeformMinL P ≤ L), L_O ≤ L →
        ∀ (τ : unitInterval) (y : PlaneCoord), |y 1| < 1 →
          (q.loop (y 0 : FloerTime), floerPoint (neckDeformStage P L hL τ).map y) ∈ O := by
  letI := T.σ.manifold
  letI := T.σ.finite
  -- Compactness of `[0, 1]` gives `η > 0` such that `‖v‖ ≤ η → (q.loop t, A₁.exp t v) ∈ O`
  let Φ : ℝ × (Fin A₁.n → ℝ) → T.M × T.M := fun z => (q.loop (z.1 : FloerTime), A₁.exp (z.1 : FloerTime) z.2)
  have hΦ_cont : ContinuousOn Φ {z : ℝ × (Fin A₁.n → ℝ) | z.2 ∈ A₁.dom (z.1 : FloerTime)} :=
    (q.continuous_loop.comp QuotientAddGroup.continuous_mk).comp continuous_fst |>.continuousOn.prod
      A₁.smoothExp.continuousOn
  have hpt : ∀ t : ℝ, ∃ r > 0, ∀ t' ∈ Metric.ball t r, ∀ v : Fin A₁.n → ℝ, ‖v‖ < r →
      v ∈ A₁.dom (t' : FloerTime) ∧ (q.loop (t' : FloerTime), A₁.exp (t' : FloerTime) v) ∈ O := by
    intro t
    have hdom0 : (t, (0 : Fin A₁.n → ℝ)) ∈ {z | z.2 ∈ A₁.dom (z.1 : FloerTime)} := A₁.zero _
    have hmemO : Φ (t, 0) ∈ O := by simp only [Φ, A₁.center]; exact hO_diag _
    have hopen : IsOpen ({z : ℝ × (Fin A₁.n → ℝ) | z.2 ∈ A₁.dom (z.1 : FloerTime)} ∩ Φ ⁻¹' O) :=
      hΦ_cont.isOpen_inter_preimage A₁.openDom hO
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (t, 0) ⟨hdom0, hmemO⟩
    refine ⟨r, hr, fun t' ht' v hv => @hball (t', v) (Metric.mem_ball.2 ?_)⟩
    rw [Prod.dist_eq, dist_zero_right]
    exact max_lt (Metric.mem_ball.1 ht') hv
  choose r_t hr_pos hr_bd using hpt
  obtain ⟨s_t, hs_t⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_finite_subcover
    (fun t : ℝ => Metric.ball t (r_t t)) (fun _ => isOpen_ball)
    (fun t _ => Set.mem_iUnion.2 ⟨t, Metric.mem_ball_self (hr_pos t)⟩)
  have hs_ne : s_t.Nonempty := by
    obtain ⟨t, ht, _⟩ := Set.mem_iUnion₂.1 (hs_t (Set.left_mem_Icc.2 zero_le_one))
    exact ⟨t, ht⟩
  obtain ⟨t_min, ht_min, ht_le⟩ := s_t.exists_min_image r_t hs_ne
  let η : ℝ := min (r_t t_min / 2) (P.P₁.ρ / 2)
  have hη_pos : 0 < η := lt_min (half_pos (hr_pos t_min)) (half_pos P.P₁.hρ_pos)
  -- Uniform `C⁰` smallness of `neckDeformVec` (just like `neckDeformStage_eventually_mem_nhds`):
  obtain ⟨N1a, _, hN1a⟩ := exists_end_log_small m₁.stage.map false A₁ (mul_pos two_pos hη_pos)
  obtain ⟨N2a, _, hN2a⟩ := exists_end_log_small m₂.stage.map true A₁ (mul_pos two_pos hη_pos)
  obtain ⟨ρ_ov, hρ_ov_pos, _, h_ov⟩ := exists_tube_overlap_ball A₁ A₂ (mul_pos two_pos hη_pos) (mul_pos two_pos P.hρ₂'_pos)
  obtain ⟨N1b, _, hN1b⟩ := exists_end_log_small m₁.stage.map false A₂ (mul_pos two_pos hρ_ov_pos)
  obtain ⟨N2b, _, hN2b⟩ := exists_end_log_small m₂.stage.map true A₂ (mul_pos two_pos hρ_ov_pos)
  let L_O : ℝ := max (neckDeformMinL P) (max (max N1a N2a) (max N1b N2b) + 2)
  refine ⟨L_O, le_max_left _ _, fun L hL hLL τ y hy => ?_⟩
  have hL_c0 : max (max N1a N2a) (max N1b N2b) + 2 ≤ L := (le_max_right _ _).trans hLL
  have h2 : |y 1| < 2 := lt_trans hy (by norm_num)
  have hst := floerStep_mem_Icc (y 1)
  have hnb := neckBump_mem_Icc (y 1)
  have h1a : ‖rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖ ≤ η := by
    have hm1 := (hN1a (y 0 : FloerTime) (L - y 1) (by linarith [(abs_lt.1 h2).2, le_max_left N1a N2a, le_max_left (max N1a N2a) (max N1b N2b)])).2
    have hm2 := (hN2a (y 0 : FloerTime) (y 1 + L) (by linarith [(abs_lt.1 h2).1, le_max_right N1a N2a, le_max_left (max N1a N2a) (max N1b N2b)])).2
    have h2η : 2 * η / 2 = η := by ring
    rw [h2η] at hm1 hm2
    calc ‖rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖
        ≤ ‖floerStep (y 1) • m₁.stage.map.logAt false A₁ !₂[y 0, L - y 1]‖ +
          ‖(1 - floerStep (y 1)) • m₂.stage.map.logAt true A₁ !₂[y 0, y 1 + L]‖ := norm_add_le _ _
      _ = floerStep (y 1) * ‖A₁.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(L - y 1)))‖ +
          (1 - floerStep (y 1)) * ‖A₁.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hst.1, Real.norm_of_nonneg (by linarith [hst.2])]; rfl
      _ ≤ floerStep (y 1) * η + (1 - floerStep (y 1)) * η :=
          add_le_add (mul_le_mul_of_nonneg_left hm1 hst.1) (mul_le_mul_of_nonneg_left hm2 (by linarith [hst.2]))
      _ = η := by ring
  have h2a : ‖rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ ≤ η := by
    have hm1 := (hN1b (y 0 : FloerTime) (L - y 1) (by linarith [(abs_lt.1 h2).2, le_max_left N1b N2b, le_max_right (max N1a N2a) (max N1b N2b)])).2
    have hm2 := (hN2b (y 0 : FloerTime) (y 1 + L) (by linarith [(abs_lt.1 h2).1, le_max_right N1b N2b, le_max_right (max N1a N2a) (max N1b N2b)])).2
    have h2ρ : 2 * ρ_ov / 2 = ρ_ov := by ring
    rw [h2ρ] at hm1 hm2
    have hnorm2 : ‖rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y‖ ≤ ρ_ov := by
      calc _ ≤ ‖floerStep (y 1) • m₁.stage.map.logAt false A₂ !₂[y 0, L - y 1]‖ +
            ‖(1 - floerStep (y 1)) • m₂.stage.map.logAt true A₂ !₂[y 0, y 1 + L]‖ := norm_add_le _ _
        _ = floerStep (y 1) * ‖A₂.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(L - y 1)))‖ +
            (1 - floerStep (y 1)) * ‖A₂.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hst.1, Real.norm_of_nonneg (by linarith [hst.2])]; rfl
        _ ≤ floerStep (y 1) * ρ_ov + (1 - floerStep (y 1)) * ρ_ov :=
            add_le_add (mul_le_mul_of_nonneg_left hm1 hst.1) (mul_le_mul_of_nonneg_left hm2 (by linarith [hst.2]))
        _ = ρ_ov := by ring
    have hov := (h_ov (y 0 : FloerTime) _ hnorm2).2.2
    have h2η : 2 * η / 2 = η := by ring
    rwa [h2η] at hov
  have hv_le : ‖(neckDeformVec P L hL τ).val y‖ ≤ η := by
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
    have hcvx : ‖(1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y +
        (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ ≤ η := by
      calc _ ≤ ‖(1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖ +
            ‖(τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ := norm_add_le _ _
        _ = (1 - (τ : ℝ)) * ‖rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖ +
            (τ : ℝ) * ‖rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ1, Real.norm_of_nonneg hτ0]
        _ ≤ (1 - (τ : ℝ)) * η + (τ : ℝ) * η :=
            add_le_add (mul_le_mul_of_nonneg_left h1a hτ1) (mul_le_mul_of_nonneg_left h2a hτ0)
        _ = η := by ring
    change ‖neckBump (y 1) • _‖ ≤ η
    rw [norm_smul, Real.norm_of_nonneg hnb.1]
    nlinarith [norm_nonneg ((1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y +
      (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y)]
  -- Reduce `y 0` modulo `1` into `[0, 1]`!
  let t₀ : ℝ := y 0 - ⌊y 0⌋
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Int.floor_le _), by dsimp only [t₀]; linarith [Int.lt_floor_add_one (y 0)]⟩
  have hqt : (t₀ : FloerTime) = (y 0 : FloerTime) := by
    rw [QuotientAddGroup.eq]
    refine ⟨⌊y 0⌋, ?_⟩
    dsimp only [t₀]
    rw [zsmul_eq_mul, mul_one]; ring
  obtain ⟨t_c, ht_cs, ht₀_b⟩ := Set.mem_iUnion₂.1 (hs_t ht₀_mem)
  have hv_lt : ‖(neckDeformVec P L hL τ).val y‖ < r_t t_c := by
    have h1 : η < r_t t_min := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hr_pos t_min))
    exact lt_of_le_of_lt hv_le (lt_of_lt_of_le h1 (ht_le t_c ht_cs))
  have hres := (hr_bd t_c t₀ ht₀_b _ hv_lt).2
  rw [hqt] at hres
  have hout : floerPoint (neckDeformStage P L hL τ).map y = A₁.exp (y 0 : FloerTime) ((neckDeformVec P L hL τ).val y) :=
    mkNeckMap_outward_true A₁ P.P₁.ρ P.P₁.hρ_pos P.P₁.hρ_dom (neckDeformVec P L hL τ) y
  rwa [hout]

/-- General fixed-stage `L²`-vs-`W^{k,2}` upper bound: for any `FloerStage` `st` and any
`FloerSourceModel st.includeData.1 W`, there is a fixed constant `C > 0` such that
`∫⁻ y in periodStrip, ENNReal.ofReal (st.floerMetric (y 1) (floerPoint st.map y) (ξ y) (ξ y)) ≤ ENNReal.ofReal (C * ‖w‖ ^ 2)`. -/
theorem exists_fixed_stage_l2_bound {p' q' : FloerEnd T} {R_st : ℕ}
    (st : FloerStage T p' q' k δ R_st)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (src : FloerSourceModel st.includeData.1 W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : W) (ξ : PlaneCoord → T.E), src.rel w ξ →
      ∫⁻ y in periodStrip,
        ENNReal.ofReal (st.includeData.1.raw.floerMetric (y 1) (floerPoint st.map y) (ξ y) (ξ y)) ≤
      ENNReal.ofReal (C * ‖w‖ ^ 2) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let F := st.includeData.1.raw
  let c₀ := src.choice
  -- 1. Patch upper bounds
  have hpatch_bd : ∀ j : Fin c₀.m, ∃ C_j : ℝ, 0 < C_j ∧
      ∀ y ∈ (c₀.patch j).region, ∀ v : T.E,
        F.floerMetric (y 1) (floerPoint st.map y) v v ≤
          C_j * ∑ i : Fin (c₀.patch j).dim,
            ((c₀.patch j).frame (T.toCoords (c₀.patch j).base (floerPoint st.map y) v) i) ^ 2 := by
    intro j
    let P := c₀.patch j
    let baseP : T.M := P.base
    have hu_cont : Continuous (floerPoint st.map) := Tube.outward_cont st.map true
    let K_j : Set T.E := (extChartAt T.I baseP ∘ floerPoint st.map) '' closure P.region
    have hKj_cpt : IsCompact K_j :=
      P.isCompact_closure.image_of_continuousOn
        ((continuousOn_extChartAt (I := T.I) (x := baseP)).comp hu_cont.continuousOn fun y hy => P.inPatch hy)
    have hKj_sub : K_j ⊆ (extChartAt T.I baseP).target := by
      rintro _ ⟨y, hy, rfl⟩; exact (extChartAt T.I baseP).map_source (P.inPatch hy)
    obtain ⟨_, c_hi, _, hc_hi, hmet_bd⟩ := exists_chart_metric_bounds st baseP hKj_cpt hKj_sub
    let fInv : (Fin P.dim → ℝ) →L[ℝ] T.E := P.frame.symm.toContinuousLinearMap
    let M_f : ℝ := ‖fInv‖ + 1
    refine ⟨c_hi * M_f ^ 2, by positivity, fun y hy v => ?_⟩
    have hy_src : floerPoint st.map y ∈ (extChartAt T.I baseP).source := P.inPatch (subset_closure hy)
    rw [floerMetric_eq_gAt F (y 1) baseP _ hy_src]
    set u : T.E := T.toCoords baseP (floerPoint st.map y) v
    have h1 := (hmet_bd (y 1) _ ⟨y, subset_closure hy, rfl⟩ u).2
    have h2 : ‖u‖ ≤ M_f * ‖P.frame u‖ := by
      have hsym : u = fInv (P.frame u) := (P.frame.symm_apply_apply u).symm
      calc ‖u‖ = ‖fInv (P.frame u)‖ := by rw [← hsym]
        _ ≤ ‖fInv‖ * ‖P.frame u‖ := fInv.le_opNorm _
        _ ≤ M_f * ‖P.frame u‖ := mul_le_mul_of_nonneg_right (by dsimp [M_f]; linarith) (norm_nonneg _)
    have h3 : ‖P.frame u‖ ^ 2 ≤ ∑ i : Fin P.dim, (P.frame u i) ^ 2 := by
      have hle : ‖P.frame u‖ ≤ Real.sqrt (∑ i : Fin P.dim, (P.frame u i) ^ 2) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l : Fin P.dim => (P.frame u l) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      calc ‖P.frame u‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin P.dim, (P.frame u i) ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ∑ i : Fin P.dim, (P.frame u i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc gAt F (y 1) P.base _ u u ≤ c_hi * ‖u‖ ^ 2 := h1
      _ ≤ c_hi * (M_f * ‖P.frame u‖) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hc_hi.le
      _ = c_hi * M_f ^ 2 * ‖P.frame u‖ ^ 2 := by ring
      _ ≤ c_hi * M_f ^ 2 * ∑ i : Fin P.dim, (P.frame u i) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
  choose C_p hCp_pos hCp_bd using hpatch_bd
  -- 2. Tail upper bounds (identical to `MetricContinuity.inner_le_C_norm_sq`)
  have htail_bd : ∀ b : Bool, ∃ C_b : ℝ, 0 < C_b ∧
      ∀ y ∈ endPeriod c₀.cut, ∀ ξ : FloerAlong F,
        F.floerMetric ((reflectAt b y) 1) (floerPoint st.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) ≤
          C_b * ∑ i : Fin (c₀.tube b).n, (F.tubeExpr b (c₀.tube b) ξ y i) ^ 2 := by
    intro b
    let orb : FloerEnd T := floerOrbitAt p' q' b
    let Ab : FloerTube orb := c₀.tube b
    have hlog_bd : ∃ K_b : Set (ℝ × (Fin Ab.n → ℝ)), IsCompact K_b ∧
        K_b ⊆ {z | z.2 ∈ Ab.dom (z.1 : FloerTime)} ∧
        ∀ y ∈ endPeriod c₀.cut, (y 0, Ab.log (y 0 : FloerTime) (st.map.outward b y)) ∈ K_b := by
      have hK0 : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin Ab.n → ℝ)} : Set (Fin Ab.n → ℝ))) :=
        isCompact_Icc.prod isCompact_singleton
      have hK0_sub : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin Ab.n → ℝ)} : Set (Fin Ab.n → ℝ)) ⊆
          {z : ℝ × (Fin Ab.n → ℝ) | z.2 ∈ Ab.dom (z.1 : FloerTime)} := by
        rintro ⟨t, v⟩ ⟨_, hv⟩; rw [Set.mem_singleton_iff] at hv; subst hv; exact Ab.zero _
      obtain ⟨r_b, hr_b, hrb_sub⟩ := hK0.exists_thickening_subset_open Ab.openDom hK0_sub
      obtain ⟨N_s, _, hN_s⟩ := exists_end_log_small st.map b Ab (show 0 < r_b from hr_b)
      let S : ℝ := max c₀.cut N_s
      let K_box : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ c₀.cut ≤ y 1 ∧ y 1 ≤ S}
      have hKbox_cpt : IsCompact K_box := by
        have heq : K_box = (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
            Set.pi Set.univ (fun i : Fin 2 => match i with | 0 => Set.Icc (0 : ℝ) 1 | 1 => Set.Icc c₀.cut S) := by
          ext y; simp only [K_box, Set.mem_setOf_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩
            refine ⟨![y 0, y 1], fun i => by fin_cases i; exact ⟨h1, h2⟩; exact ⟨h3, h4⟩, ?_⟩
            ext i; fin_cases i <;> rfl
          · rintro ⟨v, hv, rfl⟩
            exact ⟨(hv 0).1, (hv 0).2, (hv 1).1, (hv 1).2⟩
        rw [heq]
        exact (isCompact_univ_pi fun i : Fin 2 => by fin_cases i <;> exact isCompact_Icc).image
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
      let K_near : Set (ℝ × (Fin Ab.n → ℝ)) :=
        (fun y : PlaneCoord => (y 0, Ab.log (y 0 : FloerTime) (st.map.outward b y))) '' K_box
      have hKnear_cpt : IsCompact K_near := by
        have hc : ContinuousOn (fun y : PlaneCoord => (y 0, Ab.log (y 0 : FloerTime) (st.map.outward b y))) K_box := by
          have hc1 : ContinuousOn (fun y : PlaneCoord => (y 0, st.map.outward b y)) K_box :=
            ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
              (Tube.outward_cont st.map b)).continuousOn
          exact (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod
            (Ab.smoothLog.continuousOn.comp hc1 fun y hy => c₀.inTube b y hy.2.2.1)
        exact hKbox_cpt.image_of_continuousOn hc
      let K_far : Set (ℝ × (Fin Ab.n → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin Ab.n → ℝ) (r_b / 2)
      have hKfar_cpt : IsCompact K_far := isCompact_Icc.prod (isCompact_closedBall _ _)
      refine ⟨K_near ∪ K_far, hKnear_cpt.union hKfar_cpt, ?_, ?_⟩
      · rintro z (⟨y, hy, rfl⟩ | ⟨ht, hv⟩)
        · exact (Ab.exp_log (y 0 : FloerTime) _ (c₀.inTube b y hy.2.2.1)).1
        · refine hrb_sub (Metric.mem_thickening_iff.2 ⟨(z.1, 0), ⟨ht, Set.mem_singleton _⟩, ?_⟩)
          rw [Prod.dist_eq, dist_self]
          exact max_lt hr_b ((Metric.mem_closedBall.1 hv).trans_lt (half_lt_self hr_b))
      · intro y hy
        by_cases hS : y 1 ≤ S
        · exact Or.inl ⟨y, ⟨hy.1, hy.2.1.le, hy.2.2, hS⟩, rfl⟩
        · refine Or.inr ⟨⟨hy.1, hy.2.1.le⟩, Metric.mem_closedBall.2 ?_⟩
          rw [dist_zero_right]
          have hge : N_s ≤ y 1 := le_trans (le_max_right _ _) (le_of_not_ge hS)
          have hsm := (hN_s (y 0 : FloerTime) (y 1) hge).2
          exact hsm
    obtain ⟨K_b, hKb_cpt, hKb_dom, hKb_mem⟩ := hlog_bd
    have hpt_bd : ∀ z ∈ K_b, ∃ (W_z : Set (ℝ × (Fin Ab.n → ℝ))) (C_z : ℝ),
        IsOpen W_z ∧ z ∈ W_z ∧ 0 < C_z ∧
        ∀ z' ∈ W_z, z'.2 ∈ Ab.dom (z'.1 : FloerTime) → ∀ (s : ℝ) (u : Fin Ab.n → ℝ),
          F.floerMetric s (Ab.exp (z'.1 : FloerTime) z'.2)
            (mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (z'.1 : FloerTime)) z'.2 u)
            (mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (z'.1 : FloerTime)) z'.2 u) ≤
          C_z * ∑ i : Fin Ab.n, (u i) ^ 2 := by
      intro z hz
      let x_z : T.M := Ab.exp (z.1 : FloerTime) z.2
      have hW_open : IsOpen ({z' : ℝ × (Fin Ab.n → ℝ) | z'.2 ∈ Ab.dom (z'.1 : FloerTime)} ∩
          (fun z' : ℝ × (Fin Ab.n → ℝ) => Ab.exp (z'.1 : FloerTime) z'.2) ⁻¹' (extChartAt T.I x_z).source) :=
        Ab.smoothExp.continuousOn.isOpen_inter_preimage Ab.openDom (isOpen_extChartAt_source x_z)
      obtain ⟨r_z, hr_z, hball_z⟩ := Metric.isOpen_iff.1 hW_open z ⟨hKb_dom hz, mem_extChartAt_source x_z⟩
      let B_z : Set (ℝ × (Fin Ab.n → ℝ)) := Metric.closedBall z (r_z / 2)
      have hBz_sub : B_z ⊆ {z' | z'.2 ∈ Ab.dom (z'.1 : FloerTime)} ∩
          (fun z' : ℝ × (Fin Ab.n → ℝ) => Ab.exp (z'.1 : FloerTime) z'.2) ⁻¹' (extChartAt T.I x_z).source :=
        (Metric.closedBall_subset_ball (half_lt_self hr_z)).trans hball_z
      let Φ_z : ℝ × (Fin Ab.n → ℝ) → T.E := fun z' => extChartAt T.I x_z (Ab.exp (z'.1 : FloerTime) z'.2)
      have hΦz_sm : ContDiffOn ℝ ∞ Φ_z (Metric.ball z r_z) := by
        intro z₀ hz₀
        have hz₀' := hball_z hz₀
        have hexp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin Ab.n → ℝ)) T.I ∞
            (fun z' : ℝ × (Fin Ab.n → ℝ) => Ab.exp (z'.1 : FloerTime) z'.2) z₀ :=
          Ab.smoothExp.contMDiffAt (Ab.openDom.mem_nhds hz₀'.1)
        have hcm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin Ab.n → ℝ)) 𝓘(ℝ, T.E) ∞ Φ_z z₀ :=
          (contMDiffAt_extChartAt' (extChartAt_source T.I x_z ▸ hz₀'.2)).comp z₀ hexp
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcm
        exact hcm.contDiffAt.contDiffWithinAt
      let K_img : Set T.E := Φ_z '' B_z
      have hKimg_cpt : IsCompact K_img :=
        (isCompact_closedBall z (r_z / 2)).image_of_continuousOn
          (hΦz_sm.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hr_z)))
      have hKimg_sub : K_img ⊆ (extChartAt T.I x_z).target := by
        rintro _ ⟨z', hz', rfl⟩; exact (extChartAt T.I x_z).map_source (hBz_sub hz').2
      obtain ⟨_, c_hi, _, hc_hi, hmet_bd⟩ := exists_chart_metric_bounds st x_z hKimg_cpt hKimg_sub
      have hfd_cont : ContinuousOn (fun z' => ‖fderiv ℝ Φ_z z'‖) B_z :=
        continuous_norm.comp_continuousOn
          ((hΦz_sm.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono
            (Metric.closedBall_subset_ball (half_lt_self hr_z)))
      obtain ⟨z_m, _, hz_m⟩ := (isCompact_closedBall z (r_z / 2)).exists_isMaxOn
        ⟨z, Metric.mem_closedBall_self (half_pos hr_z).le⟩ hfd_cont
      set M_d : ℝ := ‖fderiv ℝ Φ_z z_m‖ + 1
      refine ⟨Metric.ball z (r_z / 2), c_hi * M_d ^ 2, isOpen_ball, Metric.mem_ball_self (half_pos hr_z),
        by positivity, fun z' hz' _ s u => ?_⟩
      have hz'_B : z' ∈ B_z := Metric.ball_subset_closedBall hz'
      have hx'_src : Ab.exp (z'.1 : FloerTime) z'.2 ∈ (extChartAt T.I x_z).source := (hBz_sub hz'_B).2
      rw [floerMetric_eq_gAt F s x_z _ hx'_src]
      have hderiv_eq : T.toCoords x_z (Ab.exp (z'.1 : FloerTime) z'.2)
          (mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (z'.1 : FloerTime)) z'.2 u) =
          fderiv ℝ Φ_z z' (0, u) := by
        have hmf1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x_z) (Ab.exp (z'.1 : FloerTime) z'.2) :=
          (contMDiffAt_extChartAt' (n := ∞) (extChartAt_source T.I x_z ▸ hx'_src)).mdifferentiableAt (by simp)
        have hmf2 : MDifferentiableAt 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (z'.1 : FloerTime)) z'.2 := by
          have h1 := (Ab.smoothExp.contMDiffAt (Ab.openDom.mem_nhds (hBz_sub hz'_B).1)).comp z'.2
            (contMDiffAt_const.prod_mk contMDiffAt_id)
          exact h1.mdifferentiableAt (by simp)
        have hc := mfderiv_comp z'.2 hmf1 hmf2
        have hfd1 : mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) 𝓘(ℝ, T.E) (fun w => Φ_z (z'.1, w)) z'.2 =
            fderiv ℝ (fun w => Φ_z (z'.1, w)) z'.2 := mfderiv_eq_fderiv
        have hfd2 : fderiv ℝ (fun w => Φ_z (z'.1, w)) z'.2 =
            (fderiv ℝ Φ_z z').comp (ContinuousLinearMap.inr ℝ ℝ (Fin Ab.n → ℝ)) := by
          have hdiff := (hΦz_sm.contDiffAt (isOpen_ball.mem_nhds
            (Metric.closedBall_subset_ball (half_lt_self hr_z) hz'_B))).differentiableAt (by simp)
          have hslice : HasFDerivAt (fun w : Fin Ab.n → ℝ => (z'.1, w))
              (ContinuousLinearMap.inr ℝ ℝ (Fin Ab.n → ℝ)) z'.2 :=
            (hasFDerivAt_const (𝕜 := ℝ) z'.1 z'.2).prod (hasFDerivAt_id (𝕜 := ℝ) z'.2)
          exact (hdiff.hasFDerivAt.comp z'.2 hslice).fderiv
        have hres := DFunLike.congr_fun (hc.symm.trans (hfd1.trans hfd2)) u
        simpa [FloerTarget.toCoords] using hres
      change gAt F s x_z (extChartAt T.I x_z (Ab.exp (z'.1 : FloerTime) z'.2))
          (T.toCoords x_z (Ab.exp (z'.1 : FloerTime) z'.2)
            (mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (z'.1 : FloerTime)) z'.2 u))
          (T.toCoords x_z (Ab.exp (z'.1 : FloerTime) z'.2)
            (mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (z'.1 : FloerTime)) z'.2 u)) ≤ _
      rw [hderiv_eq]
      have h1 := (hmet_bd s _ ⟨z', hz'_B, rfl⟩ (fderiv ℝ Φ_z z' (0, u))).2
      have hnu : ‖fderiv ℝ Φ_z z' (0, u)‖ ≤ M_d * ‖u‖ := by
        have h2 := (fderiv ℝ Φ_z z').le_opNorm (0, u)
        have h3 : ‖((0 : ℝ), u)‖ = ‖u‖ := by simp [Prod.norm_def]
        have h4 : ‖fderiv ℝ Φ_z z'‖ ≤ M_d := by
          have hle : ‖fderiv ℝ Φ_z z'‖ ≤ ‖fderiv ℝ Φ_z z_m‖ := hz_m hz'_B
          dsimp [M_d]; linarith
        rw [h3] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
      have hsq_u : ‖u‖ ^ 2 ≤ ∑ i : Fin Ab.n, (u i) ^ 2 := by
        have hle : ‖u‖ ≤ Real.sqrt (∑ i : Fin Ab.n, (u i) ^ 2) :=
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l : Fin Ab.n => (u l) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        calc ‖u‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin Ab.n, (u i) ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = ∑ i : Fin Ab.n, (u i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc gAt F s x_z _ _ _ ≤ c_hi * ‖fderiv ℝ Φ_z z' (0, u)‖ ^ 2 := h1
        _ ≤ c_hi * (M_d * ‖u‖) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnu 2) hc_hi.le
        _ = c_hi * M_d ^ 2 * ‖u‖ ^ 2 := by ring
        _ ≤ c_hi * M_d ^ 2 * ∑ i : Fin Ab.n, (u i) ^ 2 := mul_le_mul_of_nonneg_left hsq_u (by positivity)
    choose W_z C_z hWz hzWz hCz hbdz using hpt_bd
    obtain ⟨s_fin, hs_fin⟩ := hKb_cpt.elim_finite_subcover (fun z : K_b => W_z z.1 z.2)
      (fun z => hWz z.1 z.2) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzWz z hz⟩)
    set C_b : ℝ := (∑ z ∈ s_fin, C_z z.1 z.2) + 1
    have hCb_pos : 0 < C_b := by
      have hnn : 0 ≤ ∑ z ∈ s_fin, C_z z.1 z.2 := Finset.sum_nonneg fun z _ => (hCz z.1 z.2).le
      dsimp [C_b]; linarith
    refine ⟨C_b, hCb_pos, fun y hy ξ => ?_⟩
    set v : T.E := ξ (reflectAt b y)
    set w_y := Ab.log (y 0 : FloerTime) (st.map.outward b y)
    have hmem_Kb : (y 0, w_y) ∈ K_b := hKb_mem y hy
    obtain ⟨z, hz_s, hy_Wz⟩ := Set.mem_iUnion₂.1 (hs_fin hmem_Kb)
    have himg : st.map.outward b y ∈ Ab.image (y 0 : FloerTime) := c₀.inTube b y hy.2.2
    have hdom_y : w_y ∈ Ab.dom (y 0 : FloerTime) := (Ab.exp_log _ _ himg).1
    have hexp_y : Ab.exp (y 0 : FloerTime) w_y = st.map.outward b y := (Ab.exp_log _ _ himg).2
    have hout_eq : floerPoint st.map (reflectAt b y) = st.map.outward b y := by
      cases b
      · simp only [floerPoint, FloerCylinderMap.outward, reflectAt, planeDir, Bool.false_eq_true, ↓reduceIte]
        congr 1; ext <;> simp [planeDir]; ring
      · simp [floerPoint, FloerCylinderMap.outward, reflectAt, planeDir]
    have hinv_d : mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (y 0 : FloerTime)) w_y
        (mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) (st.map.outward b y) v) = v := by
      have hmd1 : MDifferentiableAt 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (y 0 : FloerTime)) w_y :=
        ((Ab.smoothExp.contMDiffAt (Ab.openDom.mem_nhds hdom_y)).comp w_y
          (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt (by simp)
      have hmd2 : MDifferentiableAt T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) (st.map.outward b y) :=
        ((Ab.smoothLog.contMDiffAt (Ab.openImage.mem_nhds himg)).comp (st.map.outward b y)
          (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt (by simp)
      have hcomp := mfderiv_comp (st.map.outward b y) hmd1 hmd2
      have hloc_id : ((Ab.exp (y 0 : FloerTime)) ∘ (Ab.log (y 0 : FloerTime))) =ᶠ[𝓝 (st.map.outward b y)] id := by
        have hopen_im : IsOpen (Ab.image (y 0 : FloerTime)) :=
          (continuous_const.prod_mk continuous_id).isOpen_preimage _ Ab.openImage
        filter_upwards [hopen_im.mem_nhds himg] with x hx
        exact (Ab.exp_log (y 0 : FloerTime) x hx).2
      have hid_d : mfderiv T.I T.I ((Ab.exp (y 0 : FloerTime)) ∘ (Ab.log (y 0 : FloerTime))) (st.map.outward b y) =
          ContinuousLinearMap.id ℝ _ := by
        rw [hloc_id.mfderiv_eq, mfderiv_id]
      have := DFunLike.congr_fun (hcomp.symm.trans hid_d) v
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
    have hle_z := hbdz z.1 z.2 (y 0, w_y) hy_Wz hdom_y ((reflectAt b y) 1)
      (mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) (st.map.outward b y) v)
    dsimp only at hle_z
    rw [hinv_d, hexp_y] at hle_z
    have hCz_le : C_z z.1 z.2 ≤ C_b := by
      have := Finset.single_le_sum (f := fun a : K_b => C_z a.1 a.2)
        (fun a _ => (hCz a.1 a.2).le) hz_s
      dsimp [C_b]; linarith
    rw [hout_eq]
    exact hle_z.trans (mul_le_mul_of_nonneg_right hCz_le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  choose C_t hCt_pos hCt_bd using htail_bd
  -- 3. Combine patches and both tails via `lintegral` bound!
  set C_tot : ℝ := (∑ j : Fin c₀.m, C_p j) + C_t true + C_t false + 1
  have hCtot_pos : 0 < C_tot := by
    have h1 : 0 ≤ ∑ j : Fin c₀.m, C_p j := Finset.sum_nonneg fun j _ => (hCp_pos j).le
    have h2 := hCt_pos true; have h3 := hCt_pos false
    dsimp [C_tot]; linarith
  refine ⟨C_tot, hCtot_pos, fun w ξ hξ => ?_⟩
  have hmem_src := src.isRealization.rep_mem w ξ hξ
  have hnorm_w : ‖w‖ = c₀.sourceNorm ξ := src.isRealization.norm_rep w ξ hξ
  set f_m : PlaneCoord → ℝ := fun y => F.floerMetric (y 1) (floerPoint st.map y) (ξ y) (ξ y)
  have hcov : periodStrip ⊆
      (⋃ j : Fin c₀.m, (c₀.patch j).region) ∪ endPeriod c₀.cut ∪
        ((reflectAt false) ⁻¹' endPeriod c₀.cut) := by
    intro y hy
    by_cases hhi : c₀.cut ≤ y 1
    · exact Or.inl (Or.inr ⟨hy.1, hy.2, hhi⟩)
    · by_cases hlo : y 1 ≤ -c₀.cut
      · refine Or.inr ?_
        have h0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        exact ⟨h0.symm ▸ hy.1, h0.symm ▸ hy.2, by rw [h1]; linarith⟩
      · exact Or.inl (Or.inl (c₀.covers ⟨hy.1, hy.2.le, abs_le.2 ⟨by linarith, by linarith⟩⟩))
  have hlint_le : ∫⁻ y in periodStrip, ENNReal.ofReal (f_m y) ≤
      (∑ j : Fin c₀.m, ∫⁻ y in (c₀.patch j).region, ENNReal.ofReal (f_m y)) +
      (∫⁻ y in endPeriod c₀.cut, ENNReal.ofReal (f_m y)) +
      (∫⁻ y in (reflectAt false) ⁻¹' endPeriod c₀.cut, ENNReal.ofReal (f_m y)) := by
    refine (lintegral_mono_set hcov).trans ?_
    refine (lintegral_union_le _ _ _).trans ?_
    refine add_le_add_right ((lintegral_union_le _ _ _).trans ?_) _
    exact add_le_add_right ((lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)) _
  have hpatch_int : ∀ j : Fin c₀.m,
      ∫⁻ y in (c₀.patch j).region, ENNReal.ofReal (f_m y) ≤
        ENNReal.ofReal (C_p j * (chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr ξ)) ^ 2) := by
    intro j
    let P := c₀.patch j
    have hsob : ∀ i : Fin P.dim, IsChartSobolev P.region k 2 (fun y => P.expr ξ y i) := hmem_src.2.1 P
    have hmeas : ∀ i : Fin P.dim, AEMeasurable (fun y => ENNReal.ofReal ((P.expr ξ y i) ^ 2))
        (volume.restrict P.region) := fun i => by
      obtain ⟨G, hG⟩ := hsob i
      have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
      have hae : (fun y => P.expr ξ y i) =ᵐ[volume.restrict P.region] G (0, 0) := (hG (0, 0) h00).1
      exact (((hG (0, 0) h00).2.aestronglyMeasurable.congr (hae.mono fun _ h => h.symm)).aemeasurable.pow_const 2).ennreal_ofReal
    have h1 : ∫⁻ y in P.region, ENNReal.ofReal (f_m y) ≤
        ENNReal.ofReal (C_p j) * ∑ i : Fin P.dim, ∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2) := by
      rw [← lintegral_finset_sum' Finset.univ fun i _ => hmeas i,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem P.isOpen_region.measurableSet fun y hy => ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (hCp_pos j).le]
      exact ENNReal.ofReal_le_ofReal (hCp_bd j y hy (ξ y))
    have h2 : ∑ i : Fin P.dim, ∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2) ≤
        ENNReal.ofReal ((chartSobolevNormVec P.region k 2 (P.expr ξ)) ^ 2) := by
      calc ∑ i : Fin P.dim, ∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y i) ^ 2)
          ≤ ∑ i : Fin P.dim, ENNReal.ofReal ((chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i)) ^ 2) :=
            Finset.sum_le_sum fun i _ => lintegral_sq_le_chartSobolevNorm_sq' P.isOpen_region (hsob i)
        _ = ENNReal.ofReal (∑ i : Fin P.dim, (chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i)) ^ 2) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _).symm
        _ ≤ ENNReal.ofReal ((∑ i : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i)) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hle_sum : ∀ i : Fin P.dim,
                (chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i)) ^ 2 ≤
                  chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i) *
                    ∑ l : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y l) := fun i => by
              rw [sq]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun l : Fin P.dim => chartSobolevNorm P.region k 2 (fun y => P.expr ξ y l))
                  (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i))
                ENNReal.toReal_nonneg
            calc _ ≤ ∑ i : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i) *
                    ∑ l : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y l) :=
                  Finset.sum_le_sum fun i _ => hle_sum i
              _ = _ := by rw [← Finset.sum_mul, sq]
    exact h1.trans ((mul_le_mul_left' h2 _).trans_eq (ENNReal.ofReal_mul (hCp_pos j).le).symm)
  have htail_int : ∀ b : Bool,
      ∫⁻ y in (reflectAt b) ⁻¹' endPeriod c₀.cut, ENNReal.ofReal (f_m y) ≤
        ENNReal.ofReal (C_t b * (floerTailNorm k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ)) ^ 2) := by
    intro b
    have hchange : ∫⁻ y in (reflectAt b) ⁻¹' endPeriod c₀.cut, ENNReal.ofReal (f_m y) =
        ∫⁻ y in endPeriod c₀.cut, ENNReal.ofReal (f_m (reflectAt b y)) := by
      cases b with
      | true => rfl
      | false =>
        have hrefl_eq : reflectAt false = (Tube.refl1 : PlaneCoord → PlaneCoord) := by
          funext y; ext i; fin_cases i <;> simp [reflectAt, Tube.refl1, planeDir]; ring
        have hrefl_inv : ∀ y : PlaneCoord, Tube.refl1 (Tube.refl1 y) = y := fun y => by
          ext i; fin_cases i <;> simp [Tube.refl1, planeDir]
        rw [hrefl_eq]
        have hch := Tube.refl1.measurePreserving.setLIntegral_comp_preimage_emb
          Tube.refl1.toHomeomorph.measurableEmbedding
          (fun y => ENNReal.ofReal (f_m (Tube.refl1 y))) (endPeriod c₀.cut)
        simpa only [hrefl_inv] using hch
    rw [hchange]
    have hft : IsFloerTail k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ) := hmem_src.2.2 b
    have hmeas : ∀ i : Fin (c₀.tube b).n, AEMeasurable (fun y => ENNReal.ofReal ((F.tubeExpr b (c₀.tube b) ξ y i) ^ 2))
        (volume.restrict (endPeriod c₀.cut)) := fun i => by
      obtain ⟨G, hG, _⟩ := hft
      have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
      have hsub_m : volume.restrict (endPeriod c₀.cut) ≤ volume.restrict (endStrip c₀.cut) := by
        have hnull : volume {y : PlaneCoord | y 1 = c₀.cut} = 0 := by
          let S : Submodule ℝ PlaneCoord := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
          have hSne : S ≠ ⊤ := by
            intro htop
            have hmem : (planeDir 1 : PlaneCoord) ∈ S := by rw [htop]; trivial
            have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hmem
            simp [planeDir] at h1
          have heq : {y : PlaneCoord | y 1 = c₀.cut} = (fun y => y + -(c₀.cut • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
            ext y; change y 1 = c₀.cut ↔ (y + -(c₀.cut • planeDir 1)) 1 = 0
            have : (y + -(c₀.cut • planeDir 1) : PlaneCoord) 1 = y 1 - c₀.cut := by simp [planeDir, sub_eq_add_neg]
            rw [this, sub_eq_zero]
          rw [heq, measure_preimage_add_right]; exact Measure.addHaar_submodule volume S hSne
        refine Measure.le_iff.2 fun s _ => ?_
        rw [Measure.restrict_apply', Measure.restrict_apply']
        · calc volume (s ∩ endPeriod c₀.cut)
              ≤ volume ((s ∩ endStrip c₀.cut) ∪ {y : PlaneCoord | y 1 = c₀.cut}) := measure_mono fun y ⟨hys, hyp⟩ => by
                rcases lt_or_eq_of_le hyp.2.2 with hlt | heq
                · exact Or.inl ⟨hys, hlt⟩
                · exact Or.inr heq.symm
            _ ≤ volume (s ∩ endStrip c₀.cut) + volume {y : PlaneCoord | y 1 = c₀.cut} := measure_union_le _ _
            _ = volume (s ∩ endStrip c₀.cut) := by rw [hnull, add_zero]
        · exact (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
        · exact measurableSet_endPeriod' c₀.cut
      have hae : (fun y => F.tubeExpr b (c₀.tube b) ξ y i) =ᵐ[volume.restrict (endPeriod c₀.cut)] G i (0, 0) :=
        ae_mono hsub_m (hG i (0, 0) h00).1
      exact ((((hG i (0, 0) h00).2.2.mono_measure hsub_m).congr (hae.mono fun _ h => h.symm)).aemeasurable.pow_const 2).ennreal_ofReal
    have h1 : ∫⁻ y in endPeriod c₀.cut, ENNReal.ofReal (f_m (reflectAt b y)) ≤
        ENNReal.ofReal (C_t b) * ∑ i : Fin (c₀.tube b).n,
          ∫⁻ y in endPeriod c₀.cut, ENNReal.ofReal ((F.tubeExpr b (c₀.tube b) ξ y i) ^ 2) := by
      rw [← lintegral_finset_sum' Finset.univ fun i _ => hmeas i,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_endPeriod' c₀.cut) fun y hy => ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (hCt_pos b).le]
      exact ENNReal.ofReal_le_ofReal (hCt_bd b y hy ξ)
    have h2 := lintegral_tail_sq_le_floerTailNorm_sq' st.small.2.1.le c₀.zero_le_cut hft
    exact h1.trans ((mul_le_mul_left' h2 _).trans_eq (ENNReal.ofReal_mul (hCt_pos b).le).symm)
  have hpre_true : (reflectAt true) ⁻¹' endPeriod c₀.cut = endPeriod c₀.cut := by
    ext y; simp [reflectAt, planeDir]
  have hp_le_n : ∀ j : Fin c₀.m, chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr ξ) ≤ ‖w‖ := fun j => by
    rw [hnorm_w]; unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
    have h1 : chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr ξ) ≤
        ∑ l : Fin c₀.m, chartSobolevNormVec (c₀.patch l).region k 2 ((c₀.patch l).expr ξ) :=
      Finset.single_le_sum (f := fun l : Fin c₀.m => chartSobolevNormVec (c₀.patch l).region k 2 ((c₀.patch l).expr ξ))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ b : Bool, floerTailNorm k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ) :=
      Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    change _ ≤ (∑ l : Fin c₀.m, chartSobolevNormVec (c₀.patch l).region k 2 ((c₀.patch l).expr ξ)) +
      ∑ b : Bool, floerTailNorm k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ)
    linarith
  have ht_le_n : ∀ b : Bool, floerTailNorm k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ) ≤ ‖w‖ := fun b => by
    rw [hnorm_w]; unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
    have h1 : floerTailNorm k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ) ≤
        ∑ b' : Bool, floerTailNorm k δ c₀.cut (F.tubeExpr b' (c₀.tube b') ξ) :=
      Finset.single_le_sum (f := fun b' : Bool => floerTailNorm k δ c₀.cut (F.tubeExpr b' (c₀.tube b') ξ))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
    have h2 : 0 ≤ ∑ l : Fin c₀.m, chartSobolevNormVec (c₀.patch l).region k 2 ((c₀.patch l).expr ξ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    change _ ≤ (∑ l : Fin c₀.m, chartSobolevNormVec (c₀.patch l).region k 2 ((c₀.patch l).expr ξ)) +
      ∑ b' : Bool, floerTailNorm k δ c₀.cut (F.tubeExpr b' (c₀.tube b') ξ)
    linarith
  have hnn_p : ∀ j : Fin c₀.m, 0 ≤ chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr ξ) := fun _ =>
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  calc ∫⁻ y in periodStrip, ENNReal.ofReal (f_m y)
      ≤ (∑ j : Fin c₀.m, ENNReal.ofReal (C_p j * ‖w‖ ^ 2)) +
          ENNReal.ofReal (C_t true * ‖w‖ ^ 2) + ENNReal.ofReal (C_t false * ‖w‖ ^ 2) := by
        refine hlint_le.trans (add_le_add (add_le_add (Finset.sum_le_sum fun j _ => ?_) ?_) ?_)
        · exact (hpatch_int j).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hnn_p j) (hp_le_n j) 2) (hCp_pos j).le))
        · have ht := htail_int true; rw [hpre_true] at ht
          exact ht.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ floerTailNorm_nonneg (ht_le_n true) 2) (hCt_pos true).le))
        · exact (htail_int false).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ floerTailNorm_nonneg (ht_le_n false) 2) (hCt_pos false).le))
    _ = ENNReal.ofReal (((∑ j : Fin c₀.m, C_p j) + C_t true + C_t false) * ‖w‖ ^ 2) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hCp_pos j).le (sq_nonneg _)),
          ← Finset.sum_mul,
          ← ENNReal.ofReal_add (mul_nonneg (Finset.sum_nonneg fun j _ => (hCp_pos j).le) (sq_nonneg _))
            (mul_nonneg (hCt_pos true).le (sq_nonneg _)),
          ← ENNReal.ofReal_add (by nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hCp_pos j).le, hCt_pos true, sq_nonneg ‖w‖])
            (mul_nonneg (hCt_pos false).le (sq_nonneg _))]
        congr 1; ring
    _ ≤ ENNReal.ofReal (C_tot * ‖w‖ ^ 2) := ENNReal.ofReal_le_ofReal (by dsimp [C_tot]; nlinarith [sq_nonneg ‖w‖])

/-- Fixed finite-dimensional upper bound `I.inner a a ≤ C_I * ‖a‖ ^ 2` for an `AuxInnerProduct`. -/
theorem auxInner_le_C_norm_sq {n : ℕ} (I : AuxInnerProduct n) :
    ∃ C_I : ℝ, 0 < C_I ∧ ∀ a : Aux n, I.inner a a ≤ C_I * ‖a‖ ^ 2 := by
  let e_b : Fin n → Aux n := fun i j => if j = i then 1 else 0
  let C_I : ℝ := (∑ i : Fin n, ∑ j : Fin n, |I.inner (e_b i) (e_b j)|) + 1
  have hCI_pos : 0 < C_I := by
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |I.inner (e_b i) (e_b j)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [C_I]; linarith
  refine ⟨C_I, hCI_pos, fun a => ?_⟩
  have ha_sum : a = ∑ i : Fin n, a i • e_b i := by
    ext j; simp [e_b, Finset.sum_apply]
  have hbilin : I.inner a a =
      ∑ i : Fin n, ∑ j : Fin n, a i * a j * I.inner (e_b i) (e_b j) := by
    calc I.inner a a = I.inner (∑ i : Fin n, a i • e_b i) a := by rw [← ha_sum]
      _ = ∑ i : Fin n, a i * I.inner (e_b i) a := by
          rw [map_sum, LinearMap.coeFn_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ i : Fin n, ∑ j : Fin n, a i * a j * I.inner (e_b i) (e_b j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc a i * I.inner (e_b i) a = a i * I.inner (e_b i) (∑ j : Fin n, a j • e_b j) := by rw [← ha_sum]
            _ = ∑ j : Fin n, a i * (a j * I.inner (e_b i) (e_b j)) := by
                rw [map_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [_root_.map_smul, smul_eq_mul]
            _ = ∑ j : Fin n, a i * a j * I.inner (e_b i) (e_b j) :=
                Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [hbilin]
  calc ∑ i, ∑ j, a i * a j * I.inner (e_b i) (e_b j)
      ≤ ∑ i, ∑ j, |I.inner (e_b i) (e_b j)| * ‖a‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have h1 : a i * a j * I.inner (e_b i) (e_b j) ≤ |a i * a j * I.inner (e_b i) (e_b j)| := le_abs_self _
        have hi : |a i| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i
        have hj : |a j| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a j
        rw [abs_mul, abs_mul] at h1
        have hprod : |a i| * |a j| ≤ ‖a‖ ^ 2 := by
          rw [sq]; exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
        exact h1.trans (by nlinarith [abs_nonneg (I.inner (e_b i) (e_b j))])
    _ = (∑ i, ∑ j, |I.inner (e_b i) (e_b j)|) * ‖a‖ ^ 2 := by simp_rw [← Finset.sum_mul]
    _ ≤ C_I * ‖a‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp only [C_I]; linarith) (sq_nonneg _)


end EndpointL2MetricHelpers

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
