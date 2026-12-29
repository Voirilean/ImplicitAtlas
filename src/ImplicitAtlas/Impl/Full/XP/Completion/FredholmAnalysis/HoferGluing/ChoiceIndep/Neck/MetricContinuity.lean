import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck.StabContinuity
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic

/-!
# Intrinsic `L²` bounds and uniform metric–transport comparison

This module proves two core analytic facts for the intrinsic Riemannian `L²` inner product
`d.inner` along a pregluing family `L ↦ d L`:
1. `metric_transport_unif_close`: uniformly over all `y ∈ PlaneCoord`, the pulled-back metric
   `g_L(y)(σs(L, y) v, σs(L, y) w)` is arbitrarily close in relative error to `g_{L₀}(y)(v, w)`.
2. `inner_le_C_norm_sq`: at fixed `L₀`, the intrinsic `L²` quadratic form `B₀(w, w)` is bounded by
   `C * ‖w‖_{g.W} ^ 2`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1500000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal ContDiff Manifold

section MetricContinuity

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}

/-! ### Part 1: Pointwise `floerMetric` algebra and chart bounds -/

private def metric_t2Space (α : Type*) [MetricSpace α] : T2Space α := inferInstance

theorem floerMetric_nonneg' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M) (v : F.target.E) :
    0 ≤ F.floerMetric s x v v := by
  by_cases hv : v = 0
  · subst hv; simp [FloerCylinderInput.floerMetric]
  · exact (F.floerMetric_pos s x v hv).le

theorem floerMetric_add_left' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M) (u v w : F.target.E) :
    F.floerMetric s x (u + v) w = F.floerMetric s x u w + F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, map_add, LinearMap.add_apply]

theorem floerMetric_add_right' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M) (u v w : F.target.E) :
    F.floerMetric s x u (v + w) = F.floerMetric s x u v + F.floerMetric s x u w := by
  simp only [FloerCylinderInput.floerMetric, map_add]

theorem floerMetric_smul_left' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (a : ℝ) (v w : F.target.E) :
    F.floerMetric s x (a • v) w = a * F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem floerMetric_smul_right' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (a : ℝ) (v w : F.target.E) :
    F.floerMetric s x v (a • w) = a * F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, _root_.map_smul, smul_eq_mul]

theorem floerMetric_cauchy_schwarz (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (v w : F.target.E) :
    |F.floerMetric s x v w| ≤
      Real.sqrt (F.floerMetric s x v v) * Real.sqrt (F.floerMetric s x w w) := by
  have hvv : 0 ≤ F.floerMetric s x v v := floerMetric_nonneg' F s x v
  have hww : 0 ≤ F.floerMetric s x w w := floerMetric_nonneg' F s x w
  by_cases hw0 : F.floerMetric s x w w = 0
  · have hweq : w = 0 := by
      by_contra hne
      exact (F.floerMetric_pos s x w hne).ne' hw0
    subst hweq
    simp [FloerCylinderInput.floerMetric]
  · have hww_pos : 0 < F.floerMetric s x w w := lt_of_le_of_ne hww (Ne.symm hw0)
    set t : ℝ := -(F.floerMetric s x v w) / F.floerMetric s x w w
    have hq : 0 ≤ F.floerMetric s x (v + t • w) (v + t • w) := floerMetric_nonneg' F s x _
    rw [floerMetric_add_left', floerMetric_add_right', floerMetric_add_right',
      floerMetric_smul_left', floerMetric_smul_right', floerMetric_smul_right',
      floerMetric_smul_left', F.floerMetric_symm s x w v] at hq
    have hsq : (F.floerMetric s x v w) ^ 2 ≤ F.floerMetric s x v v * F.floerMetric s x w w := by
      have h1 : F.floerMetric s x v v + 2 * t * F.floerMetric s x v w +
          t ^ 2 * F.floerMetric s x w w =
          F.floerMetric s x v v - (F.floerMetric s x v w) ^ 2 / F.floerMetric s x w w := by
        dsimp [t]; field_simp [hww_pos.ne']; ring
      have h2 : 0 ≤ F.floerMetric s x v v - (F.floerMetric s x v w) ^ 2 / F.floerMetric s x w w := by
        linarith
      have h3 : (F.floerMetric s x v w) ^ 2 / F.floerMetric s x w w ≤ F.floerMetric s x v v := by
        linarith
      exact (div_le_iff₀ hww_pos).1 h3
    rw [← Real.sqrt_mul hvv]
    exact abs_le_of_sq_le_sq (by rw [Real.sq_sqrt (mul_nonneg hvv hww)]; exact hsq)
      (Real.sqrt_nonneg _)

theorem floerMetric_add_sq_le (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (u v : F.target.E) :
    F.floerMetric s x (u + v) (u + v) ≤
      2 * F.floerMetric s x u u + 2 * F.floerMetric s x v v := by
  have hdiff : 0 ≤ F.floerMetric s x (u + (-1 : ℝ) • v) (u + (-1 : ℝ) • v) :=
    floerMetric_nonneg' F s x _
  rw [floerMetric_add_left', floerMetric_add_right', floerMetric_add_right',
    floerMetric_smul_left', floerMetric_smul_right', floerMetric_smul_right',
    floerMetric_smul_left', F.floerMetric_symm s x v u] at hdiff
  rw [floerMetric_add_left', floerMetric_add_right', floerMetric_add_right',
    F.floerMetric_symm s x v u]
  linarith

theorem floerMetric_eq_gAt (F : FloerCylinderInput) (s : ℝ) (a x : F.target.M)
    (hx : x ∈ (extChartAt F.target.I a).source) (v w : F.target.E) :
    F.floerMetric s x v w =
      gAt F s a (extChartAt F.target.I a x) (F.target.toCoords a x v) (F.target.toCoords a x w) := by
  have hy : extChartAt F.target.I a x ∈ (F.localChart a).target :=
    (extChartAt F.target.I a).map_source hx
  rw [← metricAt_eq F s a hy]
  unfold FloerCylinderInput.metricAt FloerCylinderInput.fromCoords FloerCylinderInput.localChart
  have h1 : (extChartAt F.target.I a).symm (extChartAt F.target.I a x) = x :=
    (extChartAt F.target.I a).left_inv hx
  have hv : mfderiv 𝓘(ℝ, F.target.E) F.target.I (extChartAt F.target.I a).symm
      (extChartAt F.target.I a x) (F.target.toCoords a x v) = v :=
    DFunLike.congr_fun (fromCoords_comp_toCoords a x hx) v
  have hw : mfderiv 𝓘(ℝ, F.target.E) F.target.I (extChartAt F.target.I a).symm
      (extChartAt F.target.I a x) (F.target.toCoords a x w) = w :=
    DFunLike.congr_fun (fromCoords_comp_toCoords a x hx) w
  rw [h1]
  exact congrArg₂ (F.floerMetric s x) hv.symm hw.symm

theorem continuousOn_gAt (F : FloerCylinderInput) (a : F.target.M) :
    ContinuousOn (fun z : ℝ × F.target.E => gAt F z.1 a z.2)
      (Set.univ ×ˢ (extChartAt F.target.I a).target) := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  haveI := F.target.σ.manifold
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  have hcf : ContinuousOn (fun z : ℝ × F.target.E => chartForm F a z.2)
      (Set.univ ×ˢ (extChartAt F.target.I a).target) :=
    (contDiffOn_chartForm F a).continuousOn.comp continuous_snd.continuousOn fun _ hz => hz.2
  have hJ : ContinuousOn (fun z : ℝ × F.target.E => F.complexAt z.1 a z.2)
      (Set.univ ×ˢ (extChartAt F.target.I a).target) := by
    have hsm := chartJ_smooth F.path a
    refine hsm.continuousOn.congr fun z hz => ?_
    ext v
    unfold FloerCylinderInput.complexAt floerChartJ FloerCylinderInput.toCoords
      FloerCylinderInput.fromCoords FloerCylinderInput.localChart
      FloerTarget.toCoords FloerTarget.fromCoords
    simp only [ContinuousLinearMap.comp_apply]
    rw [(extChartAt F.target.I a).right_inv hz.2]
    rfl
  have hpre : Continuous (fun A : F.target.E →L[ℝ] F.target.E =>
      (ContinuousLinearMap.compL ℝ F.target.E F.target.E ℝ).flip A) :=
    (ContinuousLinearMap.compL ℝ F.target.E F.target.E ℝ).flip.continuous
  have hcomp : ContinuousOn (fun z : ℝ × F.target.E =>
      ((ContinuousLinearMap.compL ℝ F.target.E F.target.E ℝ).flip (F.complexAt z.1 a z.2)).comp
        (chartForm F a z.2))
      (Set.univ ×ˢ (extChartAt F.target.I a).target) :=
    (ContinuousLinearMap.compL ℝ F.target.E (F.target.E →L[ℝ] ℝ) (F.target.E →L[ℝ] ℝ)).isBoundedBilinearMap.continuous.comp_continuousOn
      ((hpre.comp_continuousOn hJ).prod hcf)
  exact hcomp.congr fun z _ => by ext v w; rfl

/-- Uniform upper and lower bounds for `gAt` on a compact chart subset over all `s ∈ ℝ`,
given that `F.path.J` is constant outside `[-R_J, R_J]`. -/
theorem exists_chart_metric_bounds {p' q' : FloerEnd T} {R_J : ℕ}
    (st : FloerStage T p' q' k δ R_J) (a : T.M)
    {K : Set T.E} (hKc : IsCompact K) (hK_sub : K ⊆ (extChartAt T.I a).target) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ (s : ℝ) (y : T.E), y ∈ K → ∀ v : T.E,
        c_lo * ‖v‖ ^ 2 ≤ gAt st.includeData.1.raw s a y v v ∧
        gAt st.includeData.1.raw s a y v v ≤ c_hi * ‖v‖ ^ 2 := by
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let F := st.includeData.1.raw
  let clamp : ℝ → ℝ := fun s => max (-(R_J : ℝ)) (min (R_J : ℝ) s)
  have hJ_clamp : ∀ s : ℝ, F.path.J s = F.path.J (clamp s) := fun s => by
    change st.path.J s = st.path.J (clamp s)
    by_cases hhi : (R_J : ℝ) ≤ s
    · have hc : clamp s = (R_J : ℝ) := by
        dsimp [clamp]; rw [min_eq_left hhi, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) R_J])]
      rw [hc, (st.right s hhi).2, (st.right (R_J : ℝ) le_rfl).2]
    · by_cases hlo : s ≤ -(R_J : ℝ)
      · have hc : clamp s = -(R_J : ℝ) := by
          dsimp [clamp]
          rw [min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) R_J]), max_eq_left hlo]
        rw [hc, (st.left s hlo).2, (st.left (-(R_J : ℝ)) le_rfl).2]
      · have hc : clamp s = s := by
          dsimp [clamp]; rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)]
        rw [hc]
  have hg_clamp : ∀ s y v w, gAt F s a y v w = gAt F (clamp s) a y v w := fun s y v w => by
    unfold gAt FloerCylinderInput.complexAt
    simp only [hJ_clamp s]
  by_cases hE_triv : Subsingleton T.E
  · refine ⟨1, 1, one_pos, one_pos, fun s y _ v => ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0; simp [gAt]
  · obtain ⟨v₀, hv₀⟩ : ∃ v : T.E, v ≠ 0 := by
      by_contra h; push_neg at h; exact hE_triv ⟨fun a b => by rw [h a, h b]⟩
    by_cases hKe : K = ∅
    · subst hKe; exact ⟨1, 1, one_pos, one_pos, fun _ _ hy => absurd hy (Set.not_mem_empty _)⟩
    · obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.2 hKe
      let S : Set ((ℝ × T.E) × T.E) :=
        (Set.Icc (-(R_J : ℝ)) (R_J : ℝ) ×ˢ K) ×ˢ Metric.sphere (0 : T.E) 1
      have hSc : IsCompact S :=
        (isCompact_Icc.prod hKc).prod (isCompact_sphere (0 : T.E) 1)
      have hSne : S.Nonempty :=
        ⟨((0, y₀), (‖v₀‖⁻¹ : ℝ) • v₀),
          ⟨⟨⟨neg_nonpos.2 (Nat.cast_nonneg _), Nat.cast_nonneg _⟩, hy₀⟩,
            by simp [Metric.mem_sphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]⟩⟩
      let φ : (ℝ × T.E) × T.E → ℝ := fun z => gAt F z.1.1 a z.1.2 z.2 z.2
      have hφ_cont : ContinuousOn φ S := by
        have hg_c := (continuousOn_gAt F a).comp (continuous_fst.continuousOn (s := S))
          (fun z hz => ⟨mem_univ _, hK_sub hz.1.2⟩)
        exact ((hg_c.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn)
      obtain ⟨z_min, hz_min, hmin⟩ := hSc.exists_isMinOn hSne hφ_cont
      obtain ⟨z_max, hz_max, hmax⟩ := hSc.exists_isMaxOn hSne hφ_cont
      have hv_min_ne : z_min.2 ≠ 0 := by
        intro h0; have hm := hz_min.2; rw [h0, Metric.mem_sphere, dist_self] at hm; norm_num at hm
      have hc_lo_pos : 0 < φ z_min := gAt_pos F z_min.1.1 a (hK_sub hz_min.1.2) hv_min_ne
      have hc_hi_pos : 0 < φ z_max := lt_of_lt_of_le hc_lo_pos (hmin hz_max)
      refine ⟨φ z_min, φ z_max, hc_lo_pos, hc_hi_pos, fun s y hy v => ?_⟩
      rw [hg_clamp s y v v]
      by_cases hv : v = 0
      · subst hv; simp [gAt]
      · set u : T.E := (‖v‖⁻¹ : ℝ) • v
        have hu_mem : ((clamp s, y), u) ∈ S := by
          refine ⟨⟨⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R_J]) (min_le_left _ _)⟩, hy⟩, ?_⟩
          simp [u, Metric.mem_sphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
        have hhom : gAt F (clamp s) a y v v = ‖v‖ ^ 2 * φ ((clamp s, y), u) := by
          have hv_eq : v = ‖v‖ • u := by
            dsimp [u]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
          conv_lhs => rw [hv_eq]
          simp only [φ, _root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
        rw [hhom]
        exact ⟨by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hmin hu_mem) (sq_nonneg ‖v‖),
          by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hmax hu_mem) (sq_nonneg ‖v‖)⟩

/-! ### Part 2: Uniform convergence of pregluing maps and metric–transport comparison (Fact B) -/

/-- For any open neighbourhood `O` of the diagonal in `T.M × T.M`, `(u_{L₀} y, u_L y) ∈ O` holds
uniformly over all `y ∈ PlaneCoord` for `L` sufficiently close to `L₀`. -/
theorem unif_close_preglue {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {O : Set (T.M × T.M)} (hO : IsOpen O) (hdiag : ∀ x : T.M, (x, x) ∈ O) :
    ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∀ y : PlaneCoord, ((d L₀).glued.stage.map.outward true y, (d L).glued.stage.map.outward true y) ∈ O := by
  haveI := T.σ.manifold
  haveI := T.compact
  haveI := T.hausdorff
  have hstep_nbhd : ∀ x : T.M, ∃ V : Set T.M, IsOpen V ∧ x ∈ V ∧ V ×ˢ V ⊆ O := fun x => by
    obtain ⟨U₁, U₂, hU₁, hU₂, hx₁, hx₂, hsub⟩ := isOpen_prod_iff.1 hO x x (hdiag x)
    exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩, fun z hz => hsub ⟨hz.1.1, hz.2.2⟩⟩
  -- For `p.loop` and `r.loop`, build open neighbourhoods `Wp, Wr ⊆ T.M × FloerTime` such that
  -- `(x₁, t) ∈ Wp ∧ (x₂, t) ∈ Wp → (x₁, x₂) ∈ O`
  have build_loop_nbhd : ∀ (e : FloerEnd T), ∃ W : Set (T.M × FloerTime), IsOpen W ∧
      (∀ t : FloerTime, (e.loop t, t) ∈ W) ∧
      (∀ (t : FloerTime) (x₁ x₂ : T.M), (x₁, t) ∈ W → (x₂, t) ∈ W → (x₁, x₂) ∈ O) := by
    intro e
    have hcomp_O : ∃ O' : Set (T.M × T.M), IsOpen O' ∧ (∀ x : T.M, (x, x) ∈ O') ∧
        (∀ x y z : T.M, (x, y) ∈ O' → (x, z) ∈ O' → (y, z) ∈ O) := by
      choose V₀ hV₀ hxV₀ hV₀O using hstep_nbhd
      haveI : T2Space T.M := T.hausdorff
      have hshrink : ∀ x : T.M, ∃ U₁ : Set T.M, IsOpen U₁ ∧ x ∈ U₁ ∧ closure U₁ ⊆ V₀ x := fun x => by
        obtain ⟨U₁, V₁, hU₁, hV₁, h1, h2, hdisj⟩ :=
          normal_separation (isClosed_singleton (x := x)) (hV₀ x).isClosed_compl
            (Set.disjoint_singleton_left.2 (by simp [hxV₀ x]))
        exact ⟨U₁, hU₁, h1 rfl,
          (closure_minimal hdisj.subset_compl_right hV₁.isClosed_compl).trans
            (Set.compl_subset_comm.1 h2)⟩
      choose U₁ hU₁ hxU₁ hclU₁ using hshrink
      obtain ⟨tM, htM⟩ := isCompact_univ.elim_finite_subcover U₁ hU₁
        (fun x _ => Set.mem_iUnion.2 ⟨x, hxU₁ x⟩)
      let O' : Set (T.M × T.M) := ⋂ a ∈ tM, (((closure (U₁ a))ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ V₀ a))
      refine ⟨O', isOpen_biInter_finset fun a _ =>
          (isClosed_closure.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod (hV₀ a)),
        fun x => Set.mem_iInter₂.2 fun a _ => by
          by_cases hx : x ∈ closure (U₁ a)
          · exact Or.inr ⟨mem_univ _, hclU₁ a hx⟩
          · exact Or.inl ⟨hx, mem_univ _⟩,
        fun x y z hxy hxz => ?_⟩
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (htM (mem_univ x))
      have hxcl : x ∈ closure (U₁ a) := subset_closure hxa
      have hyV : y ∈ V₀ a := by
        rcases Set.mem_iInter₂.1 hxy a ha with ⟨hnot, _⟩ | ⟨_, hy⟩
        · exact absurd hxcl hnot
        · exact hy
      have hzV : z ∈ V₀ a := by
        rcases Set.mem_iInter₂.1 hxz a ha with ⟨hnot, _⟩ | ⟨_, hz⟩
        · exact absurd hxcl hnot
        · exact hz
      exact hV₀O a ⟨hyV, hzV⟩
    obtain ⟨O', hO'_open, hO'_diag, hO'_trans⟩ := hcomp_O
    have he_cont : Continuous e.loop := continuous_coinduced_dom.2 e.smooth.continuous
    refine ⟨{z : T.M × FloerTime | (e.loop z.2, z.1) ∈ O'},
      hO'_open.preimage ((he_cont.comp continuous_snd).prod_mk continuous_fst),
      fun t => hO'_diag (e.loop t),
      fun t x₁ x₂ h₁ h₂ => hO'_trans (e.loop t) x₁ x₂ h₁ h₂⟩
  obtain ⟨Wp, hWp_open, hWp_mem, hWp_O⟩ := build_loop_nbhd p
  obtain ⟨Wr, hWr_open, hWr_mem, hWr_O⟩ := build_loop_nbhd r
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.1 (tendstoLoop_of_angle m₁.stage.map.positive Wp hWp_open hWp_mem)
  obtain ⟨S₂, hS₂⟩ := Filter.eventually_atBot.1 (tendstoLoop_of_angle m₂.stage.map.negative Wr hWr_open hWr_mem)
  set S : ℝ := max (max S₁ (-S₂)) 0 + max Lmax 0 + 2
  have hS_def : S = max (max S₁ (-S₂)) 0 + max Lmax 0 + 2 := rfl
  have hS_pos : 1 ≤ S := by dsimp [S]; linarith [le_max_right (max S₁ (-S₂)) 0, le_max_right Lmax 0]
  -- Compact core `K_core = [0, 1] × [-S, S]`
  let e_plane : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun p => p.1 • planeDir 0 + p.2 • planeDir 1
      left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
      right_inv := fun p => by ext <;> simp [planeDir]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
        (EuclideanSpace.proj (1 : Fin 2)).continuous
      continuous_invFun := (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const) }
  let K_core : Set PlaneCoord := e_plane.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-S) S)
  have hKc : IsCompact K_core := (isCompact_Icc.prod isCompact_Icc).image e_plane.symm.continuous
  have hcont_out := continuous_preglue_outward htube d hd
  have hev_core : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∀ y ∈ K_core, ((d L₀).glued.stage.map.outward true y, (d L).glued.stage.map.outward true y) ∈ O := by
    refine hKc.eventually_forall_of_forall_eventually fun y _ => ?_
    have hpair_cont : ContinuousAt (fun z : Set.Icc Lmin Lmax × PlaneCoord =>
        ((d L₀).glued.stage.map.outward true z.2, (d z.1).glued.stage.map.outward true z.2)) (L₀, y) :=
      (hcont_out.comp (continuous_const.prod_mk continuous_snd)).continuousAt.prod hcont_out.continuousAt
    exact hpair_cont.eventually (hO.mem_nhds (hdiag _))
  filter_upwards [hev_core] with L hLcore y
  by_cases hy_hi : S ≤ y 1
  · have hy1 : 1 ≤ y 1 := hS_pos.trans hy_hi
    have hL_le : L.1 ≤ max Lmax 0 := L.2.2.trans (le_max_left _ _)
    have hL₀_le : L₀.1 ≤ max Lmax 0 := L₀.2.2.trans (le_max_left _ _)
    have h1 : (d L₀).glued.stage.map.outward true y = m₁.stage.map.u ((y 0 : FloerTime), y 1 - L₀.1) :=
      (hd L₀).2.2.2.2.2.1 _ _ hy1
    have h2 : (d L).glued.stage.map.outward true y = m₁.stage.map.u ((y 0 : FloerTime), y 1 - L.1) :=
      (hd L).2.2.2.2.2.1 _ _ hy1
    rw [h1, h2]
    exact hWp_O (y 0 : FloerTime) _ _
      (hS₁ (y 1 - L₀.1) (by linarith [hS_def, le_max_left S₁ (-S₂), le_max_left (max S₁ (-S₂)) 0]) (y 0 : FloerTime))
      (hS₁ (y 1 - L.1) (by linarith [hS_def, le_max_left S₁ (-S₂), le_max_left (max S₁ (-S₂)) 0]) (y 0 : FloerTime))
  · by_cases hy_lo : y 1 ≤ -S
    · have hy1 : y 1 ≤ -1 := by linarith
      have hL_le : L.1 ≤ max Lmax 0 := L.2.2.trans (le_max_left _ _)
      have hL₀_le : L₀.1 ≤ max Lmax 0 := L₀.2.2.trans (le_max_left _ _)
      have h1 : (d L₀).glued.stage.map.outward true y = m₂.stage.map.u ((y 0 : FloerTime), y 1 + L₀.1) :=
        (hd L₀).2.2.2.2.2.2.1 _ _ hy1
      have h2 : (d L).glued.stage.map.outward true y = m₂.stage.map.u ((y 0 : FloerTime), y 1 + L.1) :=
        (hd L).2.2.2.2.2.2.1 _ _ hy1
      rw [h1, h2]
      exact hWr_O (y 0 : FloerTime) _ _
        (hS₂ (y 1 + L₀.1) (by linarith [hS_def, le_max_right S₁ (-S₂), le_max_left (max S₁ (-S₂)) 0]) (y 0 : FloerTime))
        (hS₂ (y 1 + L.1) (by linarith [hS_def, le_max_right S₁ (-S₂), le_max_left (max S₁ (-S₂)) 0]) (y 0 : FloerTime))
    · -- Shift `y 0` into `[0, 1]` using `1`-periodicity of `u.outward true`
      let y' : PlaneCoord := (Int.fract (y 0)) • planeDir 0 + (y 1) • planeDir 1
      have hy'_mem : y' ∈ K_core :=
        ⟨(Int.fract (y 0), y 1),
          ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
      have hper : ∀ (u : FloerCylinderMap T p r), u.outward true y = u.outward true y' := fun u => by
        change u.u ((y 0 : FloerTime), y 1) = u.u ((y' 0 : FloerTime), y' 1)
        have h0 : y' 0 = Int.fract (y 0) := by simp [y', planeDir]
        have h1 : y' 1 = y 1 := by simp [y', planeDir]
        rw [h0, h1]
        congr 1; ext
        · change QuotientAddGroup.mk (y 0) = QuotientAddGroup.mk (Int.fract (y 0))
          rw [QuotientAddGroup.eq]
          refine ⟨-⌊y 0⌋, ?_⟩
          show (-⌊y 0⌋ : ℤ) • (1 : ℝ) = -(y 0) + Int.fract (y 0)
          rw [Int.fract, zsmul_eq_mul, mul_one]; push_cast; ring
        · rfl
      rw [hper _, hper _]
      exact hLcore y' hy'_mem

/-- Relative closeness of `g(s₁, x₁)(P(x₀, x₁) v, P(x₀, x₁) w)` to `g(s₀, x₀)(v, w)` for a
single fixed stage `st` and real transport `tr`, uniformly over all `(s₀, s₁, x₀, x₁)` close to
the diagonal. -/
private theorem metric_transport_close_of_stage {p' q' : FloerEnd T} {R_J : ℕ}
    (st : FloerStage T p' q' k δ R_J) (tr : FloerRealTransport T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (O : Set (T.M × T.M)) (δ_s : ℝ), IsOpen O ∧ (∀ x : T.M, (x, x) ∈ O) ∧ 0 < δ_s ∧
      ∀ (s₀ s₁ : ℝ) (x₀ x₁ : T.M), |s₁ - s₀| < δ_s → (x₀, x₁) ∈ O →
        ∀ v w : T.E,
          |st.includeData.1.raw.floerMetric s₁ x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ w) -
            st.includeData.1.raw.floerMetric s₀ x₀ v w| ≤
          ε * Real.sqrt (st.includeData.1.raw.floerMetric s₀ x₀ v v) *
              Real.sqrt (st.includeData.1.raw.floerMetric s₀ x₀ w w) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.compact
  haveI := T.hausdorff
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let F := st.includeData.1.raw
  let clamp : ℝ → ℝ := fun s => max (-(R_J : ℝ)) (min (R_J : ℝ) s)
  have hclamp_lip : ∀ s₀ s₁ : ℝ, |clamp s₁ - clamp s₀| ≤ |s₁ - s₀| := fun s₀ s₁ => by
    have hmin_lip : ∀ a x y : ℝ, |min a x - min a y| ≤ |x - y| := fun a x y => by
      rw [abs_le]; constructor <;>
      · rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy <;>
        simp only [min_eq_left, min_eq_right, hx, hy, sub_self, neg_le, neg_neg, abs_nonneg] <;>
        first | exact neg_abs_le _ | exact le_abs_self _ | linarith [le_abs_self (x - y), neg_abs_le (x - y)]
    have hmax_lip : ∀ a x y : ℝ, |max a x - max a y| ≤ |x - y| := fun a x y => by
      rw [abs_le]; constructor <;>
      · rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy <;>
        simp only [max_eq_left, max_eq_right, hx, hy, sub_self, neg_le, neg_neg, abs_nonneg] <;>
        first | exact neg_abs_le _ | exact le_abs_self _ | linarith [le_abs_self (x - y), neg_abs_le (x - y)]
    exact (hmax_lip _ _ _).trans (hmin_lip _ _ _)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc (-(R_J : ℝ)) (R_J : ℝ) := fun s =>
    ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) R_J]) (min_le_left _ _)⟩
  have hJ_clamp : ∀ s : ℝ, F.path.J s = F.path.J (clamp s) := fun s => by
    change st.path.J s = st.path.J (clamp s)
    by_cases hhi : (R_J : ℝ) ≤ s
    · have hc : clamp s = (R_J : ℝ) := by
        dsimp [clamp]; rw [min_eq_left hhi, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) R_J])]
      rw [hc, (st.right s hhi).2, (st.right (R_J : ℝ) le_rfl).2]
    · by_cases hlo : s ≤ -(R_J : ℝ)
      · have hc : clamp s = -(R_J : ℝ) := by
          dsimp [clamp]
          rw [min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) R_J]), max_eq_left hlo]
        rw [hc, (st.left s hlo).2, (st.left (-(R_J : ℝ)) le_rfl).2]
      · have hc : clamp s = s := by
          dsimp [clamp]; rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)]
        rw [hc]
  have hF_clamp : ∀ s x v w, F.floerMetric s x v w = F.floerMetric (clamp s) x v w := fun s x v w => by
    unfold FloerCylinderInput.floerMetric
    rw [hJ_clamp s]
  -- Local chart lemma around each point `a : T.M`
  have hloc : ∀ a : T.M, ∃ (U_a V_a : Set T.M) (δ_a : ℝ),
      IsOpen U_a ∧ IsOpen V_a ∧ a ∈ U_a ∧ closure U_a ⊆ V_a ∧ 0 < δ_a ∧
      ∀ (s₀ s₁ : ℝ) (x₀ x₁ : T.M), s₀ ∈ Set.Icc (-(R_J : ℝ)) (R_J : ℝ) →
        s₁ ∈ Set.Icc (-(R_J : ℝ)) (R_J : ℝ) → |s₁ - s₀| < δ_a →
        x₀ ∈ closure U_a → x₁ ∈ V_a →
        ∀ v w : T.E,
          |F.floerMetric s₁ x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ w) - F.floerMetric s₀ x₀ v w| ≤
          ε * Real.sqrt (F.floerMetric s₀ x₀ v v) * Real.sqrt (F.floerMetric s₀ x₀ w w) := by
    intro a
    obtain ⟨W₁, W₂, hW₁, hW₂, haW₁, haW₂, hsmP⟩ :=
      tr.smooth_in_charts a a (tr.diag_mem a) a a (mem_extChartAt_source a) (mem_extChartAt_source a)
    let W_int : Set T.E := W₁ ∩ W₂ ∩ (extChartAt T.I a).target
    have hW_int_open : IsOpen W_int := (hW₁.inter hW₂).inter (isOpen_extChartAt_target a)
    have ha_int : extChartAt T.I a a ∈ W_int := ⟨⟨haW₁, haW₂⟩, mem_extChartAt_target a⟩
    obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.isOpen_iff.1 hW_int_open (extChartAt T.I a a) ha_int
    let K_e : Set T.E := Metric.closedBall (extChartAt T.I a a) (r₀ / 2)
    have hKe_sub : K_e ⊆ W_int := (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball_sub
    have hKe_tgt : K_e ⊆ (extChartAt T.I a).target := fun _ hz => (hKe_sub hz).2
    let P_chart : T.E × T.E → (T.E →L[ℝ] T.E) := fun p =>
      let w₁ := (extChartAt T.I a).symm p.1
      let w₂ := (extChartAt T.I a).symm p.2
      (T.toCoords a w₂).comp ((tr.map w₁ w₂).comp (T.fromCoords a w₁))
    have hP_cont : ContinuousOn P_chart (W_int ×ˢ W_int) :=
      hsmP.continuousOn.mono fun z hz => ⟨hz.1.1.1, hz.2.1.2⟩
    let g_c : ℝ × T.E → (T.E →L[ℝ] T.E →L[ℝ] ℝ) := fun p => gAt F p.1 a p.2
    have hgc_cont : ContinuousOn g_c (Set.univ ×ˢ (extChartAt T.I a).target) := continuousOn_gAt F a
    let E_fun : ((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E) → ℝ := fun z =>
      |g_c (z.1.1.2, z.1.2.2) (P_chart z.1.2 z.2.1) (P_chart z.1.2 z.2.2) -
        g_c (z.1.1.1, z.1.2.1) z.2.1 z.2.2| /
      (Real.sqrt (g_c (z.1.1.1, z.1.2.1) z.2.1 z.2.1) *
        Real.sqrt (g_c (z.1.1.1, z.1.2.1) z.2.2 z.2.2))
    let S_dom : Set (((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E)) :=
      (((Set.Icc (-(R_J : ℝ)) (R_J : ℝ) ×ˢ Set.Icc (-(R_J : ℝ)) (R_J : ℝ)) ×ˢ (K_e ×ˢ K_e)) ×ˢ
        (Metric.sphere (0 : T.E) 1 ×ˢ Metric.sphere (0 : T.E) 1))
    have hE_cont : ContinuousOn E_fun S_dom := by
      have hg1 : ContinuousOn (fun z : ((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E) =>
          g_c (z.1.1.1, z.1.2.1)) S_dom :=
        hgc_cont.comp
          (((continuous_fst.comp (continuous_fst.comp continuous_fst)).prod_mk
            (continuous_fst.comp (continuous_snd.comp continuous_fst))).continuousOn (s := S_dom))
          fun _ hz => ⟨mem_univ _, hKe_tgt hz.1.2.1⟩
      have hg2 : ContinuousOn (fun z : ((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E) =>
          g_c (z.1.1.2, z.1.2.2)) S_dom :=
        hgc_cont.comp
          (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prod_mk
            (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousOn (s := S_dom))
          fun _ hz => ⟨mem_univ _, hKe_tgt hz.1.2.2⟩
      have hPc : ContinuousOn (fun z : ((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E) =>
          P_chart z.1.2) S_dom :=
        hP_cont.comp ((continuous_snd.comp continuous_fst).continuousOn (s := S_dom))
          fun _ hz => ⟨hKe_sub hz.1.2.1, hKe_sub hz.1.2.2⟩
      have hv1 : ContinuousOn (fun z : ((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E) => z.2.1) S_dom :=
        (continuous_fst.comp continuous_snd).continuousOn
      have hv2 : ContinuousOn (fun z : ((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E) => z.2.2) S_dom :=
        (continuous_snd.comp continuous_snd).continuousOn
      have hnum : ContinuousOn (fun z =>
          |g_c (z.1.1.2, z.1.2.2) (P_chart z.1.2 z.2.1) (P_chart z.1.2 z.2.2) -
            g_c (z.1.1.1, z.1.2.1) z.2.1 z.2.2|) S_dom :=
        continuous_abs.comp_continuousOn
          (((hg2.clm_apply (hPc.clm_apply hv1)).clm_apply (hPc.clm_apply hv2)).sub
            ((hg1.clm_apply hv1).clm_apply hv2))
      have hden : ContinuousOn (fun z =>
          Real.sqrt (g_c (z.1.1.1, z.1.2.1) z.2.1 z.2.1) *
            Real.sqrt (g_c (z.1.1.1, z.1.2.1) z.2.2 z.2.2)) S_dom :=
        (Real.continuous_sqrt.comp_continuousOn ((hg1.clm_apply hv1).clm_apply hv1)).mul
          (Real.continuous_sqrt.comp_continuousOn ((hg1.clm_apply hv2).clm_apply hv2))
      refine hnum.div hden fun z hz => ?_
      have hv1_ne : z.2.1 ≠ 0 := by
        intro h0; have hm := hz.2.1; rw [h0, Metric.mem_sphere, dist_self] at hm; norm_num at hm
      have hv2_ne : z.2.2 ≠ 0 := by
        intro h0; have hm := hz.2.2; rw [h0, Metric.mem_sphere, dist_self] at hm; norm_num at hm
      exact mul_ne_zero (Real.sqrt_pos.2 (gAt_pos F z.1.1.1 a (hKe_tgt hz.1.2.1) hv1_ne)).ne'
        (Real.sqrt_pos.2 (gAt_pos F z.1.1.1 a (hKe_tgt hz.1.2.1) hv2_ne)).ne'
    -- `E_fun` vanishes on the diagonal `s₁ = s₀ ∧ y₁ = y₀`
    have hE_diag : ∀ (s : ℝ) (y v w : T.E),
        s ∈ Set.Icc (-(R_J : ℝ)) (R_J : ℝ) → y ∈ K_e →
        v ∈ Metric.sphere (0 : T.E) 1 → w ∈ Metric.sphere (0 : T.E) 1 →
        E_fun (((s, s), (y, y)), (v, w)) = 0 := by
      intro s y v w _ hy _ _
      have hy_tgt : y ∈ (extChartAt T.I a).target := hKe_tgt hy
      have hsrc : (extChartAt T.I a).symm y ∈ (extChartAt T.I a).source :=
        (extChartAt T.I a).map_target hy_tgt
      have hPid : P_chart (y, y) = ContinuousLinearMap.id ℝ T.E := by
        dsimp only [P_chart]
        rw [tr.map_diag, ContinuousLinearMap.id_comp]
        exact toCoords_comp_fromCoords a _ hsrc
      simp [E_fun, hPid]
    -- By compactness of `Icc × K_e × S¹ × S¹`, find `δ_a > 0` and `r_a > 0`
    let K_diag : Set (((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E)) :=
      {z ∈ S_dom | z.1.1.1 = z.1.1.2 ∧ z.1.2.1 = z.1.2.2}
    have hKdiag_cpt : IsCompact K_diag := by
      haveI : T2Space ℝ := metric_t2Space ℝ
      haveI : T2Space T.E := metric_t2Space T.E
      have hS_cpt : IsCompact S_dom :=
        ((isCompact_Icc.prod isCompact_Icc).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).prod
          ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
      have hcl : IsClosed {z : ((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E) |
          z.1.1.1 = z.1.1.2 ∧ z.1.2.1 = z.1.2.2} :=
        (isClosed_eq (continuous_fst.comp (continuous_fst.comp continuous_fst))
          (continuous_snd.comp (continuous_fst.comp continuous_fst))).inter
          (isClosed_eq (continuous_fst.comp (continuous_snd.comp continuous_fst))
            (continuous_snd.comp (continuous_snd.comp continuous_fst)))
      exact hS_cpt.inter_right hcl
    -- For each `(s, y, v, w)` on the diagonal, `E_fun < ε` on a small metric ball in `S_dom`
    have hrad_diag : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ S_dom,
        |z.1.1.2 - z.1.1.1| < ρ → dist z.1.2.2 z.1.2.1 < ρ → E_fun z < ε := by
      have hball_pt : ∀ z ∈ K_diag, ∃ ρ : ℝ, 0 < ρ ∧
          ∀ z' ∈ S_dom, dist z' z < ρ → E_fun z' < ε := by
        intro z hz
        have hEz : E_fun z = 0 := by
          rcases z with ⟨⟨⟨s₀, s₁⟩, ⟨y₀, y₁⟩⟩, ⟨v, w⟩⟩
          obtain ⟨hs, hy⟩ := hz.2
          dsimp only at hs hy
          subst hs; subst hy
          exact hE_diag s₀ y₀ v w hz.1.1.1.1 hz.1.1.2.1 hz.1.2.1 hz.1.2.2
        obtain ⟨ρ, hρ, hsub⟩ := Metric.continuousOn_iff.1 hE_cont z hz.1 ε hε
        refine ⟨ρ, hρ, fun z' hz' hd => ?_⟩
        have hdist := hsub z' hz' hd
        rw [hEz, Real.dist_eq, sub_zero] at hdist
        exact (abs_lt.1 hdist).2
      choose ρ hρ_pos hρ_lt using hball_pt
      obtain ⟨s_fin, hs_fin⟩ := hKdiag_cpt.elim_finite_subcover
        (fun z : K_diag => Metric.ball z.1 (ρ z.1 z.2 / 2))
        (fun _ => isOpen_ball) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hρ_pos z hz))⟩)
      by_cases hne : s_fin.Nonempty
      · set ρ_min : ℝ := s_fin.inf' hne fun z => ρ z.1 z.2 / 2
        have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff hne).2 fun z _ => half_pos (hρ_pos z.1 z.2)
        refine ⟨ρ_min, hρ_min_pos, fun z hz hs hy => ?_⟩
        let z₀ : ((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E) :=
          (((z.1.1.1, z.1.1.1), (z.1.2.1, z.1.2.1)), z.2)
        have hz₀_diag : z₀ ∈ K_diag :=
          ⟨⟨⟨⟨hz.1.1.1, hz.1.1.1⟩, ⟨hz.1.2.1, hz.1.2.1⟩⟩, hz.2⟩, rfl, rfl⟩
        obtain ⟨w, hw_mem, hz₀_ball⟩ := Set.mem_iUnion₂.1 (hs_fin hz₀_diag)
        have hdist_zz₀ : dist z z₀ < ρ w.1 w.2 / 2 := by
          have hle : ρ_min ≤ ρ w.1 w.2 / 2 := Finset.inf'_le (f := fun z : K_diag => ρ z.1 z.2 / 2) hw_mem
          have h1 : dist z.1.1 z₀.1.1 < ρ_min := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
            exact hs
          have h2 : dist z.1.2 z₀.1.2 < ρ_min := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            exact hy
          have h3 : dist z z₀ < ρ_min := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq]
            exact max_lt h1 h2
          exact lt_of_lt_of_le h3 hle
        have hdist_zw : dist z w.1 < ρ w.1 w.2 := by
          calc dist z w.1 ≤ dist z z₀ + dist z₀ w.1 := dist_triangle _ _ _
            _ < ρ w.1 w.2 / 2 + ρ w.1 w.2 / 2 := add_lt_add hdist_zz₀ hz₀_ball
            _ = ρ w.1 w.2 := add_halves _
        exact hρ_lt w.1 w.2 z hz hdist_zw
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨1, one_pos, fun z hz _ _ => ?_⟩
        exfalso
        let z₀ : ((ℝ × ℝ) × (T.E × T.E)) × (T.E × T.E) :=
          (((z.1.1.1, z.1.1.1), (z.1.2.1, z.1.2.1)), z.2)
        have hz₀_diag : z₀ ∈ K_diag :=
          ⟨⟨⟨⟨hz.1.1.1, hz.1.1.1⟩, ⟨hz.1.2.1, hz.1.2.1⟩⟩, hz.2⟩, rfl, rfl⟩
        have hmem := hs_fin hz₀_diag
        simp [hne] at hmem
    obtain ⟨ρ, hρ_pos, hρ_lt⟩ := hrad_diag
    set r_u : ℝ := min (r₀ / 4) (ρ / 4)
    have hr_u : 0 < r_u := lt_min (by positivity) (by positivity)
    let U_a : Set T.M := (extChartAt T.I a).source ∩ (extChartAt T.I a) ⁻¹' Metric.ball (extChartAt T.I a a) r_u
    let V_a : Set T.M := (extChartAt T.I a).source ∩ (extChartAt T.I a) ⁻¹' Metric.ball (extChartAt T.I a a) (2 * r_u)
    have hUa_open : IsOpen U_a :=
      (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) isOpen_ball
    have hVa_open : IsOpen V_a :=
      (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) isOpen_ball
    have ha_Ua : a ∈ U_a := ⟨mem_extChartAt_source a, Metric.mem_ball_self hr_u⟩
    have hcl_sub : closure U_a ⊆ V_a := by
      have hK_img : IsCompact ((extChartAt T.I a).symm '' Metric.closedBall (extChartAt T.I a a) r_u) :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((continuousOn_extChartAt_symm a).mono (fun z hz =>
            hKe_tgt (Metric.closedBall_subset_closedBall (by have := min_le_left (r₀ / 4) (ρ / 4); linarith) hz)))
      have hU_sub_K : U_a ⊆ (extChartAt T.I a).symm '' Metric.closedBall (extChartAt T.I a a) r_u := by
        intro x hx
        exact ⟨extChartAt T.I a x, Metric.ball_subset_closedBall hx.2, (extChartAt T.I a).left_inv hx.1⟩
      have hcl_K : closure U_a ⊆ (extChartAt T.I a).symm '' Metric.closedBall (extChartAt T.I a a) r_u :=
        closure_minimal hU_sub_K hK_img.isClosed
      rintro x hx
      obtain ⟨y, hy_cb, rfl⟩ := hcl_K hx
      have hy_tgt : y ∈ (extChartAt T.I a).target :=
        hKe_tgt (Metric.closedBall_subset_closedBall (by have := min_le_left (r₀ / 4) (ρ / 4); linarith) hy_cb)
      refine ⟨(extChartAt T.I a).map_target hy_tgt, ?_⟩
      change extChartAt T.I a ((extChartAt T.I a).symm y) ∈ Metric.ball _ (2 * r_u)
      rw [(extChartAt T.I a).right_inv hy_tgt]
      exact Metric.closedBall_subset_ball (by linarith) hy_cb
    refine ⟨U_a, V_a, ρ, hUa_open, hVa_open, ha_Ua, hcl_sub, hρ_pos, ?_⟩
    intro s₀ s₁ x₀ x₁ hs₀ hs₁ hsd hx₀ hx₁ v w
    have hx₀_V : x₀ ∈ V_a := hcl_sub hx₀
    have hx₀_src : x₀ ∈ (extChartAt T.I a).source := hx₀_V.1
    have hx₁_src : x₁ ∈ (extChartAt T.I a).source := hx₁.1
    set y₀ := extChartAt T.I a x₀
    set y₁ := extChartAt T.I a x₁
    have hy₀_Ke : y₀ ∈ K_e :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by have := min_le_left (r₀ / 4) (ρ / 4); linarith) hx₀_V.2)
    have hy₁_Ke : y₁ ∈ K_e :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by have := min_le_left (r₀ / 4) (ρ / 4); linarith) hx₁.2)
    have hy_dist : dist y₁ y₀ < ρ := by
      have h1 : dist y₁ (extChartAt T.I a a) < 2 * r_u := hx₁.2
      have h2 : dist y₀ (extChartAt T.I a a) < 2 * r_u := hx₀_V.2
      have h3 : r_u ≤ ρ / 4 := min_le_right _ _
      calc dist y₁ y₀ ≤ dist y₁ (extChartAt T.I a a) + dist (extChartAt T.I a a) y₀ := dist_triangle _ _ _
        _ = dist y₁ (extChartAt T.I a a) + dist y₀ (extChartAt T.I a a) := by rw [dist_comm (extChartAt T.I a a)]
        _ < 2 * r_u + 2 * r_u := add_lt_add h1 h2
        _ ≤ ρ := by linarith
    -- Express both metrics in chart `a`
    set v' := T.toCoords a x₀ v
    set w' := T.toCoords a x₀ w
    have hPv : T.toCoords a x₁ (tr.map x₀ x₁ v) = P_chart (y₀, y₁) v' := by
      dsimp only [P_chart, y₀, y₁, v']
      rw [(extChartAt T.I a).left_inv hx₀_src, (extChartAt T.I a).left_inv hx₁_src]
      simp only [ContinuousLinearMap.comp_apply]
      have hfv : T.fromCoords a x₀ (T.toCoords a x₀ v) = v :=
        DFunLike.congr_fun (fromCoords_comp_toCoords a x₀ hx₀_src) v
      rw [hfv]
    have hPw : T.toCoords a x₁ (tr.map x₀ x₁ w) = P_chart (y₀, y₁) w' := by
      dsimp only [P_chart, y₀, y₁, w']
      rw [(extChartAt T.I a).left_inv hx₀_src, (extChartAt T.I a).left_inv hx₁_src]
      simp only [ContinuousLinearMap.comp_apply]
      have hfw : T.fromCoords a x₀ (T.toCoords a x₀ w) = w :=
        DFunLike.congr_fun (fromCoords_comp_toCoords a x₀ hx₀_src) w
      rw [hfw]
    rw [floerMetric_eq_gAt F s₁ a x₁ hx₁_src, floerMetric_eq_gAt F s₀ a x₀ hx₀_src,
      floerMetric_eq_gAt F s₀ a x₀ hx₀_src v v, floerMetric_eq_gAt F s₀ a x₀ hx₀_src w w]
    change |gAt F s₁ a y₁ (T.toCoords a x₁ (tr.map x₀ x₁ v)) (T.toCoords a x₁ (tr.map x₀ x₁ w)) -
        gAt F s₀ a y₀ v' w'| ≤
      ε * Real.sqrt (gAt F s₀ a y₀ v' v') * Real.sqrt (gAt F s₀ a y₀ w' w')
    rw [hPv, hPw]
    by_cases hv' : v' = 0
    · rw [hv', map_zero]; simp [gAt]
    · by_cases hw' : w' = 0
      · rw [hw', map_zero]; simp [gAt]
      · set u₁ : T.E := (‖v'‖⁻¹ : ℝ) • v'
        set u₂ : T.E := (‖w'‖⁻¹ : ℝ) • w'
        have hu₁ : u₁ ∈ Metric.sphere (0 : T.E) 1 := by
          simp [u₁, Metric.mem_sphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv')]
        have hu₂ : u₂ ∈ Metric.sphere (0 : T.E) 1 := by
          simp [u₂, Metric.mem_sphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw')]
        have hlt := hρ_lt (((s₀, s₁), (y₀, y₁)), (u₁, u₂))
          ⟨⟨⟨hs₀, hs₁⟩, ⟨hy₀_Ke, hy₁_Ke⟩⟩, ⟨hu₁, hu₂⟩⟩ hsd hy_dist
        have hden_pos : 0 < Real.sqrt (gAt F s₀ a y₀ u₁ u₁) * Real.sqrt (gAt F s₀ a y₀ u₂ u₂) :=
          mul_pos (Real.sqrt_pos.2 (gAt_pos F s₀ a (hKe_tgt hy₀_Ke) (by
            intro h0; rw [h0, Metric.mem_sphere, dist_self] at hu₁; norm_num at hu₁)))
            (Real.sqrt_pos.2 (gAt_pos F s₀ a (hKe_tgt hy₀_Ke) (by
              intro h0; rw [h0, Metric.mem_sphere, dist_self] at hu₂; norm_num at hu₂)))
        have hunit : |gAt F s₁ a y₁ (P_chart (y₀, y₁) u₁) (P_chart (y₀, y₁) u₂) -
            gAt F s₀ a y₀ u₁ u₂| ≤
            ε * Real.sqrt (gAt F s₀ a y₀ u₁ u₁) * Real.sqrt (gAt F s₀ a y₀ u₂ u₂) := by
          dsimp only [E_fun, g_c] at hlt
          rw [mul_assoc]
          exact ((div_lt_iff₀ hden_pos).1 hlt).le
        have hv_eq : v' = ‖v'‖ • u₁ := by
          dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv'), one_smul]
        have hw_eq : w' = ‖w'‖ • u₂ := by
          dsimp [u₂]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw'), one_smul]
        conv_lhs => rw [hv_eq, hw_eq]
        conv_rhs => rw [hv_eq, hw_eq]
        have hL_sc : |gAt F s₁ a y₁ (P_chart (y₀, y₁) (‖v'‖ • u₁)) (P_chart (y₀, y₁) (‖w'‖ • u₂)) -
            gAt F s₀ a y₀ (‖v'‖ • u₁) (‖w'‖ • u₂)| =
            ‖v'‖ * ‖w'‖ * |gAt F s₁ a y₁ (P_chart (y₀, y₁) u₁) (P_chart (y₀, y₁) u₂) -
              gAt F s₀ a y₀ u₁ u₂| := by
          simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
          rw [show ‖w'‖ * (‖v'‖ * gAt F s₁ a y₁ (P_chart (y₀, y₁) u₁) (P_chart (y₀, y₁) u₂)) -
              ‖w'‖ * (‖v'‖ * gAt F s₀ a y₀ u₁ u₂) =
              (‖v'‖ * ‖w'‖) * (gAt F s₁ a y₁ (P_chart (y₀, y₁) u₁) (P_chart (y₀, y₁) u₂) -
                gAt F s₀ a y₀ u₁ u₂) by ring, abs_mul, abs_of_nonneg (by positivity)]
        have hR1 : Real.sqrt (gAt F s₀ a y₀ (‖v'‖ • u₁) (‖v'‖ • u₁)) =
            ‖v'‖ * Real.sqrt (gAt F s₀ a y₀ u₁ u₁) := by
          simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
          rw [show ‖v'‖ * (‖v'‖ * gAt F s₀ a y₀ u₁ u₁) = ‖v'‖ ^ 2 * gAt F s₀ a y₀ u₁ u₁ by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        have hR2 : Real.sqrt (gAt F s₀ a y₀ (‖w'‖ • u₂) (‖w'‖ • u₂)) =
            ‖w'‖ * Real.sqrt (gAt F s₀ a y₀ u₂ u₂) := by
          simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
          rw [show ‖w'‖ * (‖w'‖ * gAt F s₀ a y₀ u₂ u₂) = ‖w'‖ ^ 2 * gAt F s₀ a y₀ u₂ u₂ by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        rw [hL_sc, hR1, hR2]
        have hmul := mul_le_mul_of_nonneg_left hunit (mul_nonneg (norm_nonneg v') (norm_nonneg w'))
        linarith
  -- Patch finitely many charts over compact `T.M`
  choose U_a V_a δ_a hUa hVa haUa hclUa hδa hbound using hloc
  obtain ⟨finM, hfinM⟩ := isCompact_univ.elim_finite_subcover U_a hUa
    (fun x _ => Set.mem_iUnion.2 ⟨x, haUa x⟩)
  let O : Set (T.M × T.M) := ⋂ a ∈ finM, (((closure (U_a a))ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ V_a a))
  have hO_open : IsOpen O := isOpen_biInter_finset fun a _ =>
    (isClosed_closure.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod (hVa a))
  have hO_diag : ∀ x : T.M, (x, x) ∈ O := fun x => Set.mem_iInter₂.2 fun a _ => by
    by_cases hx : x ∈ closure (U_a a)
    · exact Or.inr ⟨mem_univ _, hclUa a hx⟩
    · exact Or.inl ⟨hx, mem_univ _⟩
  by_cases hne : finM.Nonempty
  · set δ_s : ℝ := finM.inf' hne δ_a
    have hδ_s : 0 < δ_s := (Finset.lt_inf'_iff hne).2 fun a _ => hδa a
    refine ⟨O, δ_s, hO_open, hO_diag, hδ_s, fun s₀ s₁ x₀ x₁ hsd hOmem v w => ?_⟩
    obtain ⟨a, ha, hx₀_Ua⟩ := Set.mem_iUnion₂.1 (hfinM (mem_univ x₀))
    have hx₀_cl : x₀ ∈ closure (U_a a) := subset_closure hx₀_Ua
    have hx₁_Va : x₁ ∈ V_a a := by
      rcases Set.mem_iInter₂.1 hOmem a ha with ⟨hnot, _⟩ | ⟨_, hx₁⟩
      · exact absurd hx₀_cl hnot
      · exact hx₁
    have hsd_cl : |clamp s₁ - clamp s₀| < δ_a a :=
      lt_of_le_of_lt (hclamp_lip s₀ s₁) (lt_of_lt_of_le hsd (Finset.inf'_le (f := δ_a) ha))
    rw [hF_clamp s₁, hF_clamp s₀, hF_clamp s₀ x₀ v v, hF_clamp s₀ x₀ w w]
    exact hbound a (clamp s₀) (clamp s₁) x₀ x₁ (hclamp_mem s₀) (hclamp_mem s₁) hsd_cl hx₀_cl hx₁_Va v w
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨O, 1, hO_open, hO_diag, one_pos, fun _ _ x₀ _ _ _ _ _ => ?_⟩
    exfalso; have := hfinM (mem_univ x₀); simp [hne] at this

/-- Fact B: uniform relative closeness of `g_L(y)(σs(L, y) v, σs(L, y) w)` to `g_{L₀}(y)(v, w)`
over ALL `y ∈ PlaneCoord`. -/
theorem metric_transport_unif_close {A : FloerTube q} {Lmin Lmax : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A Lmin)
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀,
      ∀ (y : PlaneCoord) (v w : T.E),
        let σ := g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y
        |(d L).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L).glued.stage.map y) (σ v) (σ w) -
          (d L₀).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) v w| ≤
        ε * Real.sqrt ((d L₀).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) v v) *
            Real.sqrt ((d L₀).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) w w) := by
  obtain ⟨O₁, δ₁, hO₁, hO₁d, hδ₁, hbd₁⟩ := metric_transport_close_of_stage m₁.stage g.transport hε
  obtain ⟨O₂, δ₂, hO₂, hO₂d, hδ₂, hbd₂⟩ := metric_transport_close_of_stage m₂.stage g.transport hε
  have hev_O := unif_close_preglue htube d hd L₀ (hO₁.inter hO₂) (fun x => ⟨hO₁d x, hO₂d x⟩)
  have hev_L : ∀ᶠ L : Set.Icc Lmin Lmax in 𝓝 L₀, |L.1 - L₀.1| < min δ₁ δ₂ := by
    have hc : Continuous (fun L : Set.Icc Lmin Lmax => |L.1 - L₀.1|) :=
      continuous_abs.comp (continuous_subtype_val.sub continuous_const)
    have h0 : |L₀.1 - L₀.1| < min δ₁ δ₂ := by simp [lt_min hδ₁ hδ₂]
    exact hc.continuousAt.eventually (Iio_mem_nhds h0)
  filter_upwards [hev_O, hev_L] with L hLO hLL y v w
  have hσ_eq : ∀ u : T.E,
      g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y u =
        g.transport.map (floerPoint (d L₀).glued.stage.map y) (floerPoint (d L).glued.stage.map y) u := fun u =>
    g.srcTransport_eq ⟨(preglueStage d hd L).includeData, hγU L⟩ y u
  dsimp only
  rw [hσ_eq v, hσ_eq w]
  by_cases hy0 : 0 ≤ y 1
  · have hJ0 := ((hd L₀).2.2.2.1 (y 1) hy0).2
    have hJL := ((hd L).2.2.2.1 (y 1) hy0).2
    have hdiff : |(y 1 - L.1) - (y 1 - L₀.1)| < δ₁ := by
      rw [show (y 1 - L.1) - (y 1 - L₀.1) = -(L.1 - L₀.1) by ring, abs_neg]
      exact lt_of_lt_of_le hLL (min_le_left _ _)
    have hmet0 : ∀ u₁ u₂,
        (d L₀).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) u₁ u₂ =
        m₁.stage.includeData.1.raw.floerMetric (y 1 - L₀.1) (floerPoint (d L₀).glued.stage.map y) u₁ u₂ :=
      fun u₁ u₂ => by unfold FloerCylinderInput.floerMetric; change T.σ.omega _ _ (((d L₀).glued.stage.path.J (y 1)).endo _ _) = _; rw [hJ0]; rfl
    have hmetL : ∀ u₁ u₂,
        (d L).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L).glued.stage.map y) u₁ u₂ =
        m₁.stage.includeData.1.raw.floerMetric (y 1 - L.1) (floerPoint (d L).glued.stage.map y) u₁ u₂ :=
      fun u₁ u₂ => by unfold FloerCylinderInput.floerMetric; change T.σ.omega _ _ (((d L).glued.stage.path.J (y 1)).endo _ _) = _; rw [hJL]; rfl
    rw [hmetL, hmet0, hmet0 v v, hmet0 w w]
    exact hbd₁ (y 1 - L₀.1) (y 1 - L.1) _ _ hdiff (hLO y).1 v w
  · have hyle : y 1 ≤ 0 := le_of_not_ge hy0
    have hJ0 := ((hd L₀).2.2.2.2.1 (y 1) hyle).2
    have hJL := ((hd L).2.2.2.2.1 (y 1) hyle).2
    have hdiff : |(y 1 + L.1) - (y 1 + L₀.1)| < δ₂ := by
      rw [show (y 1 + L.1) - (y 1 + L₀.1) = L.1 - L₀.1 by ring]
      exact lt_of_lt_of_le hLL (min_le_right _ _)
    have hmet0 : ∀ u₁ u₂,
        (d L₀).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) u₁ u₂ =
        m₂.stage.includeData.1.raw.floerMetric (y 1 + L₀.1) (floerPoint (d L₀).glued.stage.map y) u₁ u₂ :=
      fun u₁ u₂ => by unfold FloerCylinderInput.floerMetric; change T.σ.omega _ _ (((d L₀).glued.stage.path.J (y 1)).endo _ _) = _; rw [hJ0]; rfl
    have hmetL : ∀ u₁ u₂,
        (d L).glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint (d L).glued.stage.map y) u₁ u₂ =
        m₂.stage.includeData.1.raw.floerMetric (y 1 + L.1) (floerPoint (d L).glued.stage.map y) u₁ u₂ :=
      fun u₁ u₂ => by unfold FloerCylinderInput.floerMetric; change T.σ.omega _ _ (((d L).glued.stage.path.J (y 1)).endo _ _) = _; rw [hJL]; rfl
    rw [hmetL, hmet0, hmet0 v v, hmet0 w w]
    exact hbd₂ (y 1 + L₀.1) (y 1 + L.1) _ _ hdiff (hLO y).2 v w

/-! ### Part 3: Pulled-back source equivalence and Fact A (`inner_le_C_norm_sq`) -/

/-- Canonical source model comparison `(d L).glued.W ≃L[ℝ] g.W` into the fixed trivialization fibre `g.W`. -/
def pulledSrcEquiv {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    (L : Set.Icc Lmin Lmax) :
    (d L).glued.W ≃L[ℝ] g.W :=
  let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  let e_mod : (d L).glued.W ≃L[ℝ] g.toTrivialization.Ws ⟨(preglueStage d hd L).includeData, hγU L⟩ :=
    Classical.choose (hsec.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.W
      (g.toTrivialization.Ws ⟨(preglueStage d hd L).includeData, hγU L⟩)
      (d L).glued.src (g.toTrivialization.srcModel ⟨(preglueStage d hd L).includeData, hγU L⟩))
  e_mod.trans (g.toTrivialization.srcIso ⟨(preglueStage d hd L).includeData, hγU L⟩).symm

theorem source_rel_ae_eq' {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (m : FloerSourceModel x W) {w : W} {ξ₁ ξ₂ : FloerAlong x.raw}
    (h₁ : m.rel w ξ₁) (h₂ : m.rel w ξ₂) : ∀ᵐ y : PlaneCoord, ξ₁ y = ξ₂ y := by
  have hsub : m.rel (w + (-1 : ℝ) • w) (ξ₁ + (-1 : ℝ) • ξ₂) :=
    m.isRealization.rel_add _ _ _ _ h₁ (m.isRealization.rel_smul (-1) w ξ₂ h₂)
  rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_self] at hsub
  have hmem : ξ₁ - ξ₂ ∈ (sourceSpace m.choice).sub :=
    m.isRealization.rep_mem _ _ hsub
  have hnrm : (sourceSpace m.choice).nrm (ξ₁ - ξ₂) = 0 := by
    have := m.isRealization.norm_rep _ _ hsub
    simpa using this.symm
  have hlim := (source_controlled m.choice).limit (fun _ => ξ₁ - ξ₂)
    (fun _ => hmem) (fun n => by rw [hnrm]; positivity)
  filter_upwards [hlim] with y hy
  have hzero : (ξ₁ - ξ₂) y = 0 := by
    by_contra hne
    have hpos : 0 < ‖(ξ₁ - ξ₂) y‖ := norm_pos_iff.2 hne
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy (‖(ξ₁ - ξ₂) y‖) hpos
    have hlt := hN N le_rfl
    rw [dist_zero_right] at hlt
    exact lt_irrefl _ hlt
  exact sub_eq_zero.1 hzero

theorem source_rel_congr_ae' {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (m : FloerSourceModel x W) {w : W} {ξ₁ ξ₂ : FloerAlong x.raw}
    (h₁ : m.rel w ξ₁) (hae : ∀ᵐ y : PlaneCoord, ξ₁ y = ξ₂ y) : m.rel w ξ₂ := by
  have hzero : ∀ᵐ y : PlaneCoord, (ξ₂ - ξ₁) y = 0 := by
    filter_upwards [hae] with y hy
    simp [Pi.sub_apply, hy]
  have hmem0 : ξ₂ - ξ₁ ∈ (sourceSpace m.choice).sub :=
    ((ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.alongSeminorm
      x m.choice x.raw.k).1 (ξ₂ - ξ₁) hzero).1
  have hmem₂ : ξ₂ ∈ m.choice.sourceCarrier := by
    have hadd := (sourceSpace m.choice).sub.add_mem
      (m.isRealization.rep_mem _ _ h₁) hmem0
    have heq : ξ₁ + (ξ₂ - ξ₁) = ξ₂ := add_sub_cancel ξ₁ ξ₂
    rwa [heq] at hadd
  exact m.ae_rep w ξ₁ ξ₂ h₁ hae hmem₂

theorem pulledSrcEquiv_rep {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    (L : Set.Icc Lmin Lmax) (w : (d L).glued.W) (ξ : FloerAlong (d L).glued.stage.includeData.1.raw)
    (hξ : (d L).glued.src.rel w ξ) :
    g.toTrivialization.srcRef.rel (pulledSrcEquiv d hd L₀ g hγU L w)
      (fun y => (g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y).symm (ξ y)) := by
  let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  let hspec := Classical.choose_spec (hsec.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.W
    (g.toTrivialization.Ws ⟨(preglueStage d hd L).includeData, hγU L⟩)
    (d L).glued.src (g.toTrivialization.srcModel ⟨(preglueStage d hd L).includeData, hγU L⟩))
  let w' : g.W := pulledSrcEquiv d hd L₀ g hγU L w
  obtain ⟨ζ, hζ⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w'
  have hrep1 := g.toTrivialization.src_rep ⟨(preglueStage d hd L).includeData, hγU L⟩ w' ζ hζ
  have hrep2 : (g.toTrivialization.srcModel ⟨(preglueStage d hd L).includeData, hγU L⟩).rel
      (g.toTrivialization.srcIso ⟨(preglueStage d hd L).includeData, hγU L⟩ w') ξ := by
    have heq : g.toTrivialization.srcIso ⟨(preglueStage d hd L).includeData, hγU L⟩ w' =
        Classical.choose (hsec.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.W
          (g.toTrivialization.Ws ⟨(preglueStage d hd L).includeData, hγU L⟩)
          (d L).glued.src (g.toTrivialization.srcModel ⟨(preglueStage d hd L).includeData, hγU L⟩)) w :=
      (g.toTrivialization.srcIso ⟨(preglueStage d hd L).includeData, hγU L⟩).apply_symm_apply _
    rw [heq]; exact hspec.1 w ξ hξ
  have hae := source_rel_ae_eq' _ hrep1 hrep2
  refine source_rel_congr_ae' g.toTrivialization.srcRef hζ ?_
  filter_upwards [hae] with y hy
  dsimp only [floerTransportSection] at hy
  rw [← hy, ContinuousLinearEquiv.symm_apply_apply]

theorem pulledSrcEquiv_symm_rep {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U)
    (L : Set.Icc Lmin Lmax) (w : g.W) (ξ : FloerAlong (preglueStage d hd L₀).includeData.1.raw)
    (hξ : g.toTrivialization.srcRef.rel w ξ) :
    (d L).glued.src.rel ((pulledSrcEquiv d hd L₀ g hγU L).symm w)
      (fun y => g.toTrivialization.srcTransport ⟨(preglueStage d hd L).includeData, hγU L⟩ y (ξ y)) := by
  let hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  let e_mod := Classical.choose (hsec.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.W
    (g.toTrivialization.Ws ⟨(preglueStage d hd L).includeData, hγU L⟩)
    (d L).glued.src (g.toTrivialization.srcModel ⟨(preglueStage d hd L).includeData, hγU L⟩))
  let hspec := Classical.choose_spec (hsec.2.2.2.1 (d L).glued.stage.includeData.1 (d L).glued.W
    (g.toTrivialization.Ws ⟨(preglueStage d hd L).includeData, hγU L⟩)
    (d L).glued.src (g.toTrivialization.srcModel ⟨(preglueStage d hd L).includeData, hγU L⟩))
  let u : (d L).glued.W := (pulledSrcEquiv d hd L₀ g hγU L).symm w
  obtain ⟨ζ, hζ⟩ := (d L).glued.src.isRealization.exists_rep u
  have hrep1 := g.toTrivialization.src_rep ⟨(preglueStage d hd L).includeData, hγU L⟩ w ξ hξ
  have hrep2 : (g.toTrivialization.srcModel ⟨(preglueStage d hd L).includeData, hγU L⟩).rel
      (g.toTrivialization.srcIso ⟨(preglueStage d hd L).includeData, hγU L⟩ w) ζ := by
    have heq : e_mod u = g.toTrivialization.srcIso ⟨(preglueStage d hd L).includeData, hγU L⟩ w :=
      e_mod.apply_symm_apply _
    rw [← heq]
    exact hspec.1 u ζ hζ
  have hae := source_rel_ae_eq' _ hrep2 hrep1
  exact source_rel_congr_ae' (d L).glued.src hζ hae

/-- On a patch `P`, the `L²` integral of `f` is bounded by `(chartSobolevNorm P.region k 2 f) ^ 2`. -/
private theorem lintegral_sq_le_chartSobolevNorm_sq {V : Set PlaneCoord} (hV : IsOpen V)
    {k : ℕ} {f : PlaneCoord → ℝ} (hf : IsChartSobolev V k 2 f) :
    ∫⁻ y in V, ENNReal.ofReal ((f y) ^ 2) ≤ ENNReal.ofReal ((chartSobolevNorm V k 2 f) ^ 2) := by
  have hne : chartSobolevENorm V k 2 f ≠ ⊤ :=
    FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hV hf
  have hpow : (chartSobolevENorm V k 2 f) ^ (2 : ℝ) = chartSobolevNormPow V k 2 f := by
    unfold chartSobolevENorm; rw [← ENNReal.rpow_mul]; norm_num
  have hle : ∫⁻ y in V, ENNReal.ofReal ((f y) ^ 2) ≤ chartSobolevNormPow V k 2 f := by
    refine le_iInf₂ fun G hG => ?_
    rw [Tube.jetPow_eq]
    have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
    have hae : f =ᵐ[volume.restrict V] G (0, 0) := (hG (0, 0) h00).1
    have heq : ∫⁻ y in V, ENNReal.ofReal ((f y) ^ 2) = ∫⁻ y in V, ENNReal.ofReal ((G (0, 0) y) ^ 2) :=
      lintegral_congr_ae (hae.mono fun y hy => by dsimp only; rw [hy])
    rw [heq]
    exact Finset.single_le_sum (f := fun ab => ∫⁻ y in V, ENNReal.ofReal ((G ab y) ^ 2))
      (fun _ _ => zero_le _) h00
  refine hle.trans_eq ?_
  rw [← hpow, ← ENNReal.ofReal_toReal hne, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
  norm_cast

/-- On an end tail `endPeriod cut`, `∫⁻ ‖f y‖² ≤ (floerTailNorm k δ cut f) ^ 2` for `δ ≥ 0, cut ≥ 0`. -/
private theorem lintegral_tail_sq_le_floerTailNorm_sq {n k : ℕ} {δ cut : ℝ}
    (hδ : 0 ≤ δ) (hcut : 0 ≤ cut) {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ cut f) :
    ∑ i : Fin n, ∫⁻ y in endPeriod cut, ENNReal.ofReal ((f y i) ^ 2) ≤
      ENNReal.ofReal ((floerTailNorm k δ cut f) ^ 2) := by
  have hpow_lt : (⨅ G, ⨅ (_ : FloerTailJet k cut f G), floerTailJetPow k δ cut G) < ⊤ := by
    obtain ⟨G, hG, hlt⟩ := hf
    exact lt_of_le_of_lt (iInf₂_le G hG) hlt
  have hle : (∑ i : Fin n, ∫⁻ y in endPeriod cut, ENNReal.ofReal ((f y i) ^ 2)) ≤
      ⨅ G, ⨅ (_ : FloerTailJet k cut f G), floerTailJetPow k δ cut G := by
    refine le_iInf₂ fun G hG => Finset.sum_le_sum fun i _ => ?_
    have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
    have hsub_m : volume.restrict (endPeriod cut) ≤ volume.restrict (endStrip cut) := by
      -- `endPeriod cut` differs from `endPeriod cut ∩ endStrip cut` only on `{y 1 = cut}` of measure 0!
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
        ∫⁻ y in endPeriod cut, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_endPeriod' cut) fun y hy => ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : 1 ≤ Real.exp (2 * δ * y 1) := Real.one_le_exp (by nlinarith [hy.2.2])
      nlinarith [sq_nonneg (G i (0, 0) y)]
    exact h2.trans (Finset.single_le_sum
      (f := fun ab => ∫⁻ y in endPeriod cut, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
      (fun _ _ => zero_le _) h00)
  refine hle.trans_eq ?_
  unfold floerTailNorm
  set I := ⨅ G, ⨅ (_ : FloerTailJet k cut f G), floerTailJetPow k δ cut G
  have hI_ne : I ≠ ⊤ := hpow_lt.ne
  have hrt_ne : I ^ (1 / (2 : ℝ)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hI_ne
  rw [show (I ^ (1 / (2 : ℝ))).toReal ^ 2 = (I ^ (1 / (2 : ℝ))).toReal ^ (2 : ℝ) by norm_cast,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal hrt_ne, ← ENNReal.rpow_mul]
  norm_num

/-- Fact A: at fixed `L₀`, the intrinsic `L²` norm squared `(d L₀).inner` is bounded by `C * ‖w‖²`
on `g.W`. -/
theorem inner_le_C_norm_sq {A : FloerTube q} {Lmin Lmax : ℝ}
    (d : Set.Icc Lmin Lmax → FloerGluingDiagram m₁ m₂)
    (hd : ∀ L, (d L).IsPregluing A L.1)
    (hL2 : ∀ L, (d L).L2Sub = ⊤)
    (L₀ : Set.Icc Lmin Lmax)
    {U : Set (FloerParameterFiber T p r k δ)}
    (g : FloerGeometricTrivialization (preglueStage d hd L₀).includeData U)
    (hγU : ∀ L : Set.Icc Lmin Lmax, (preglueStage d hd L).includeData ∈ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : g.W,
      (d L₀).inner ⟨(pulledSrcEquiv d hd L₀ g hγU L₀).symm w, (hL2 L₀).symm ▸ Submodule.mem_top⟩
        ⟨(pulledSrcEquiv d hd L₀ g hγU L₀).symm w, (hL2 L₀).symm ▸ Submodule.mem_top⟩ ≤
      C * ‖w‖ ^ 2 := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  let x₀ := (preglueStage d hd L₀).includeData
  let F := x₀.1.raw
  let c₀ := g.toTrivialization.srcRef.choice
  -- 1. Patch upper bounds: `g_{L₀}(y)(v, v) ≤ C_patch j * ∑ i, (P.expr v i)^2` on `(c₀.patch j).region`
  have hpatch_bd : ∀ j : Fin c₀.m, ∃ C_j : ℝ, 0 < C_j ∧
      ∀ y ∈ (c₀.patch j).region, ∀ v : T.E,
        F.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) v v ≤
          C_j * ∑ i : Fin (c₀.patch j).dim,
            ((c₀.patch j).frame (T.toCoords (c₀.patch j).base (floerPoint (d L₀).glued.stage.map y) v) i) ^ 2 := by
    intro j
    let P := c₀.patch j
    let baseP : T.M := P.base
    have hu_cont : Continuous (floerPoint (d L₀).glued.stage.map) := Tube.outward_cont (d L₀).glued.stage.map true
    have hP_in : ∀ y ∈ closure P.region, floerPoint (d L₀).glued.stage.map y ∈ (extChartAt T.I baseP).source :=
      fun y hy => P.inPatch hy
    let K_j : Set T.E := (extChartAt T.I baseP ∘ floerPoint (d L₀).glued.stage.map) '' closure P.region
    have hKj_cpt : IsCompact K_j :=
      P.isCompact_closure.image_of_continuousOn
        ((continuousOn_extChartAt baseP).comp hu_cont.continuousOn hP_in)
    have hKj_sub : K_j ⊆ (extChartAt T.I baseP).target := by
      rintro _ ⟨y, hy, rfl⟩; exact (extChartAt T.I baseP).map_source (hP_in y hy)
    obtain ⟨_, c_hi, _, hc_hi, hbd⟩ := exists_chart_metric_bounds (d L₀).glued.stage baseP hKj_cpt hKj_sub
    let C_f : ℝ := ‖P.frame.symm.toContinuousLinearMap‖ ^ 2
    refine ⟨c_hi * (C_f + 1) * (P.dim + 1), by positivity, fun y hy v => ?_⟩
    have hsrc : floerPoint (d L₀).glued.stage.map y ∈ (extChartAt T.I baseP).source :=
      hP_in y (subset_closure hy)
    have hmem : extChartAt T.I baseP (floerPoint (d L₀).glued.stage.map y) ∈ K_j :=
      ⟨y, subset_closure hy, rfl⟩
    rw [floerMetric_eq_gAt F (y 1) baseP _ hsrc]
    have h1 := (hbd (y 1) _ hmem (T.toCoords baseP (floerPoint (d L₀).glued.stage.map y) v)).2
    set u : Fin P.dim → ℝ := P.frame (T.toCoords baseP (floerPoint (d L₀).glued.stage.map y) v)
    have hnorm_le : ‖T.toCoords baseP (floerPoint (d L₀).glued.stage.map y) v‖ ^ 2 ≤
        C_f * (∑ i : Fin P.dim, (u i) ^ 2) := by
      have heq : T.toCoords baseP (floerPoint (d L₀).glued.stage.map y) v = P.frame.symm u :=
        (P.frame.symm_apply_apply _).symm
      rw [heq]
      have h2 : ‖P.frame.symm u‖ ≤ ‖P.frame.symm.toContinuousLinearMap‖ * ‖u‖ :=
        P.frame.symm.toContinuousLinearMap.le_opNorm u
      have h3 : ‖u‖ ^ 2 ≤ ∑ i : Fin P.dim, (u i) ^ 2 := by
        have hle : ‖u‖ ≤ Real.sqrt (∑ i : Fin P.dim, (u i) ^ 2) :=
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
            rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun l : Fin P.dim => (u l) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
        calc ‖u‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin P.dim, (u i) ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = ∑ i : Fin P.dim, (u i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc ‖P.frame.symm u‖ ^ 2
          ≤ (‖P.frame.symm.toContinuousLinearMap‖ * ‖u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = C_f * ‖u‖ ^ 2 := by dsimp [C_f]; ring
        _ ≤ C_f * ∑ i : Fin P.dim, (u i) ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    calc gAt F (y 1) baseP _ _ _
        ≤ c_hi * ‖T.toCoords baseP _ v‖ ^ 2 := h1
      _ ≤ c_hi * (C_f * ∑ i : Fin P.dim, (u i) ^ 2) := mul_le_mul_of_nonneg_left hnorm_le hc_hi.le
      _ ≤ c_hi * (C_f + 1) * (P.dim + 1) * ∑ i : Fin P.dim, (u i) ^ 2 := by
          have hsum_nn : 0 ≤ ∑ i : Fin P.dim, (u i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hdim_ge : (1 : ℝ) ≤ P.dim + 1 := by linarith [Nat.cast_nonneg (α := ℝ) P.dim]
          have hCf_nn : 0 ≤ C_f := sq_nonneg _
          have h1' : C_f ≤ (C_f + 1) * (P.dim + 1) := by nlinarith [hCf_nn]
          have h2' : c_hi * C_f ≤ c_hi * (C_f + 1) * (P.dim + 1) := by nlinarith
          calc c_hi * (C_f * ∑ i : Fin P.dim, (u i) ^ 2)
              = (c_hi * C_f) * ∑ i : Fin P.dim, (u i) ^ 2 := by ring
            _ ≤ (c_hi * (C_f + 1) * (P.dim + 1)) * ∑ i : Fin P.dim, (u i) ^ 2 :=
                mul_le_mul_of_nonneg_right h2' hsum_nn
  choose C_p hCp_pos hCp_bd using hpatch_bd
  -- 2. Tail upper bounds: on `endPeriod c₀.cut`, `g_{L₀}(reflectAt b y)(v, v) ≤ C_t b * ∑ i, (tubeExpr b (c₀.tube b) v i)^2`
  have htail_bd : ∀ b : Bool, ∃ C_b : ℝ, 0 < C_b ∧
      ∀ y ∈ endPeriod c₀.cut, ∀ ξ : FloerAlong F,
        F.floerMetric ((reflectAt b y) 1) (floerPoint (d L₀).glued.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) ≤
          C_b * ∑ i : Fin (c₀.tube b).n, (F.tubeExpr b (c₀.tube b) ξ y i) ^ 2 := by
    intro b
    let orb : FloerEnd T := floerOrbitAt p r b
    let Ab : FloerTube orb := c₀.tube b
    -- Show `{(y 0, Ab.log (y 0) (u.outward b y)) | y ∈ endPeriod c₀.cut}` is precompact inside `Ab.dom`
    have hlog_bd : ∃ K_b : Set (ℝ × (Fin Ab.n → ℝ)), IsCompact K_b ∧
        K_b ⊆ {z | z.2 ∈ Ab.dom (z.1 : FloerTime)} ∧
        ∀ y ∈ endPeriod c₀.cut, (y 0, Ab.log (y 0 : FloerTime) ((d L₀).glued.stage.map.outward b y)) ∈ K_b := by
      -- For large `S`, `‖Ab.log‖ ≤ r_b / 2` inside `Ab.dom`; for `cut ≤ y 1 ≤ S`, compact image!
      have hK0 : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin Ab.n → ℝ)} : Set (Fin Ab.n → ℝ))) :=
        isCompact_Icc.prod isCompact_singleton
      have hK0_sub : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : Fin Ab.n → ℝ)} : Set (Fin Ab.n → ℝ)) ⊆
          {z : ℝ × (Fin Ab.n → ℝ) | z.2 ∈ Ab.dom (z.1 : FloerTime)} := by
        rintro ⟨t, v⟩ ⟨_, hv⟩; rw [Set.mem_singleton_iff] at hv; subst hv; exact Ab.zero _
      obtain ⟨r_b, hr_b, hrb_sub⟩ := hK0.exists_thickening_subset_open Ab.openDom hK0_sub
      let W_real : Set (ℝ × T.M) :=
        {z | z.2 ∈ Ab.image (z.1 : FloerTime) ∧ ‖Ab.log (z.1 : FloerTime) z.2‖ < r_b / 2}
      have hW_real_open : IsOpen W_real :=
        (continuous_norm.comp_continuousOn Ab.smoothLog.continuousOn).isOpen_inter_preimage
          Ab.openImage isOpen_Iio
      let W_b : Set (T.M × FloerTime) := {z | z.1 ∈ Ab.image z.2 ∧ ‖Ab.log z.2 z.1‖ < r_b / 2}
      have hWb_open : IsOpen W_b := by
        rw [isOpen_iff_mem_nhds]
        rintro ⟨x, t⟩ ⟨himg, hlog⟩
        obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
        obtain ⟨U₁, U₂, hU₁, hU₂, hsU₁, hxU₂, hsub⟩ := isOpen_prod_iff.1 hW_real_open s x ⟨himg, hlog⟩
        have hq_open : IsOpen ((QuotientAddGroup.mk : ℝ → FloerTime) '' U₁) := by
          have hpre : IsOpen ((QuotientAddGroup.mk : ℝ → FloerTime) ⁻¹' ((QuotientAddGroup.mk : ℝ → FloerTime) '' U₁)) := by
            have heq : (QuotientAddGroup.mk : ℝ → FloerTime) ⁻¹' ((QuotientAddGroup.mk : ℝ → FloerTime) '' U₁) =
                ⋃ m : ℤ, (fun r : ℝ => r - (m : ℝ)) ⁻¹' U₁ := by
              ext r; simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
              constructor
              · rintro ⟨s', hs', heq⟩; obtain ⟨m, hm⟩ := QuotientAddGroup.eq.1 heq
                refine ⟨m, ?_⟩
                have hm' : (m : ℝ) = -s' + r := by simpa [zsmul_eq_mul] using hm
                rwa [show r - (m : ℝ) = s' by linarith]
              · rintro ⟨m, hm⟩; refine ⟨r - (m : ℝ), hm, QuotientAddGroup.eq.2 ⟨m, ?_⟩⟩
                show (m : ℤ) • (1 : ℝ) = -(r - (m : ℝ)) + r; rw [zsmul_eq_mul, mul_one]; ring
            rw [heq]; exact isOpen_iUnion fun m => hU₁.preimage (continuous_id.sub continuous_const)
          exact isOpen_coinduced.2 hpre
        refine Filter.mem_of_superset ((hU₂.prod hq_open).mem_nhds ⟨hxU₂, ⟨s, hsU₁, rfl⟩⟩) ?_
        rintro ⟨x', t'⟩ ⟨hx', s', hs', rfl⟩
        exact hsub (show (s', x') ∈ U₁ ×ˢ U₂ from ⟨hs', hx'⟩)
      have hWb_mem : ∀ t : FloerTime, (orb.loop t, t) ∈ W_b := fun t => by
        refine ⟨?_, ?_⟩
        · have h0 := (Ab.log_exp t 0 (Ab.zero t)).1; rwa [Ab.center] at h0
        · change ‖Ab.log t (orb.loop t)‖ < r_b / 2
          rw [Ab.log_center, norm_zero]; exact half_pos hr_b
      have hS_ex : ∃ S : ℝ, c₀.cut ≤ S ∧ ∀ y : PlaneCoord, S ≤ y 1 →
          ‖Ab.log (y 0 : FloerTime) ((d L₀).glued.stage.map.outward b y)‖ < r_b / 2 := by
        cases b with
        | true =>
          obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 (tendstoLoop_of_angle (d L₀).glued.stage.map.positive W_b hWb_open hWb_mem)
          exact ⟨max S c₀.cut, le_max_right _ _, fun y hy => (hS (y 1) ((le_max_left _ _).trans hy) (y 0 : FloerTime)).2⟩
        | false =>
          obtain ⟨S, hS⟩ := Filter.eventually_atBot.1 (tendstoLoop_of_angle (d L₀).glued.stage.map.negative W_b hWb_open hWb_mem)
          exact ⟨max (-S) c₀.cut, le_max_right _ _, fun y hy =>
            (hS (-(y 1)) (by linarith [le_max_left (-S) c₀.cut]) (y 0 : FloerTime)).2⟩
      obtain ⟨S, hScut, hS_log⟩ := hS_ex
      let K_far : Set (ℝ × (Fin Ab.n → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Fin Ab.n → ℝ) (r_b / 2)
      let e_pl : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
        { toFun := fun y => (y 0, y 1)
          invFun := fun p => p.1 • planeDir 0 + p.2 • planeDir 1
          left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
          right_inv := fun p => by ext <;> simp [planeDir]
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
            (EuclideanSpace.proj (1 : Fin 2)).continuous
          continuous_invFun := (continuous_fst.smul continuous_const).add
            (continuous_snd.smul continuous_const) }
      let box_near : Set PlaneCoord := e_pl.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc c₀.cut S)
      have hbox_cpt : IsCompact box_near := (isCompact_Icc.prod isCompact_Icc).image e_pl.symm.continuous
      let K_near : Set (ℝ × (Fin Ab.n → ℝ)) :=
        (fun y : PlaneCoord => (y 0, Ab.log (y 0 : FloerTime) ((d L₀).glued.stage.map.outward b y))) '' box_near
      have hnear_cont : ContinuousOn (fun y : PlaneCoord =>
          (y 0, Ab.log (y 0 : FloerTime) ((d L₀).glued.stage.map.outward b y))) box_near := by
        have hout_c := Tube.outward_cont (d L₀).glued.stage.map b
        have harg_c : Continuous (fun y : PlaneCoord => (y 0, (d L₀).glued.stage.map.outward b y)) :=
          (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk hout_c
        refine (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod
          (Ab.smoothLog.continuousOn.comp harg_c.continuousOn ?_)
        rintro y ⟨⟨t, s⟩, ⟨_, ⟨hs_lo, _⟩⟩, rfl⟩
        have h1 : (e_pl.symm (t, s)) 1 = s := by
          change (t • planeDir 0 + s • planeDir 1) 1 = s; simp [planeDir]
        exact c₀.inTube b (e_pl.symm (t, s)) (by rw [h1]; exact hs_lo)
      have hK_near_cpt : IsCompact K_near := hbox_cpt.image_of_continuousOn hnear_cont
      refine ⟨K_far ∪ K_near, (isCompact_Icc.prod (isCompact_closedBall _ _)).union hK_near_cpt, ?_, ?_⟩
      · rintro z (hz | hz)
        · refine hrb_sub (Metric.mem_thickening_iff.2 ⟨(z.1, 0), ⟨hz.1, rfl⟩, ?_⟩)
          rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
          exact lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2) (half_lt_self hr_b)
        · rcases hz with ⟨y, ⟨⟨t, s⟩, ⟨_, ⟨hs_lo, _⟩⟩, rfl⟩, rfl⟩
          have h1 : (e_pl.symm (t, s)) 1 = s := by
            change (t • planeDir 0 + s • planeDir 1) 1 = s; simp [planeDir]
          exact (Ab.exp_log _ _ (c₀.inTube b (e_pl.symm (t, s)) (by rw [h1]; exact hs_lo))).1
      · intro y hy
        by_cases hyS : S ≤ y 1
        · exact Or.inl ⟨⟨hy.1, hy.2.1.le⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using (hS_log y hyS).le⟩
        · exact Or.inr ⟨y, ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1.le⟩, ⟨hy.2.2, le_of_not_ge hyS⟩⟩, e_pl.symm_apply_apply y⟩, rfl⟩
    obtain ⟨K_b, hKb_cpt, hKb_sub, hKb_mem⟩ := hlog_bd
    -- Pull `F.floerMetric` back via `Ab.exp` on the compact set `K_b`: continuous on `K_b × S¹`, hence bounded!
    have hpt_bd : ∀ z ∈ K_b, ∃ (W_z : Set (ℝ × (Fin Ab.n → ℝ))) (C_z : ℝ),
        IsOpen W_z ∧ z ∈ W_z ∧ 0 < C_z ∧
        ∀ z' ∈ W_z, z'.2 ∈ Ab.dom (z'.1 : FloerTime) → ∀ (s : ℝ) (u : Fin Ab.n → ℝ),
          F.floerMetric s (Ab.exp (z'.1 : FloerTime) z'.2)
            (mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (z'.1 : FloerTime)) z'.2 u)
            (mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (z'.1 : FloerTime)) z'.2 u) ≤
          C_z * ∑ i : Fin Ab.n, (u i) ^ 2 := by
      intro z hz
      set x_z : T.M := Ab.exp (z.1 : FloerTime) z.2
      have hopen_z : IsOpen {z' : ℝ × (Fin Ab.n → ℝ) |
          z'.2 ∈ Ab.dom (z'.1 : FloerTime) ∧ Ab.exp (z'.1 : FloerTime) z'.2 ∈ (extChartAt T.I x_z).source} :=
        Ab.smoothExp.continuousOn.isOpen_inter_preimage Ab.openDom (isOpen_extChartAt_source x_z)
      obtain ⟨r_z, hr_z, hball_z⟩ := Metric.isOpen_iff.1 hopen_z z ⟨hz |> hKb_sub, mem_extChartAt_source x_z⟩
      let B_z : Set (ℝ × (Fin Ab.n → ℝ)) := Metric.closedBall z (r_z / 2)
      have hBz_sub : B_z ⊆ {z' | z'.2 ∈ Ab.dom (z'.1 : FloerTime) ∧
          Ab.exp (z'.1 : FloerTime) z'.2 ∈ (extChartAt T.I x_z).source} :=
        (Metric.closedBall_subset_ball (half_lt_self hr_z)).trans hball_z
      let K_img : Set T.E := (fun z' => extChartAt T.I x_z (Ab.exp (z'.1 : FloerTime) z'.2)) '' B_z
      have hKimg_cpt : IsCompact K_img :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((continuousOn_extChartAt x_z).comp (Ab.smoothExp.continuousOn.mono fun _ h => (hBz_sub h).1)
            fun _ h => (hBz_sub h).2)
      have hKimg_sub : K_img ⊆ (extChartAt T.I x_z).target := by
        rintro _ ⟨z', hz', rfl⟩; exact (extChartAt T.I x_z).map_source (hBz_sub hz').2
      obtain ⟨_, c_hi, _, hc_hi, hmet_bd⟩ := exists_chart_metric_bounds (d L₀).glued.stage x_z hKimg_cpt hKimg_sub
      -- Smoothness of `z' ↦ extChartAt x_z (Ab.exp z'.1 z'.2)` gives bounded spatial derivative `fderiv` on `B_z`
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
      -- Relate `T.toCoords x_z (Ab.exp z'.1 z'.2) (mfderiv (Ab.exp z'.1) z'.2 u)` to `fderiv Φ_z z' (0, u)`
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
      calc gAt F s x_z _ _ _
          ≤ c_hi * ‖fderiv ℝ Φ_z z' (0, u)‖ ^ 2 := h1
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
    set w_y := Ab.log (y 0 : FloerTime) ((d L₀).glued.stage.map.outward b y)
    have hmem_Kb : (y 0, w_y) ∈ K_b := hKb_mem y hy
    obtain ⟨z, hz_s, hy_Wz⟩ := Set.mem_iUnion₂.1 (hs_fin hmem_Kb)
    have himg : (d L₀).glued.stage.map.outward b y ∈ Ab.image (y 0 : FloerTime) := c₀.inTube b y hy.2.2
    have hdom_y : w_y ∈ Ab.dom (y 0 : FloerTime) := (Ab.exp_log _ _ himg).1
    have hexp_y : Ab.exp (y 0 : FloerTime) w_y = (d L₀).glued.stage.map.outward b y := (Ab.exp_log _ _ himg).2
    have hout_eq : floerPoint (d L₀).glued.stage.map (reflectAt b y) = (d L₀).glued.stage.map.outward b y := by
      cases b with
      | true => rfl
      | false =>
        change (d L₀).glued.stage.map.u ((((reflectAt false y) 0 : ℝ) : FloerTime), (reflectAt false y) 1) =
          (d L₀).glued.stage.map.u ((y 0 : FloerTime), -(y 1))
        have h0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        rw [h0, h1]
    -- `mfderiv (Ab.exp t) w_y (mfderiv (Ab.log t) (outward b y) v) = v`
    have hinv_d : mfderiv 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (y 0 : FloerTime)) w_y
        (mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime))
          ((d L₀).glued.stage.map.outward b y) v) = v := by
      have hev : (Ab.exp (y 0 : FloerTime) ∘ Ab.log (y 0 : FloerTime)) =ᶠ[𝓝 ((d L₀).glued.stage.map.outward b y)] id := by
        have hopen_img : IsOpen {x : T.M | x ∈ Ab.image (y 0 : FloerTime)} :=
          Ab.openImage.preimage (continuous_const.prod_mk continuous_id)
        filter_upwards [hopen_img.mem_nhds himg] with x hx
        exact (Ab.exp_log (y 0 : FloerTime) x hx).2
      have hmf_log : MDifferentiableAt T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime))
          ((d L₀).glued.stage.map.outward b y) :=
        ((Ab.smoothLog.contMDiffAt (Ab.openImage.mem_nhds himg)).comp _
          (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt (by simp)
      have hmf_exp : MDifferentiableAt 𝓘(ℝ, Fin Ab.n → ℝ) T.I (Ab.exp (y 0 : FloerTime)) w_y :=
        ((Ab.smoothExp.contMDiffAt (Ab.openDom.mem_nhds hdom_y)).comp _
          (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp ((d L₀).glued.stage.map.outward b y) hmf_exp hmf_log
      rw [hev.mfderiv_eq, mfderiv_id] at hc
      exact (DFunLike.congr_fun hc v).symm
    have hle_z := hbdz z.1 z.2 (y 0, w_y) hy_Wz hdom_y ((reflectAt b y) 1)
      (mfderiv T.I 𝓘(ℝ, Fin Ab.n → ℝ) (Ab.log (y 0 : FloerTime)) ((d L₀).glued.stage.map.outward b y) v)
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
    have h2 := hCt_pos true
    have h3 := hCt_pos false
    dsimp [C_tot]; linarith
  refine ⟨C_tot, hCtot_pos, fun w => ?_⟩
  obtain ⟨ξ, hξ_ref⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w
  have hξ_d : (d L₀).glued.src.rel ((pulledSrcEquiv d hd L₀ g hγU L₀).symm w) ξ := by
    have h1 := pulledSrcEquiv_symm_rep d hd L₀ g hγU L₀ w ξ hξ_ref
    refine source_rel_congr_ae' (d L₀).glued.src h1 (Eventually.of_forall fun y => ?_)
    have hid := geom_srcTransport_ref g (hγU L₀) y
    rw [hid]; rfl
  have hmem_src := g.toTrivialization.srcRef.isRealization.rep_mem w ξ hξ_ref
  have hnorm_w : ‖w‖ = c₀.sourceNorm ξ := g.toTrivialization.srcRef.isRealization.norm_rep w ξ hξ_ref
  obtain ⟨hint, hinner_eq⟩ := (d L₀).inner_l2 _ _ ξ ξ ((hL2 L₀).symm ▸ Submodule.mem_top)
    ((hL2 L₀).symm ▸ Submodule.mem_top) hξ_d hξ_d
  rw [hinner_eq]
  -- Bound the nonneg integral via `ENNReal.ofReal` + `lintegral` covering of `periodStrip`
  set f_m : PlaneCoord → ℝ := fun y =>
    F.floerMetric (y 1) (floerPoint (d L₀).glued.stage.map y) (ξ y) (ξ y)
  have hf_nn : ∀ y, 0 ≤ f_m y := fun y => floerMetric_nonneg' F _ _ _
  have hofReal_int : ENNReal.ofReal (∫ y in periodStrip, f_m y) =
      ∫⁻ y in periodStrip, ENNReal.ofReal (f_m y) :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf_nn)
  -- Cover `periodStrip` by `⋃ j, (c₀.patch j).region ∪ endPeriod c₀.cut ∪ (reflectAt false ⁻¹' endPeriod c₀.cut)`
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
      exact (((hG (0, 0) h00).2.aestronglyMeasurable.congr hae.symm).aemeasurable.pow_const 2).ennreal_ofReal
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
            Finset.sum_le_sum fun i _ => lintegral_sq_le_chartSobolevNorm_sq P.isOpen_region (hsob i)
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
            calc ∑ i : Fin P.dim, (chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i)) ^ 2
                ≤ ∑ i : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i) *
                    ∑ l : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y l) :=
                  Finset.sum_le_sum fun i _ => hle_sum i
              _ = (∑ i : Fin P.dim, chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i)) ^ 2 := by
                  rw [← Finset.sum_mul, sq]
    refine h1.trans ((mul_le_mul_left' h2 _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (hCp_pos j).le]
  have htail_int : ∀ b : Bool,
      ∫⁻ y in (reflectAt b) ⁻¹' endPeriod c₀.cut, ENNReal.ofReal (f_m y) ≤
        ENNReal.ofReal (C_t b * (floerTailNorm k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ)) ^ 2) := by
    intro b
    have htail_mem : IsFloerTail k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ) := hmem_src.2.2 b
    have hchg : ∫⁻ y in (reflectAt b) ⁻¹' endPeriod c₀.cut, ENNReal.ofReal (f_m y) =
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
    rw [hchg]
    have hmeas : ∀ i : Fin (c₀.tube b).n,
        AEMeasurable (fun y => ENNReal.ofReal ((F.tubeExpr b (c₀.tube b) ξ y i) ^ 2))
          (volume.restrict (endPeriod c₀.cut)) := fun i => by
      obtain ⟨G, hG, _⟩ := htail_mem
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
          rw [heq, measure_preimage_add_right]
          exact Measure.addHaar_submodule volume S hSne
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
      exact (((hG i (0, 0) h00).2.2.mono_measure hsub_m |>.congr hae.symm).aemeasurable.pow_const 2).ennreal_ofReal
    have h1 : ∫⁻ y in endPeriod c₀.cut, ENNReal.ofReal (f_m (reflectAt b y)) ≤
        ENNReal.ofReal (C_t b) * ∑ i : Fin (c₀.tube b).n,
          ∫⁻ y in endPeriod c₀.cut, ENNReal.ofReal ((F.tubeExpr b (c₀.tube b) ξ y i) ^ 2) := by
      rw [← lintegral_finset_sum' Finset.univ fun i _ => hmeas i,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_endPeriod' c₀.cut) fun y hy => ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (hCt_pos b).le]
      exact ENNReal.ofReal_le_ofReal (hCt_bd b y hy ξ)
    have h2 := lintegral_tail_sq_le_floerTailNorm_sq m₁.stage.small.2.1.le c₀.zero_le_cut htail_mem
    refine h1.trans ((mul_le_mul_left' h2 _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (hCt_pos b).le]
  have hofReal_le : ENNReal.ofReal (∫ y in periodStrip, f_m y) ≤ ENNReal.ofReal (C_tot * ‖w‖ ^ 2) := by
    rw [hofReal_int]
    have ht_true := htail_int true
    have ht_false := htail_int false
    have hsum_le : (∑ j : Fin c₀.m, ∫⁻ y in (c₀.patch j).region, ENNReal.ofReal (f_m y)) +
        (∫⁻ y in endPeriod c₀.cut, ENNReal.ofReal (f_m y)) +
        (∫⁻ y in (reflectAt false) ⁻¹' endPeriod c₀.cut, ENNReal.ofReal (f_m y)) ≤
        ENNReal.ofReal ((∑ j : Fin c₀.m, C_p j * (chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr ξ)) ^ 2) +
          C_t true * (floerTailNorm k δ c₀.cut (F.tubeExpr true (c₀.tube true) ξ)) ^ 2 +
          C_t false * (floerTailNorm k δ c₀.cut (F.tubeExpr false (c₀.tube false) ξ)) ^ 2) := by
      rw [ENNReal.ofReal_add (add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hCp_pos j).le (sq_nonneg _))
          (mul_nonneg (hCt_pos true).le (sq_nonneg _))) (mul_nonneg (hCt_pos false).le (sq_nonneg _)),
        ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => mul_nonneg (hCp_pos j).le (sq_nonneg _))
          (mul_nonneg (hCt_pos true).le (sq_nonneg _)),
        ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (hCp_pos j).le (sq_nonneg _))]
      exact add_le_add (add_le_add (Finset.sum_le_sum fun j _ => hpatch_int j) ht_true) ht_false
    refine (hlint_le.trans hsum_le).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hnorm_w]
    unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
    set S_p : ℝ := ∑ j : Fin c₀.m, chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr ξ)
    set T_t : ℝ := floerTailNorm k δ c₀.cut (F.tubeExpr true (c₀.tube true) ξ)
    set T_f : ℝ := floerTailNorm k δ c₀.cut (F.tubeExpr false (c₀.tube false) ξ)
    have hSp_nn : 0 ≤ S_p := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
    have hTt_nn : 0 ≤ T_t := ENNReal.toReal_nonneg
    have hTf_nn : 0 ≤ T_f := ENNReal.toReal_nonneg
    have htot_eq : S_p + ∑ b : Bool, floerTailNorm k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ) = S_p + T_t + T_f := by
      simp only [Fintype.sum_bool, T_t, T_f]; ring
    change _ ≤ C_tot * (S_p + ∑ b : Bool, floerTailNorm k δ c₀.cut (F.tubeExpr b (c₀.tube b) ξ)) ^ 2
    rw [htot_eq]
    have hp_le : ∀ j : Fin c₀.m,
        chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr ξ) ≤ S_p + T_t + T_f := fun j =>
      (Finset.single_le_sum (f := fun l : Fin c₀.m => chartSobolevNormVec (c₀.patch l).region k 2 ((c₀.patch l).expr ξ))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans (by linarith)
    have hp_sq : ∑ j : Fin c₀.m, C_p j * (chartSobolevNormVec (c₀.patch j).region k 2 ((c₀.patch j).expr ξ)) ^ 2 ≤
        (∑ j : Fin c₀.m, C_p j) * (S_p + T_t + T_f) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (hp_le j) 2) (hCp_pos j).le
    have ht_sq : C_t true * T_t ^ 2 ≤ C_t true * (S_p + T_t + T_f) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTt_nn (by linarith) 2) (hCt_pos true).le
    have hf_sq : C_t false * T_f ^ 2 ≤ C_t false * (S_p + T_t + T_f) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTf_nn (by linarith) 2) (hCt_pos false).le
    dsimp [C_tot]
    nlinarith [sq_nonneg (S_p + T_t + T_f)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCtot_pos.le (sq_nonneg ‖w‖))).1 hofReal_le

end MetricContinuity

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

end
