import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Band
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.EndpointL2Stage

/-!
# Metric comparison uniformly in the axial parameter

Based on ChoiceIndep.Tube.Ctrl.Anal.EndpointL2Stage, using the product
of the bounded time interval and the unit sphere. Stationarity gives
the same comparison on both infinite ends.
-/
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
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

private theorem apply_contAt {X V W : Type} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : X → V →L[ℝ] W}
    {g : X → V} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun z => f z (g z)) x := by
  have ha : Continuous (fun u : (V →L[ℝ] W) × V => u.1 u.2) := continuous_fst.clm_apply continuous_snd
  exact ha.continuousAt.comp (f := fun z => (f z, g z)) (x := x) (by
    exact (by simpa only [nhds_prod_eq] using hf.tendsto.prod_mk hg.tendsto : Tendsto (fun z => (f z,g z)) (𝓝 x) (𝓝 (f x,g x))))

private theorem metric_Icc (R : ℝ)
    (F : FloerCylinderInput) (tr : FloerRealTransport F.target)
    (hmet_ex : ∀ (a : F.target.M) {K : Set F.target.E}, IsCompact K →
      K ⊆ (extChartAt F.target.I a).target →
      ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
        ∀ (s : ℝ), ∀ y ∈ K, ∀ v : F.target.E,
          c_lo * ‖v‖ ^ 2 ≤ gAt F s a y v v ∧ gAt F s a y v v ≤ c_hi * ‖v‖ ^ 2) :
    ∃ O : Set (F.target.M × F.target.M), IsOpen O ∧ (∀ x : F.target.M, (x, x) ∈ O) ∧
      ∀ (x₀ x₁ : F.target.M), (x₀, x₁) ∈ O → ∀ v : F.target.E, ∀ s ∈ Icc (-R) R,
        (1 / 2 : ℝ) * F.floerMetric s x₀ v v ≤ F.floerMetric s x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ v) ∧
        F.floerMetric s x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ v) ≤ (3 / 2 : ℝ) * F.floerMetric s x₀ v v := by
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  haveI := F.target.σ.manifold
  haveI := F.target.compact
  haveI := F.target.hausdorff
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  have hloc : ∀ a : F.target.M, ∃ U_a : Set F.target.M, IsOpen U_a ∧ a ∈ U_a ∧
      ∀ x₀ ∈ U_a, ∀ x₁ ∈ U_a, ∀ v : F.target.E, ∀ s ∈ Icc (-R) R,
        |F.floerMetric s x₁ (tr.map x₀ x₁ v) (tr.map x₀ x₁ v) - F.floerMetric s x₀ v v| ≤
          (1 / 2 : ℝ) * F.floerMetric s x₀ v v := by
    intro a
    by_cases hE_triv : Subsingleton F.target.E
    · refine ⟨Set.univ, isOpen_univ, mem_univ a, fun x₀ _ x₁ _ v s _ => ?_⟩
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

      let S := Icc (-R) R ×ˢ Metric.sphere (0 : F.target.E) 1
      have hS : IsCompact S := isCompact_Icc.prod (isCompact_sphere _ _)
      let y := extChartAt F.target.I a a
      let E_fun : (F.target.E × F.target.E) × (ℝ × F.target.E) → ℝ := fun z =>
        |g_c (z.2.1,z.1.2) (P_chart z.1 z.2.2) (P_chart z.1 z.2.2) -
          g_c (z.2.1,z.1.1) z.2.2 z.2.2|
      have hPid : P_chart (y,y) = ContinuousLinearMap.id ℝ F.target.E := by
        dsimp only [P_chart,y]
        rw [(extChartAt F.target.I a).left_inv (mem_extChartAt_source a),tr.map_diag,ContinuousLinearMap.id_comp]
        exact toCoords_comp_fromCoords a a (mem_extChartAt_source a)
      have hev : ∀ᶠ z in 𝓝 (y,y), ∀ w ∈ S, E_fun (z,w) < c_lo/2 := by
        refine hS.eventually_forall_of_forall_eventually ?_
        intro w _
        have hp := hP_cont.continuousAt ((hW_int_open.prod hW_int_open).mem_nhds
          (show (y,y) ∈ W_int ×ˢ W_int from ⟨ha_int,ha_int⟩))
        have hg := hgc_cont.continuousAt ((isOpen_univ.prod (isOpen_extChartAt_target a)).mem_nhds
          (show (w.1,y) ∈ univ ×ˢ (extChartAt F.target.I a).target from ⟨mem_univ _,ha_int.2⟩))
        have hc : ContinuousAt E_fun ((y,y),w) := by
          have hg₁ := hg.comp (f := fun z : (F.target.E × F.target.E) × (ℝ × F.target.E) => (z.2.1,z.1.1))
            (x := ((y,y),w)) ((continuous_fst.comp continuous_snd).prod_mk (continuous_fst.comp continuous_fst)).continuousAt
          have hg₂ := hg.comp (f := fun z : (F.target.E × F.target.E) × (ℝ × F.target.E) => (z.2.1,z.1.2))
            (x := ((y,y),w)) ((continuous_fst.comp continuous_snd).prod_mk (continuous_snd.comp continuous_fst)).continuousAt
          have hv : ContinuousAt (fun z : (F.target.E × F.target.E) × (ℝ × F.target.E) => z.2.2)
              ((y,y),w) := (continuous_snd.comp continuous_snd).continuousAt
          have hu := apply_contAt (hp.comp (f := Prod.fst) (x := ((y,y),w)) continuousAt_fst) hv
          exact ((apply_contAt (apply_contAt hg₂ hu) hu).sub (apply_contAt (apply_contAt hg₁ hv) hv)).abs
        refine hc.eventually (p := fun x => x < c_lo/2) (gt_mem_nhds ?_)
        dsimp only [E_fun]
        rw [hPid,ContinuousLinearMap.id_apply,sub_self,abs_zero]
        exact half_pos hc_lo
      obtain ⟨ρ,hρ,hρ_bd⟩ := Metric.eventually_nhds_iff.mp hev
      let r_a : ℝ := min (r₀/2) ρ
      have hr_a : 0 < r_a := lt_min (half_pos hr₀) hρ
      let U_a : Set F.target.M :=
        (extChartAt F.target.I a).source ∩ (extChartAt F.target.I a) ⁻¹' Metric.ball (extChartAt F.target.I a a) r_a
      have hUa_open : IsOpen U_a :=
        (continuousOn_extChartAt (I := F.target.I) (x := a)).isOpen_inter_preimage
          (isOpen_extChartAt_source a) isOpen_ball
      have ha_Ua : a ∈ U_a := ⟨mem_extChartAt_source a, Metric.mem_ball_self hr_a⟩
      refine ⟨U_a, hUa_open, ha_Ua, fun x₀ hx₀ x₁ hx₁ v s hs => ?_⟩
      by_cases hv0 : v = 0
      · subst hv0; simp [FloerCylinderInput.floerMetric]
      · let y₀ : F.target.E := extChartAt F.target.I a x₀
        let y₁ : F.target.E := extChartAt F.target.I a x₁
        have hy₀K : y₀ ∈ K_e := Metric.mem_closedBall.2 ((Metric.mem_ball.1 hx₀.2).le.trans (min_le_left _ _))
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

        have hd : dist (y₀,y₁) (y,y) < ρ := by
          rw [Prod.dist_eq]
          exact max_lt ((mem_ball.mp hx₀.2).trans_le (min_le_right _ _))
            ((mem_ball.mp hx₁.2).trans_le (min_le_right _ _))
        have hE_lt := hρ_bd hd (s,u₁) ⟨hs,hu₁_sph⟩
        have hge : c_lo * ‖u₁‖ ^ 2 ≤ g_c (s,y₀) u₁ u₁ := (hmet_bd s y₀ hy₀K u₁).1
        have hnu1 : ‖u₁‖ = 1 := by simpa [Metric.mem_sphere,dist_zero_right] using hu₁_sph
        rw [hnu1,one_pow,mul_one] at hge
        have hunit_bd : |g_c (s,y₁) (P_chart (y₀,y₁) u₁) (P_chart (y₀,y₁) u₁) - g_c (s,y₀) u₁ u₁| ≤
            (1/2 : ℝ) * g_c (s,y₀) u₁ u₁ := hE_lt.le.trans (by linarith)
        have hP_app : P_chart (y₀, y₁) u = F.target.toCoords a x₁ (tr.map x₀ x₁ v) := by
          dsimp only [P_chart, y₀, y₁, u]
          rw [(extChartAt F.target.I a).left_inv hx₀.1, (extChartAt F.target.I a).left_inv hx₁.1]
          simp only [ContinuousLinearMap.comp_apply]
          congr 2
          exact DFunLike.congr_fun (fromCoords_comp_toCoords a x₀ hx₀.1) v
        rw [floerMetric_eq_gAt F s a x₁ hx₁.1, floerMetric_eq_gAt F s a x₀ hx₀.1]
        change |g_c (s, y₁) (F.target.toCoords a x₁ (tr.map x₀ x₁ v)) (F.target.toCoords a x₁ (tr.map x₀ x₁ v)) -
            g_c (s, y₀) u u| ≤ (1 / 2 : ℝ) * g_c (s, y₀) u u
        rw [← hP_app]
        have hu_eq : u = ‖u‖ • u₁ := by
          simp [u₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu0)]
        have hsc1 : g_c (s, y₁) (P_chart (y₀, y₁) u) (P_chart (y₀, y₁) u) =
            ‖u‖ ^ 2 * g_c (s, y₁) (P_chart (y₀, y₁) u₁) (P_chart (y₀, y₁) u₁) := by
          conv_lhs => rw [hu_eq]
          simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
        have hsc0 : g_c (s, y₀) u u = ‖u‖ ^ 2 * g_c (s, y₀) u₁ u₁ := by
          conv_lhs => rw [hu_eq]
          simp only [_root_.map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
        rw [hsc1, hsc0, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖u‖)]
        nlinarith [sq_nonneg ‖u‖]
  choose U_a hUa_open ha_Ua hUa_bd using hloc
  obtain ⟨s_fin, hs_fin⟩ := isCompact_univ.elim_finite_subcover U_a hUa_open
    (fun x _ => Set.mem_iUnion.2 ⟨x, ha_Ua x⟩)
  let O : Set (F.target.M × F.target.M) := ⋃ a ∈ s_fin, U_a a ×ˢ U_a a
  refine ⟨O, isOpen_biUnion fun a _ => (hUa_open a).prod (hUa_open a), fun x => ?_, fun x₀ x₁ hx v s hs => ?_⟩
  · obtain ⟨a, ha_s, hxa⟩ := Set.mem_iUnion₂.1 (hs_fin (mem_univ x))
    exact Set.mem_iUnion₂.2 ⟨a, ha_s, hxa, hxa⟩
  · obtain ⟨a, _, hx₀, hx₁⟩ := Set.mem_iUnion₂.1 hx
    have hbd := hUa_bd a x₀ hx₀ x₁ hx₁ v s hs
    have habs := abs_le.1 hbd
    exact ⟨by linarith, by linarith⟩


variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}

theorem metric_band (a : FloerStage T p q k δ R) (P : FloerRealTransport T) :
    ∃ B : Band T, ∀ x y, (x,y) ∈ B.dom → ∀ s : ℝ, ∀ v : T.E,
      let F := a.includeData.1.raw
      1/2 * F.floerMetric s x v v ≤ F.floerMetric s y (P.map x y v) (P.map x y v) ∧
      F.floerMetric s y (P.map x y v) (P.map x y v) ≤ 3/2 * F.floerMetric s x v v := by
  obtain ⟨O,hO,hd,h⟩ := metric_Icc R a.includeData.1.raw P
    (fun b _ hKc hKs => exists_chart_metric_bounds a b hKc hKs)
  refine ⟨⟨O,hO,hd⟩,fun x y hy s v => ?_⟩
  have hR : -(R : ℝ) ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have hm : ∃ t ∈ Icc (-(R : ℝ)) R, a.path.J t = a.path.J s := by
    by_cases hp : (R : ℝ) ≤ s
    · exact ⟨_,⟨hR,le_rfl⟩,(a.right _ le_rfl).2.trans (a.right _ hp).2.symm⟩
    by_cases hn : s ≤ -(R : ℝ)
    · exact ⟨_,⟨le_rfl,hR⟩,(a.left _ le_rfl).2.trans (a.left _ hn).2.symm⟩
    exact ⟨s,⟨(not_le.mp hn).le,(not_le.mp hp).le⟩,rfl⟩
  obtain ⟨t,ht,hj⟩ := hm
  have he : ∀ z : T.M, ∀ u : T.E, a.includeData.1.raw.floerMetric s z u u =
      a.includeData.1.raw.floerMetric t z u u := by
    intro z u
    change T.σ.omega z u ((a.path.J s).endo z u) = T.σ.omega z u ((a.path.J t).endo z u)
    rw [hj]
  dsimp only
  rw [he,he]
  exact h x y hy v t ht
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
