import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.NeckClose

/-! Global graph Hausdorff convergence and marked-point convergence for
`AtlasFamilyDecode.Converge`. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
open AN EL DM

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

section GraphConverge

variable {I : Context} {g : G I} {w : W g}

/-- Full forward and backward `δ`-closeness between the graph of `w.tuple p ξ` and the central
graph `g.u 0` on `C 0`. -/
theorem graph_close (hg : g.Good) (hw : w.Good) {δ : ℝ} (hδ : 0 < δ) :
    letI := g.D.S.input.graphMetric.metric
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      (∀ q : g.D.C p, ∃ q₀ : g.D.C 0,
        dist (q.val, (w.tuple p ξ).map q) (q₀.val, g.u 0 q₀) < δ) ∧
      (∀ q₀ : g.D.C 0, ∃ q : g.D.C p,
        dist (q.val, (w.tuple p ξ).map q) (q₀.val, g.u 0 q₀) < δ) := by
  let mTX : MetricSpace (g.D.S.P.T × I.X) := g.D.S.input.graphMetric.metric
  letI : MetricSpace (g.D.S.P.T × I.X) := mTX
  obtain ⟨r₁, hr₁, hCore⟩ := core_close hg hw hδ
  obtain ⟨r₂, hr₂, hNode⟩ := node_close hg hw hδ
  obtain ⟨r₃, hr₃, hNeck⟩ := neck_close hg hw hδ
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  filter_upwards [hCore, hNode, hNeck, (isOpen_Omega hg).mem_nhds (zero_mem_Omega hg)] with
    p hpCore hpNode hpNeck hpΩ ξ hξ
  have hξ1 : ‖ξ‖ ≤ r₁ := hξ.trans (min_le_left _ _)
  have hξ2 : ‖ξ‖ ≤ r₂ := hξ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξ3 : ‖ξ‖ ≤ r₃ := hξ.trans ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · intro q
    by_cases hmid : q ∈ g.c.middle p (Real.exp (-1 / 4))
    · obtain ⟨j, z, hz, rfl⟩ := hmid
      by_cases hz0 : z = 0
      · subst hz0
        have ha : p.1 j = 0 := by simpa [ann] using hz.1.symm
        exact ⟨g.c.pair 0 j 0, hpNode ξ hξ2 j ha⟩
      · obtain ⟨b, y, hy_val, hy_wide, rfl⟩ := ann_mem_box hz hz0
        have hend : g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
          ((hg.2.2.1.2 p hpΩ).2.2 j |>.2.2.2 b).2 y hy_wide |>.1
        rw [← hend]
        exact (hpNeck ξ hξ3).1 j b y hy_val
    · have hdisk : q ∈ g.c.disks p 1 := (hg.2.1.2 p hpΩ).2.1 hmid
      obtain ⟨i, z, hz, rfl⟩ := hdisk
      exact ⟨g.c.pos 0 i z, hpCore ξ hξ1 i z hz⟩
  · intro q₀
    by_cases hmid : q₀ ∈ g.c.middle 0 (Real.exp (-1 / 4))
    · obtain ⟨j, z, hz, rfl⟩ := hmid
      exact (hpNeck ξ hξ3).2 j z hz
    · have hdisk : q₀ ∈ g.c.disks 0 1 := (hg.2.1.2 0 (zero_mem_Omega hg)).2.1 hmid
      obtain ⟨i, z, hz, rfl⟩ := hdisk
      exact ⟨g.c.pos p i z, hpCore ξ hξ1 i z hz⟩

/-- Hausdorff-topology convergence of `(w.tuple p ξ).graph` to `g.D.S.center.graph`. -/
theorem graph_nhds (hg : g.Good) (hw : w.Good)
    {U : Set (Set (g.D.S.P.T × I.X))}
    (hU : U ∈ @nhds _ g.D.S.input.graphMetric.hausdorffTopology g.D.S.center.graph) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      (w.tuple p ξ).graph ∈ U := by
  let gm := g.D.S.input.graphMetric
  let mTX : MetricSpace (g.D.S.P.T × I.X) := gm.metric
  letI : MetricSpace (g.D.S.P.T × I.X) := mTX
  obtain ⟨ε, hε, hball⟩ := @EMetric.mem_nhds_iff (Set (g.D.S.P.T × I.X)) gm.setPseudoEMetric
    g.D.S.center.graph U |>.1 hU
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
    by_cases htop : ε = ⊤
    · refine ⟨1, zero_lt_one, ?_⟩
      rw [htop]
      exact ENNReal.ofReal_lt_top
    · have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨ε.toReal / 2, half_pos hr, ?_⟩
      calc ENNReal.ofReal (ε.toReal / 2)
          < ENNReal.ofReal ε.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hr).2 (half_lt_self hr)
        _ = ε := ENNReal.ofReal_toReal htop
  obtain ⟨r, hr, hG⟩ := graph_close hg hw hδ_pos
  refine ⟨r, hr, ?_⟩
  filter_upwards [hG] with p hpG ξ hξ
  apply hball
  change gm.hausdorffEdist (w.tuple p ξ).graph g.D.S.center.graph < ε
  change EMetric.hausdorffEdist (w.tuple p ξ).graph g.D.S.center.graph < ε
  refine lt_of_le_of_lt (EMetric.hausdorffEdist_le_of_infEdist ?_ ?_) hδ_lt
  · intro x hx
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨q₀, hq₀⟩ := (hpG ξ hξ).1 q
    have hmem : (q₀.val, g.u 0 q₀) ∈ g.D.S.center.graph := by
      rw [center_graph_eq hg]
      exact ⟨q₀, rfl⟩
    calc EMetric.infEdist (q.val, (w.tuple p ξ).map q) g.D.S.center.graph
        ≤ edist (q.val, (w.tuple p ξ).map q) (q₀.val, g.u 0 q₀) :=
          EMetric.infEdist_le_edist_of_mem hmem
      _ = ENNReal.ofReal (dist (q.val, (w.tuple p ξ).map q) (q₀.val, g.u 0 q₀)) :=
          edist_dist _ _
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hq₀.le
  · intro y hy
    rw [center_graph_eq hg] at hy
    obtain ⟨q₀, rfl⟩ := hy
    obtain ⟨q, hq⟩ := (hpG ξ hξ).2 q₀
    have hmem : (q.val, (w.tuple p ξ).map q) ∈ (w.tuple p ξ).graph := ⟨q, rfl⟩
    calc EMetric.infEdist (q₀.val, g.u 0 q₀) (w.tuple p ξ).graph
        ≤ edist (q₀.val, g.u 0 q₀) (q.val, (w.tuple p ξ).map q) :=
          EMetric.infEdist_le_edist_of_mem hmem
      _ = ENNReal.ofReal (dist (q₀.val, g.u 0 q₀) (q.val, (w.tuple p ξ).map q)) :=
          edist_dist _ _
      _ = ENNReal.ofReal (dist (q.val, (w.tuple p ξ).map q) (q₀.val, g.u 0 q₀)) := by
          rw [dist_comm]
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hq.le

/-- Separation of a compact set `K` and a disjoint closed set `F` in a metric space. -/
private theorem compact_closed_dist_pos {α : Type*} [MetricSpace α]
    {K F : Set α} (hK : IsCompact K) (hF : IsClosed F) (hdisj : Disjoint K F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ F, ∀ b ∈ K, δ ≤ dist a b := by
  have hloc : ∀ b : α, ∃ r : ℝ, 0 < r ∧ (b ∈ K → Metric.ball b (2 * r) ⊆ Fᶜ) := by
    intro b
    by_cases hb : b ∈ K
    · have hbF : b ∈ Fᶜ := Set.disjoint_left.1 hdisj hb
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hF.isOpen_compl b hbF
      exact ⟨r / 2, half_pos hr, fun _ => by convert hsub using 2; ring⟩
    · exact ⟨1, zero_lt_one, fun h => (hb h).elim⟩
  choose r hr_pos hr_sub using hloc
  have hcov : K ⊆ ⋃ b ∈ K, Metric.ball b (r b) :=
    fun b hb => Set.mem_biUnion hb (Metric.mem_ball_self (hr_pos b))
  obtain ⟨S, hSK, hSfin, hScov⟩ := hK.elim_finite_subcover_image
    (fun b _ => Metric.isOpen_ball) hcov
  let Ss := hSfin.toFinset
  by_cases hSe : Ss.Nonempty
  · let δ := Ss.inf' hSe r
    have hδ : 0 < δ := (Finset.lt_inf'_iff hSe).2 (fun b _ => hr_pos b)
    refine ⟨δ, hδ, fun a ha b hb => ?_⟩
    have hb_mem := hScov hb
    simp only [Set.mem_iUnion] at hb_mem
    obtain ⟨b₁, hb₁S, hbb₁⟩ := hb_mem
    have hb₁Ss : b₁ ∈ Ss := hSfin.mem_toFinset.2 hb₁S
    have hδ_le : δ ≤ r b₁ := Finset.inf'_le _ hb₁Ss
    have hab₁ : 2 * r b₁ ≤ dist a b₁ := by
      by_contra hlt
      push_neg at hlt
      exact hr_sub b₁ (hSK hb₁S) hlt ha
    have htri := dist_triangle a b b₁
    have hbb₁' : dist b b₁ < r b₁ := hbb₁
    linarith
  · refine ⟨1, zero_lt_one, fun _ _ b hb => ?_⟩
    have hb_mem := hScov hb
    simp only [Set.mem_iUnion] at hb_mem
    obtain ⟨b₁, hb₁S, _⟩ := hb_mem
    exact (hSe ⟨b₁, hSfin.mem_toFinset.2 hb₁S⟩).elim

/-- Convergence of the marked points `w.pts p ξ` to `g.D.S.center.pts`. -/
theorem pts_nhds (hg : g.Good) (hw : w.Good)
    {U : Set (Fin I.r → g.D.S.P.T)}
    (hU : U ∈ 𝓝 (fun i => (g.D.S.center.pts i).val)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      ξ ∈ w.dom p → (w.f p).F ξ = 0 → (fun i => (w.pts p ξ i).val) ∈ U := by
  let gm := g.D.S.input.graphMetric
  let mTX : MetricSpace (g.D.S.P.T × I.X) := gm.metric
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨_, t, ht, hsub⟩ := hU
  have hsingle : ∀ i : Fin I.r, ∃ r : ℝ, 0 < r ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
        ξ ∈ w.dom p → (w.f p).F ξ = 0 → (w.pts p ξ i).val ∈ t i := by
    intro i
    let p₀ : g.D.S.P.T × I.X :=
      ((g.D.S.center.pts i).val, g.D.S.center.map (g.D.S.center.pts i))
    have hprod_nhds : t i ×ˢ (Set.univ : Set I.X) ∈
        @nhds _ mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace p₀ := by
      rw [gm.compatible, nhds_prod_eq]
      exact Filter.prod_mem_prod (ht i) Filter.univ_mem
    obtain ⟨ε, hε, hball⟩ := @Metric.mem_nhds_iff _ mTX.toPseudoMetricSpace p₀ _ |>.1 hprod_nhds
    let ε₁ := ε / 2
    have hε₁ : 0 < ε₁ := half_pos hε
    let K' : Set (g.D.S.P.T × I.X) :=
      g.D.S.center.graph ∩ (@Metric.ball _ mTX.toPseudoMetricSpace p₀ ε₁)ᶜ
    let F_i : Set (g.D.S.P.T × I.X) :=
      closure (g.branch i) ×ˢ (g.D.S.input.Dpt i).carrier
    have hK'_comp : @IsCompact _ mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace K' := by
      have hG0 : @IsCompact _ mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          g.D.S.center.graph := by
        rw [gm.compatible]
        exact isCompact_center_graph hg
      exact @IsCompact.inter_right _ mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _
        hG0 (@IsOpen.isClosed_compl _ mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
          (@Metric.isOpen_ball _ mTX.toPseudoMetricSpace p₀ ε₁))
    have hF_closed : @IsClosed _ mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace F_i := by
      rw [gm.compatible]
      have hD_closed : IsClosed (g.D.S.input.Dpt i).carrier := by
        letI := I.M.hausdorff
        exact (FinFam I.data I.B (g.D.S.index.symm i).1).D.compact.isClosed
      exact isClosed_closure.prod hD_closed
    have hdisj : Disjoint K' F_i := by
      rw [Set.disjoint_left]
      intro a haK haF
      obtain ⟨q, rfl⟩ := haK.1
      have hq : q = g.D.S.center.pts i := hg.2.2.2.2.2.1 i |>.2.2 q haF.1 haF.2
      apply haK.2
      rw [hq]
      exact @Metric.mem_ball_self _ mTX.toPseudoMetricSpace p₀ ε₁ hε₁
    obtain ⟨δ₁, hδ₁, hsep⟩ := @compact_closed_dist_pos _ mTX K' F_i hK'_comp hF_closed hdisj
    let δ := min ε₁ δ₁
    have hδ : 0 < δ := lt_min hε₁ hδ₁
    obtain ⟨r, hr, hG⟩ := graph_close hg hw hδ
    refine ⟨r, hr, ?_⟩
    filter_upwards [hG, hw.2.2.2.2.2] with p hpG hpAll ξ hξ hdom _
    have hres := hpAll.2.1.1 ξ hdom
    obtain ⟨_, hpts_info, _⟩ := hres
    have hmem_branch : (w.pts p ξ i).val ∈ g.branch i := (hpts_info i).1
    have hmem_Dpt : (w.tuple p ξ).map (w.pts p ξ i) ∈ (g.D.S.input.Dpt i).carrier :=
      (hpts_info i).2.1.1
    let a : g.D.S.P.T × I.X := ((w.pts p ξ i).val, (w.tuple p ξ).map (w.pts p ξ i))
    have haF : a ∈ F_i := ⟨subset_closure hmem_branch, hmem_Dpt⟩
    obtain ⟨q₀, hq₀⟩ := (hpG ξ hξ).1 (w.pts p ξ i)
    let b : g.D.S.P.T × I.X := (q₀.val, g.u 0 q₀)
    have hbG : b ∈ g.D.S.center.graph := by
      rw [center_graph_eq hg]
      exact ⟨q₀, rfl⟩
    have hb_ball : @dist _ mTX.toDist b p₀ < ε₁ := by
      by_contra hge
      have hbK : b ∈ K' := ⟨hbG, hge⟩
      have h1 : δ₁ ≤ @dist _ mTX.toDist a b := hsep a haF b hbK
      have h2 : @dist _ mTX.toDist a b < δ := hq₀
      linarith [min_le_right ε₁ δ₁]
    have ha_ball : @dist _ mTX.toDist a p₀ < ε := by
      letI : MetricSpace (g.D.S.P.T × I.X) := mTX
      have htri := dist_triangle a b p₀
      have h1 : dist a b < ε₁ := lt_of_lt_of_le hq₀ (min_le_left ε₁ δ₁)
      have hhalf : ε₁ + ε₁ = ε := add_halves ε
      linarith
    exact (hball ha_ball).1
  choose ri hri_pos hri_ev using hsingle
  by_cases hne : Nonempty (Fin I.r)
  · have hFne : (Finset.univ : Finset (Fin I.r)).Nonempty := Finset.univ_nonempty
    let rmin := Finset.univ.inf' hFne ri
    have hrmin : 0 < rmin := (Finset.lt_inf'_iff hFne).2 (fun i _ => hri_pos i)
    refine ⟨rmin, hrmin, ?_⟩
    filter_upwards [Filter.eventually_all.2 hri_ev] with p hpAll ξ hξ hdom hF
    apply hsub
    intro i _
    exact hpAll i ξ (hξ.trans (Finset.inf'_le _ (Finset.mem_univ i))) hdom hF
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun p ξ _ _ _ => hsub fun i _ => (hne ⟨i⟩).elim⟩

end GraphConverge

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
