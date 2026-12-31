import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.NeckAux

/-! Deep-neck and bounded-cylinder uniform closeness lemmas for `AtlasFamilyDecode.Converge`. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
open AN EL DM

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

section NeckParts

variable {I : Context} {g : G I} {w : W g}

/-- Recovering `w.fld p ξ (endPt p j b y)` from `g.neckField` via parallel transport. -/
theorem fld_endPt_eq_pt (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (ξ : (w.f p).X)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : valid (p.1 j) (y 1)) :
    w.fld p ξ (g.c.endPt p j b y) =
      g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y))
        ((g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y)) := by
  have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy
  have htgt : (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j b (y 1, y 0)⟩ hpre.2.1).1
    rwa [← hpre.1] at h1
  have htgt' : (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).1
  simp only [G.neckField, G.anchored, LinearEquiv.symm_apply_apply]
  exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt').2.2.2 _).1.symm

/-- Region III (deep neck) closeness for a single node `j`. -/
theorem neck_deep_close (hg : g.Good) {δ : ℝ} (hδ : 0 < δ) (j : Fin g.D.N) :
    letI := g.D.S.input.graphMetric.metric
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ g.D.Ω, ‖p‖ < η →
      ∀ z ∈ ann (p.1 j) 2, ‖z‖ < η →
      ∀ u : I.V, ‖u‖ < η → ∀ v : I.R, ‖v‖ < η →
        dist ((g.c.pair p j z).val,
          g.tube.exp (g.tube.exp (g.node j) u)
            (g.tube.pt (g.node j) (g.tube.exp (g.node j) u) ((g.nodeFrame j).symm v)))
          ((g.c.pair 0 j 0).val, g.node j) < δ := by
  letI := I.J.ac.manifold
  let mTX : MetricSpace (g.D.S.P.T × I.X) := g.D.S.input.graphMetric.metric
  letI : MetricSpace (g.D.S.P.T × I.X) := mTX
  have hnf : Continuous (g.nodeFrame j).symm :=
    (g.nodeFrame j).symm.toLinearMap.continuous_of_finiteDimensional
  let Ψ : (g.D.P × (ℂ × ℂ)) × (I.V × I.R) → g.D.S.P.T × I.X := fun t =>
    ((g.c.pair t.1.1 j t.1.2).val,
      g.tube.exp (g.tube.exp (g.node j) t.2.1)
        (g.tube.pt (g.node j) (g.tube.exp (g.node j) t.2.1) ((g.nodeFrame j).symm t.2.2)))
  let Uuv : Set (I.V × I.R) :=
    {t | (⟨g.node j, t.1⟩ : I.TX) ∈ g.tube.source ∧
      (⟨g.tube.exp (g.node j) t.1,
        g.tube.pt (g.node j) (g.tube.exp (g.node j) t.1) ((g.nodeFrame j).symm t.2)⟩ : I.TX) ∈ g.tube.source}
  have hopen_Uuv : IsOpen Uuv := by
    have h1 : IsOpen {t : I.V × I.R | (⟨g.node j, t.1⟩ : I.TX) ∈ g.tube.source} :=
      hg.2.2.2.1.1.preimage ((continuous_totalSpaceMk_fiber (g.node j)).comp continuous_fst)
    have hexp : ContinuousOn (fun t : I.V × I.R => g.tube.exp (g.node j) t.1)
        {t | (⟨g.node j, t.1⟩ : I.TX) ∈ g.tube.source} :=
      (continuousOn_tube_exp_fixed hg (g.node j)).comp continuous_fst.continuousOn (fun _ ht => ht)
    have hpt : ContinuousOn (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
        {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
      hg.2.2.2.1.2.2.2.2.1.continuousOn
    have hsec : ContinuousOn (fun t : I.V × I.R =>
        (⟨g.tube.exp (g.node j) t.1,
          g.tube.pt (g.node j) (g.tube.exp (g.node j) t.1) ((g.nodeFrame j).symm t.2)⟩ : I.TX))
        {t | (⟨g.node j, t.1⟩ : I.TX) ∈ g.tube.source} :=
      hpt.comp (((continuous_totalSpaceMk_fiber (g.node j)).comp (hnf.comp continuous_snd)).continuousOn.prod hexp)
        (fun t ht => (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, t.1⟩ ht).1)
    exact hsec.isOpen_inter_preimage h1 hg.2.2.2.1.1
  have h0Uuv : ((0 : I.V), (0 : I.R)) ∈ Uuv := by
    refine ⟨(hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1, ?_⟩
    have hexp0 : g.tube.exp (g.node j) 0 = g.node j := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
    dsimp only
    rw [map_zero, map_zero, hexp0]
    exact (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1
  obtain ⟨ρ₁, hρ₁, hball_uv⟩ := Metric.isOpen_iff.1 hopen_Uuv (0, 0) h0Uuv
  let S : Set ((g.D.P × (ℂ × ℂ)) × (I.V × I.R)) :=
    {t | (t.1.1 ∈ g.D.Ω ∧ t.1.2 ∈ ann (t.1.1.1 j) 2) ∧ t.2 ∈ Uuv}
  have hΨ_cont : @ContinuousOn ((g.D.P × (ℂ × ℂ)) × (I.V × I.R)) (g.D.S.P.T × I.X) _
      mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace Ψ S := by
    rw [g.D.S.input.graphMetric.compatible]
    have h1 : ContinuousOn (fun t : (g.D.P × (ℂ × ℂ)) × (I.V × I.R) => (g.c.pair t.1.1 j t.1.2).val) S :=
      (pair_continuousOn hg j).comp continuous_fst.continuousOn (fun _ ht => ht.1)
    have h2 : ContinuousOn (fun t : (g.D.P × (ℂ × ℂ)) × (I.V × I.R) =>
        g.tube.exp (g.tube.exp (g.node j) t.2.1)
          (g.tube.pt (g.node j) (g.tube.exp (g.node j) t.2.1) ((g.nodeFrame j).symm t.2.2))) S := by
      have hexp : ContinuousOn (fun t : (g.D.P × (ℂ × ℂ)) × (I.V × I.R) =>
          g.tube.exp (g.node j) t.2.1) S :=
        (continuousOn_tube_exp_fixed hg (g.node j)).comp
          (continuous_fst.comp continuous_snd).continuousOn (fun _ ht => ht.2.1)
      exact (continuousOn_tube_exp_pt hg (g.node j)).comp
        (hexp.prod (hnf.comp (continuous_snd.comp continuous_snd)).continuousOn)
        (fun t ht => ⟨(hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, t.2.1⟩ ht.2.1).1, ht.2.2⟩)
    exact h1.prod h2
  have h0S : (((0 : g.D.P), (0 : ℂ × ℂ)), ((0 : I.V), (0 : I.R))) ∈ S :=
    ⟨⟨zero_mem_Omega hg, by simp [ann]⟩, h0Uuv⟩
  obtain ⟨ρ₂, hρ₂, hball_S⟩ :=
    @Metric.continuousWithinAt_iff ((g.D.P × (ℂ × ℂ)) × (I.V × I.R)) (g.D.S.P.T × I.X) _
      mTX.toPseudoMetricSpace _ _ _ |>.1 (hΨ_cont _ h0S) δ hδ
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun p hpΩ hp z hz hzn u hu v hv => ?_⟩
  have huv : (u, v) ∈ Uuv := hball_uv (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt (hu.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _)))
  have hmem : ((p, z), (u, v)) ∈ S := ⟨⟨hpΩ, hz⟩, huv⟩
  have hdist_lt : dist ((p, z), (u, v)) (((0 : g.D.P), (0 : ℂ × ℂ)), ((0 : I.V), (0 : I.R))) < ρ₂ := by
    have h1 : dist (p, z) ((0 : g.D.P), (0 : ℂ × ℂ)) < ρ₂ := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (hp.trans_le (min_le_right _ _)) (hzn.trans_le (min_le_right _ _))
    have h2 : dist (u, v) ((0 : I.V), (0 : I.R)) < ρ₂ := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (hu.trans_le (min_le_right _ _)) (hv.trans_le (min_le_right _ _))
    rw [Prod.dist_eq]
    exact max_lt h1 h2
  have hdist := hball_S hmem hdist_lt
  simpa [Ψ, map_zero, (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1,
    (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.2.2] using hdist

/-- Region I (bounded cylinder `0 ≤ y 1 ≤ R`) closeness for a single node `j`. -/
theorem neck_compact_close (hg : g.Good) {δ R : ℝ} (hδ : 0 < δ) (_hR : 1 < R) (j : Fin g.D.N) :
    letI := g.D.S.input.graphMetric.metric
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ g.D.Ω, ‖p‖ < ρ →
      ∀ (b : Bool) (y : PlaneCoord), 0 ≤ y 1 → y 1 ≤ R →
      ∀ v : I.R, ‖v‖ < ρ →
        dist ((g.c.pair p j (box (p.1 j) b y)).val,
          g.tube.exp (g.u 0 (g.c.pair 0 j (box 0 b y)))
            (g.tube.pt (g.node j) (g.u 0 (g.c.pair 0 j (box 0 b y))) ((g.nodeFrame j).symm v)))
          ((g.c.pair 0 j (box 0 b y)).val, g.u 0 (g.c.pair 0 j (box 0 b y))) < δ := by
  letI := I.J.ac.manifold
  let mTX : MetricSpace (g.D.S.P.T × I.X) := g.D.S.input.graphMetric.metric
  letI : MetricSpace (g.D.S.P.T × I.X) := mTX
  have hnf : Continuous (g.nodeFrame j).symm :=
    (g.nodeFrame j).symm.toLinearMap.continuous_of_finiteDimensional
  let KR : Set (ℂ × ℂ) :=
    {z | (z.2 = 0 ∧ Real.exp (-R) ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1) ∨
         (z.1 = 0 ∧ Real.exp (-R) ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ 1)}
  have hKR_comp : IsCompact KR := by
    have hcl : IsClosed KR := by
      have h1 : IsClosed {z : ℂ × ℂ | z.2 = 0 ∧ Real.exp (-R) ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1} :=
        (isClosed_eq continuous_snd continuous_const).inter
          ((isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
            (isClosed_le (continuous_norm.comp continuous_fst) continuous_const))
      have h2 : IsClosed {z : ℂ × ℂ | z.1 = 0 ∧ Real.exp (-R) ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ 1} :=
        (isClosed_eq continuous_fst continuous_const).inter
          ((isClosed_le continuous_const (continuous_norm.comp continuous_snd)).inter
            (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
      exact h1.union h2
    refine (isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset hcl ?_
    rintro z (⟨h2, _, h1⟩ | ⟨h1, _, h2⟩)
    · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      exact ⟨h1, by simp [h2]⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      exact ⟨by simp [h1], h2⟩
  have hKR_ann : KR ⊆ ann 0 2 := by
    rintro z (⟨h2, _, h1⟩ | ⟨h1, _, h2⟩)
    · exact ⟨by simp [h2], by linarith, by simp [h2]⟩
    · exact ⟨by simp [h1], by simp [h1], by linarith⟩
  have hKR_tgt : ∀ z ∈ KR, (g.node j, g.u 0 (g.c.pair 0 j z)) ∈ g.tube.target := by
    rintro z (⟨h2, hge, hle⟩ | ⟨h1, hge, hle⟩)
    · have hz1 : z.1 ≠ 0 := fun h => by rw [h, norm_zero] at hge; linarith [Real.exp_pos (-R)]
      obtain ⟨y, hy1, hdisc⟩ := disc_eq_of_ne_zero hz1
      have hy0 : 0 ≤ y 1 := by
        rw [hy1, neg_nonneg]
        exact Real.log_nonpos (norm_nonneg _) hle
      have hval : valid 0 (y 1) := ⟨hy0, Or.inl rfl⟩
      have hbox : z = box 0 true y := Prod.ext hdisc.symm (by simp [box, h2])
      have hend : g.c.endPt 0 j true y = g.c.pair 0 j (box 0 true y) :=
        ((hg.2.2.1.2 0 (zero_mem_Omega hg)).2.2 j |>.2.2.2 true).2 y (valid_subset_wide hval) |>.1
      have hpre := ((hg.2.2.2.2.1.2.2 0 (zero_mem_Omega hg)).2.2.2 j).2 true y hval
      rw [hbox, ← hend, hpre.1]
      exact (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat 0 j true (y 1, y 0)⟩ hpre.2.1).1
    · have hz2 : z.2 ≠ 0 := fun h => by rw [h, norm_zero] at hge; linarith [Real.exp_pos (-R)]
      obtain ⟨y, hy1, hdisc⟩ := disc_eq_of_ne_zero hz2
      have hy0 : 0 ≤ y 1 := by
        rw [hy1, neg_nonneg]
        exact Real.log_nonpos (norm_nonneg _) hle
      have hval : valid 0 (y 1) := ⟨hy0, Or.inl rfl⟩
      have hbox : z = box 0 false y := Prod.ext (by simp [box, h1]) hdisc.symm
      have hend : g.c.endPt 0 j false y = g.c.pair 0 j (box 0 false y) :=
        ((hg.2.2.1.2 0 (zero_mem_Omega hg)).2.2 j |>.2.2.2 false).2 y (valid_subset_wide hval) |>.1
      have hpre := ((hg.2.2.2.2.1.2.2 0 (zero_mem_Omega hg)).2.2.2 j).2 false y hval
      rw [hbox, ← hend, hpre.1]
      exact (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat 0 j false (y 1, y 0)⟩ hpre.2.1).1
  have hpair0 : ContinuousOn (fun z : ℂ × ℂ => (g.c.pair 0 j z).val) (ann 0 2) :=
    (pair_continuousOn hg j).comp (continuous_const.prod_mk continuous_id).continuousOn
      (fun z hz => ⟨zero_mem_Omega hg, hz⟩)
  have hu0_pair : ContinuousOn (fun z : ℂ × ℂ => g.u 0 (g.c.pair 0 j z)) (ann 0 2) :=
    (continuous_u0 hg).comp_continuousOn
      (continuousOn_iff_continuous_restrict.2 ((continuousOn_iff_continuous_restrict.1 hpair0).subtype_mk _))
  have hsrc_unif : ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ z₀ ∈ KR, ∀ v : I.R, ‖v‖ < η₁ →
      (⟨g.u 0 (g.c.pair 0 j z₀),
        g.tube.pt (g.node j) (g.u 0 (g.c.pair 0 j z₀)) ((g.nodeFrame j).symm v)⟩ : I.TX) ∈ g.tube.source := by
    let F : I.R × ↥KR → I.TX := fun t =>
      ⟨g.u 0 (g.c.pair 0 j t.2.val),
        g.tube.pt (g.node j) (g.u 0 (g.c.pair 0 j t.2.val)) ((g.nodeFrame j).symm t.1)⟩
    have hF_cont : Continuous F := by
      have hpt : ContinuousOn (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
          {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
        hg.2.2.2.1.2.2.2.2.1.continuousOn
      have huK : Continuous (fun z : ↥KR => g.u 0 (g.c.pair 0 j z.val)) :=
        (hu0_pair.mono hKR_ann).restrict
      exact hpt.comp_continuous
        (((continuous_totalSpaceMk_fiber (g.node j)).comp (hnf.comp continuous_fst)).prod_mk
          (huK.comp continuous_snd))
        (fun t => hKR_tgt t.2.val t.2.property)
    have hopenF : IsOpen (F ⁻¹' g.tube.source) := hg.2.2.2.1.1.preimage hF_cont
    haveI : CompactSpace ↥KR := isCompact_iff_compactSpace.1 hKR_comp
    have hsub : ({(0 : I.R)} : Set I.R) ×ˢ (Set.univ : Set ↥KR) ⊆ F ⁻¹' g.tube.source := by
      rintro ⟨v, z⟩ ⟨hv, _⟩
      dsimp only at hv
      rw [Set.mem_singleton_iff] at hv
      simp only [Set.mem_preimage, F, hv, map_zero]
      exact (hg.2.2.2.1.2.2.2.2.2.1 _).1
    obtain ⟨U, V, hUopen, _, h0U, hVuniv, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hopenF hsub
    obtain ⟨η₁, hη₁, hball⟩ := Metric.isOpen_iff.1 hUopen 0 (h0U rfl)
    refine ⟨η₁, hη₁, fun z₀ hz₀ v hv => ?_⟩
    have hvU : v ∈ U := hball (by simpa [Metric.mem_ball, dist_zero_right] using hv)
    have hzV : (⟨z₀, hz₀⟩ : ↥KR) ∈ V := hVuniv (Set.mem_univ _)
    exact hUV (Set.mk_mem_prod hvU hzV)
  obtain ⟨η₁, hη₁, hsrc⟩ := hsrc_unif
  let Θ : (g.D.P × I.R) × ((ℂ × ℂ) × (ℂ × ℂ)) → g.D.S.P.T × I.X := fun t =>
    ((g.c.pair t.1.1 j t.2.1).val,
      g.tube.exp (g.u 0 (g.c.pair 0 j t.2.2))
        (g.tube.pt (g.node j) (g.u 0 (g.c.pair 0 j t.2.2)) ((g.nodeFrame j).symm t.1.2)))
  let S : Set ((g.D.P × I.R) × ((ℂ × ℂ) × (ℂ × ℂ))) :=
    {t | t.1.1 ∈ g.D.Ω ∧ t.2.1 ∈ ann (t.1.1.1 j) 2 ∧ t.2.2 ∈ ann 0 2 ∧
      (g.node j, g.u 0 (g.c.pair 0 j t.2.2)) ∈ g.tube.target ∧
      (⟨g.u 0 (g.c.pair 0 j t.2.2),
        g.tube.pt (g.node j) (g.u 0 (g.c.pair 0 j t.2.2)) ((g.nodeFrame j).symm t.1.2)⟩ : I.TX) ∈ g.tube.source}
  have hΘ_cont : @ContinuousOn ((g.D.P × I.R) × ((ℂ × ℂ) × (ℂ × ℂ))) (g.D.S.P.T × I.X) _
      mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace Θ S := by
    rw [g.D.S.input.graphMetric.compatible]
    have h1 : ContinuousOn (fun t : (g.D.P × I.R) × ((ℂ × ℂ) × (ℂ × ℂ)) => (g.c.pair t.1.1 j t.2.1).val) S :=
      (pair_continuousOn hg j).comp
        ((continuous_fst.comp continuous_fst).prod_mk (continuous_fst.comp continuous_snd)).continuousOn
        (fun _ ht => ⟨ht.1, ht.2.1⟩)
    have h2 : ContinuousOn (fun t : (g.D.P × I.R) × ((ℂ × ℂ) × (ℂ × ℂ)) =>
        g.tube.exp (g.u 0 (g.c.pair 0 j t.2.2))
          (g.tube.pt (g.node j) (g.u 0 (g.c.pair 0 j t.2.2)) ((g.nodeFrame j).symm t.1.2))) S :=
      (continuousOn_tube_exp_pt hg (g.node j)).comp
        ((hu0_pair.comp (continuous_snd.comp continuous_snd).continuousOn (fun _ ht => ht.2.2.1)).prod
          (hnf.comp (continuous_snd.comp continuous_fst)).continuousOn)
        (fun _ ht => ⟨ht.2.2.2.1, ht.2.2.2.2⟩)
    exact h1.prod h2
  let Kdiag : Set ((ℂ × ℂ) × (ℂ × ℂ)) := (fun z => (z, z)) '' KR
  have hKdiag : IsCompact Kdiag := hKR_comp.image (continuous_id.prod_mk continuous_id)
  have hsub_diag : ∀ w ∈ Kdiag, (((0 : g.D.P), (0 : I.R)), w) ∈ S := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨zero_mem_Omega hg, hKR_ann hz, hKR_ann hz, hKR_tgt z hz, ?_⟩
    simp only [map_zero]
    exact (hg.2.2.2.1.2.2.2.2.2.1 _).1
  obtain ⟨ρ₀, hρ₀, hU⟩ := @compact_slice_uniform (g.D.P × I.R) ((ℂ × ℂ) × (ℂ × ℂ)) (g.D.S.P.T × I.X)
    _ _ mTX.toPseudoMetricSpace S Θ hΘ_cont (0, 0) Kdiag hKdiag hsub_diag δ hδ
  let ρ := min (min ρ₀ η₁) (min ρ₀ 1 * Real.exp (-R))
  have hρ : 0 < ρ := lt_min (lt_min hρ₀ hη₁) (mul_pos (lt_min hρ₀ zero_lt_one) (Real.exp_pos _))
  refine ⟨ρ, hρ, fun p hpΩ hp b y hy0 hyR v hv => ?_⟩
  have hbox0_KR : box 0 b y ∈ KR := by
    have hnd_le : ‖disc y‖ ≤ 1 := by rw [norm_disc]; exact Real.exp_le_one_iff.2 (by linarith)
    have hnd_ge : Real.exp (-R) ≤ ‖disc y‖ := by rw [norm_disc]; exact Real.exp_le_exp.2 (by linarith)
    cases b
    · exact Or.inr ⟨by simp [box], hnd_ge, hnd_le⟩
    · exact Or.inl ⟨by simp [box], hnd_ge, hnd_le⟩
  have hpa_le : ‖p.1 j‖ ≤ ‖p‖ := by
    have h1 : ‖p.1 j‖ ≤ ‖p.1‖ := norm_le_pi_norm p.1 j
    exact h1.trans (le_max_left _ _)
  have hdiv_lt : ‖p.1 j / disc y‖ < min ρ₀ 1 := by
    rw [norm_div, norm_disc, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    have hexp_le : Real.exp (y 1) ≤ Real.exp R := Real.exp_le_exp.2 hyR
    have hp_lt : ‖p.1 j‖ < min ρ₀ 1 * Real.exp (-R) :=
      lt_of_le_of_lt hpa_le (hp.trans_le (min_le_right _ _))
    calc ‖p.1 j‖ * Real.exp (y 1)
        ≤ ‖p.1 j‖ * Real.exp R := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ < (min ρ₀ 1 * Real.exp (-R)) * Real.exp R :=
          mul_lt_mul_of_pos_right hp_lt (Real.exp_pos _)
      _ = min ρ₀ 1 := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hbox_ann : box (p.1 j) b y ∈ ann (p.1 j) 2 := by
    have hnd : ‖disc y‖ < 2 := by
      rw [norm_disc]
      have : Real.exp (-y 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hdiv2 : ‖p.1 j / disc y‖ < 2 := hdiv_lt.trans_le ((min_le_right _ _).trans (by norm_num))
    cases b <;> simp only [box, Bool.false_eq_true, ↓reduceIte, ann, Set.mem_setOf_eq]
    · exact ⟨div_mul_cancel₀ _ (disc_ne_zero y), hdiv2, hnd⟩
    · exact ⟨mul_div_cancel₀ _ (disc_ne_zero y), hnd, hdiv2⟩
  have hdist_box : dist (box (p.1 j) b y) (box 0 b y) < ρ₀ := by
    have hsub_eq : ‖box (p.1 j) b y - box 0 b y‖ = ‖p.1 j / disc y‖ := by
      cases b <;> simp [box, Prod.norm_def, div_nonneg]
    rw [dist_eq_norm, hsub_eq]
    exact hdiv_lt.trans_le (min_le_left _ _)
  have htS : ((p, v), (box (p.1 j) b y, box 0 b y)) ∈ S :=
    ⟨hpΩ, hbox_ann, hKR_ann hbox0_KR, hKR_tgt _ hbox0_KR,
      hsrc _ hbox0_KR v (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩
  have hdist := hU (p, v) (box (p.1 j) b y, box 0 b y) (box 0 b y, box 0 b y) htS
    ⟨box 0 b y, hbox0_KR, rfl⟩
    (by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hdist_box hρ₀)
  simpa [Θ, map_zero, (hg.2.2.2.1.2.2.2.2.2.1 _).2.1] using hdist

end NeckParts

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
