import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.Neck

/-! Combined node and neck/end forward & backward closeness for `AtlasFamilyDecode.Converge`. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
open AN EL DM

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000

section CombinedNeck

variable {I : Context} {g : G I} {w : W g}

theorem node_close (hg : g.Good) (hw : w.Good) {δ : ℝ} (hδ : 0 < δ) :
    letI := g.D.S.input.graphMetric.metric
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      ∀ j : Fin g.D.N, p.1 j = 0 →
        dist ((g.c.pair p j 0).val, (w.tuple p ξ).map (g.c.pair p j 0))
          ((g.c.pair 0 j 0).val, g.node j) < δ := by
  letI := I.J.ac.manifold
  let mTX : MetricSpace (g.D.S.P.T × I.X) := g.D.S.input.graphMetric.metric
  letI : MetricSpace (g.D.S.P.T × I.X) := mTX
  obtain ⟨C, hC, hBnd⟩ := neck_field_bounds hg hw
  have hfor_j : ∀ j : Fin g.D.N, ∃ η : ℝ, 0 < η ∧ ∀ᶠ p in 𝓝 (0 : g.D.P),
      p.1 j = 0 → ∀ v : I.R, ‖v‖ ≤ η →
        @dist (g.D.S.P.T × I.X) mTX.toDist
          ((g.c.pair p j 0).val, g.tube.exp (g.node j) ((g.nodeFrame j).symm v))
          ((g.c.pair 0 j 0).val, g.node j) < δ := by
    intro j
    let S : Set (g.D.P × I.R) :=
      {t | t.1 ∈ g.D.Ω ∧ t.1.1 j = 0 ∧
        (⟨g.node j, (g.nodeFrame j).symm t.2⟩ : I.TX) ∈ g.tube.source}
    have hnf : Continuous (g.nodeFrame j).symm :=
      (g.nodeFrame j).symm.toLinearMap.continuous_of_finiteDimensional
    have hcont : @ContinuousOn (g.D.P × I.R) (g.D.S.P.T × I.X) _
        mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun t => ((g.c.pair t.1 j 0).val, g.tube.exp (g.node j) ((g.nodeFrame j).symm t.2))) S := by
      rw [g.D.S.input.graphMetric.compatible]
      have h1 : ContinuousOn (fun t : g.D.P × I.R => (g.c.pair t.1 j 0).val) S :=
        (pair_continuousOn hg j).comp (continuous_fst.prod_mk continuous_const).continuousOn
          (fun t ht => ⟨ht.1, by simp [ann, ht.2.1]⟩)
      have h2 : ContinuousOn (fun t : g.D.P × I.R =>
          g.tube.exp (g.node j) ((g.nodeFrame j).symm t.2)) S :=
        (continuousOn_tube_exp_fixed hg (g.node j)).comp
          (hnf.comp continuous_snd).continuousOn (fun _ ht => ht.2.2)
      exact h1.prod h2
    have h0S : ((0 : g.D.P), (0 : I.R)) ∈ S := by
      refine ⟨zero_mem_Omega hg, rfl, ?_⟩
      simp only [map_zero]
      exact (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1
    obtain ⟨ρ₁, hρ₁, hball⟩ :=
      @Metric.continuousWithinAt_iff (g.D.P × I.R) (g.D.S.P.T × I.X) _ mTX.toPseudoMetricSpace _ _ _
        |>.1 (hcont (0, 0) h0S) δ hδ
    have hopen_v : IsOpen {v : I.R | (⟨g.node j, (g.nodeFrame j).symm v⟩ : I.TX) ∈ g.tube.source} :=
      hg.2.2.2.1.1.preimage ((continuous_totalSpaceMk_fiber (g.node j)).comp hnf)
    have h0v : (0 : I.R) ∈ {v : I.R | (⟨g.node j, (g.nodeFrame j).symm v⟩ : I.TX) ∈ g.tube.source} := by
      simp only [Set.mem_setOf_eq, map_zero]
      exact (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1
    obtain ⟨ρ₂, hρ₂, hball_v⟩ := Metric.isOpen_iff.1 hopen_v 0 h0v
    let ρ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    refine ⟨ρ / 2, half_pos hρ, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : g.D.P) hρ,
      (isOpen_Omega hg).mem_nhds (zero_mem_Omega hg)] with p hp hpΩ ha v hv
    have hp' : ‖p‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hp
    have hv' : ‖v‖ < ρ := lt_of_le_of_lt hv (half_lt_self hρ)
    have htS : (p, v) ∈ S := ⟨hpΩ, ha, hball_v (by
      simpa [Metric.mem_ball, dist_zero_right] using hv'.trans_le (min_le_right _ _))⟩
    have hdist := hball htS (by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (hp'.trans_le (min_le_left _ _)) (hv'.trans_le (min_le_left _ _)))
    simpa [map_zero, (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1] using hdist
  choose η hη_pos hη_ev using hfor_j
  by_cases hN : Nonempty (Fin g.D.N)
  · have hFne : (Finset.univ : Finset (Fin g.D.N)).Nonempty := Finset.univ_nonempty
    let ηmin := Finset.univ.inf' hFne η
    have hηmin : 0 < ηmin := (Finset.lt_inf'_iff hFne).2 (fun j _ => hη_pos j)
    refine ⟨ηmin / C, div_pos hηmin hC, ?_⟩
    filter_upwards [hBnd, Filter.eventually_all.2 hη_ev,
      (isOpen_Omega hg).mem_nhds (zero_mem_Omega hg)] with p hpBnd hpAll hpΩ ξ hξ j ha
    have hup : g.u p (g.c.pair p j 0) = g.node j :=
      ((hg.2.2.2.2.1.2.2 p hpΩ).2.2.2 j).1 ha
    have hnorm : ‖g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))‖ ≤ η j := by
      calc ‖g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))‖
          ≤ C * ‖ξ‖ := (hpBnd ξ).2 j ha
        _ ≤ C * (ηmin / C) := mul_le_mul_of_nonneg_left hξ hC.le
        _ = ηmin := mul_div_cancel₀ _ hC.ne'
        _ ≤ η j := Finset.inf'_le _ (Finset.mem_univ j)
    have hmap : (w.tuple p ξ).map (g.c.pair p j 0) =
        g.tube.exp (g.node j) ((g.nodeFrame j).symm (g.nodeFrame j (w.fld p ξ (g.c.pair p j 0)))) := by
      simp only [W.tuple, hup, LinearEquiv.symm_apply_apply]
    rw [hmap]
    exact hpAll j ha _ hnorm
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ _ j => (hN ⟨j⟩).elim⟩

/-- Forward and backward neck/end closeness for all nodes `j`. -/
theorem neck_close (hg : g.Good) (hw : w.Good) {δ : ℝ} (hδ : 0 < δ) :
    letI := g.D.S.input.graphMetric.metric
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      (∀ j b y, valid (p.1 j) (y 1) →
        ∃ q₀ : g.D.C 0,
          dist ((g.c.endPt p j b y).val, (w.tuple p ξ).map (g.c.endPt p j b y))
            (q₀.val, g.u 0 q₀) < δ) ∧
      (∀ j (z : ℂ × ℂ), z ∈ ann 0 (Real.exp (-1 / 4)) →
        ∃ q : g.D.C p,
          dist (q.val, (w.tuple p ξ).map q)
            ((g.c.pair 0 j z).val, g.u 0 (g.c.pair 0 j z)) < δ) := by
  let mTX : MetricSpace (g.D.S.P.T × I.X) := g.D.S.input.graphMetric.metric
  letI : MetricSpace (g.D.S.P.T × I.X) := mTX
  obtain ⟨C, hC, hBnd⟩ := neck_field_bounds hg hw
  obtain ⟨r_node, hr_node, hNode⟩ := node_close hg hw (half_pos hδ)
  have hfor_j : ∀ j : Fin g.D.N, ∃ rj : ℝ, 0 < rj ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X,
      ‖ξ‖ ≤ rj →
      (∀ b y, valid (p.1 j) (y 1) →
        ∃ q₀ : g.D.C 0,
          @dist (g.D.S.P.T × I.X) mTX.toDist
            ((g.c.endPt p j b y).val, (w.tuple p ξ).map (g.c.endPt p j b y))
            (q₀.val, g.u 0 q₀) < δ) ∧
      (∀ (z : ℂ × ℂ), z ∈ ann 0 (Real.exp (-1 / 4)) →
        ∃ q : g.D.C p,
          @dist (g.D.S.P.T × I.X) mTX.toDist
            (q.val, (w.tuple p ξ).map q)
            ((g.c.pair 0 j z).val, g.u 0 (g.c.pair 0 j z)) < δ) := by
    intro j
    obtain ⟨η_d, hη_d, hDeep⟩ := neck_deep_close hg (half_pos hδ) j
    obtain ⟨R₁, hR₁, hOld⟩ := old_small_and_close hg (half_pos hη_d) (half_pos hδ)
    let R := max R₁ (-Real.log η_d + 1)
    have hR : 1 < R := lt_of_lt_of_le hR₁ (le_max_left _ _)
    obtain ⟨ρ_c, hρ_c, hComp⟩ := neck_compact_close hg hδ hR j
    let ρ := min (min η_d ρ_c) (Real.exp (-(6 * (R + 1))))
    have hρ : 0 < ρ := lt_min (lt_min hη_d hρ_c) (Real.exp_pos _)
    let rj := min r_node (min η_d ρ_c / (4 * C))
    have hrj : 0 < rj := lt_min hr_node (div_pos (lt_min hη_d hρ_c) (by linarith))
    refine ⟨rj, hrj, ?_⟩
    filter_upwards [hBnd, hNode, Metric.ball_mem_nhds (0 : g.D.P) hρ,
      (isOpen_Omega hg).mem_nhds (zero_mem_Omega hg)] with p hpBnd hpNode hp hpΩ ξ hξ
    have hp_norm : ‖p‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hp
    have hpa_lt : ‖p.1 j‖ < Real.exp (-(6 * (R + 1))) :=
      lt_of_le_of_lt ((norm_le_pi_norm p.1 j).trans (le_max_left _ _))
        (hp_norm.trans_le (min_le_right _ _))
    have hlen_gt : p.1 j ≠ 0 → R + 1 < length (p.1 j) := by
      intro ha
      have hlog := Real.log_lt_log (norm_pos_iff.2 ha) hpa_lt
      rw [Real.log_exp] at hlog
      unfold length; linarith
    have hv_lt : ∀ b y, valid (p.1 j) (y 1) → ‖g.neckField p (w.fld p ξ) j b y‖ < min η_d ρ_c := by
      intro b y hy
      have h1 := (hpBnd ξ).1 j b y hy
      have h2 : ‖ξ‖ ≤ min η_d ρ_c / (4 * C) := hξ.trans (min_le_right _ _)
      have h3 : 2 * C * ‖ξ‖ ≤ min η_d ρ_c / 2 := by
        calc 2 * C * ‖ξ‖ ≤ 2 * C * (min η_d ρ_c / (4 * C)) :=
              mul_le_mul_of_nonneg_left h2 (by linarith)
          _ = min η_d ρ_c / 2 := by field_simp [hC.ne']; ring
      linarith [lt_min hη_d hρ_c]
    -- Helper for Region I: `0 ≤ y 1 ≤ R`
    have hRegI : ∀ b y, 0 ≤ y 1 → y 1 ≤ R →
        @dist (g.D.S.P.T × I.X) mTX.toDist
          ((g.c.endPt p j b y).val, (w.tuple p ξ).map (g.c.endPt p j b y))
          ((g.c.endPt 0 j b y).val, g.u 0 (g.c.endPt 0 j b y)) < δ := by
      intro b y hy0 hyR
      have hval : valid (p.1 j) (y 1) := by
        refine ⟨hy0, ?_⟩
        by_cases ha : p.1 j = 0
        · exact Or.inl ha
        · right; linarith [hlen_gt ha]
      have hval0 : valid 0 (y 1) := ⟨hy0, Or.inl rfl⟩
      have hend_p : g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
        ((hg.2.2.1.2 p hpΩ).2.2 j |>.2.2.2 b).2 y (valid_subset_wide hval) |>.1
      have hend_0 : g.c.endPt 0 j b y = g.c.pair 0 j (box 0 b y) :=
        ((hg.2.2.1.2 0 (zero_mem_Omega hg)).2.2 j |>.2.2.2 b).2 y (valid_subset_wide hval0) |>.1
      have hflat_eq : g.flat p j b (y 1, y 0) = g.old j b (y 1, y 0) := by
        unfold G.flat
        dsimp only
        split_ifs with ha
        · rfl
        · exact pregluedBubbleMap_eq_left (by linarith [hlen_gt ha])
      have hup_eq : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
        have hp1 := ((hg.2.2.2.2.1.2.2 p hpΩ).2.2.2 j).2 b y hval |>.1
        have h01 := ((hg.2.2.2.2.1.2.2 0 (zero_mem_Omega hg)).2.2.2 j).2 b y hval0 |>.1
        rw [hp1, hflat_eq]
        simpa [G.flat] using h01.symm
      have hmap : (w.tuple p ξ).map (g.c.endPt p j b y) =
          g.tube.exp (g.u 0 (g.c.pair 0 j (box 0 b y)))
            (g.tube.pt (g.node j) (g.u 0 (g.c.pair 0 j (box 0 b y)))
              ((g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y))) := by
        simp only [W.tuple]
        rw [fld_endPt_eq_pt hg hpΩ ξ j b hval, hup_eq, hend_0]
      rw [hmap, hend_p, hend_0]
      exact hComp p hpΩ (hp_norm.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
        b y hy0 hyR _ ((hv_lt b y hval).trans_le (min_le_right _ _))
    -- Helper for Region III: `R ≤ y 1` and `(p.1 j = 0 ∨ R ≤ 6 * length (p.1 j) - y 1)`
    have hRegIII : ∀ b y, R ≤ y 1 → (p.1 j = 0 ∨ R ≤ 6 * length (p.1 j) - y 1) →
        @dist (g.D.S.P.T × I.X) mTX.toDist
          ((g.c.endPt p j b y).val, (w.tuple p ξ).map (g.c.endPt p j b y))
          ((g.c.pair 0 j 0).val, g.node j) < δ / 2 := by
      intro b y hy1 hy2
      have hval : valid (p.1 j) (y 1) := ⟨by linarith, by
        rcases hy2 with ha | hle
        · exact Or.inl ha
        · exact Or.inr (by linarith)⟩
      have hend_p : g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
        ((hg.2.2.1.2 p hpΩ).2.2 j |>.2.2.2 b).2 y (valid_subset_wide hval) |>.1
      have hbox_lt : ‖box (p.1 j) b y‖ < η_d := by
        have hle := norm_box_le_of_ge (a := p.1 j) (b := b) (y := y) (R := R) hy1 hy2
        have hexp : Real.exp (-R) < η_d := by
          have h1 : -R < Real.log η_d := by linarith [le_max_right R₁ (-Real.log η_d + 1)]
          calc Real.exp (-R) < Real.exp (Real.log η_d) := Real.exp_lt_exp.2 h1
            _ = η_d := Real.exp_log hη_d
        exact lt_of_le_of_lt hle hexp
      have hbox_ann : box (p.1 j) b y ∈ ann (p.1 j) 2 := by
        have hnd : ‖disc y‖ < 2 := by
          rw [norm_disc]
          have : Real.exp (-y 1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          linarith
        have hdiv : ‖p.1 j / disc y‖ < 2 := by
          have hle := norm_box_le_of_ge (a := p.1 j) (b := b) (y := y) (R := R) hy1 hy2
          have hexp1 : Real.exp (-R) < 1 := Real.exp_lt_one_iff.2 (by linarith)
          cases b <;> simp only [box, Bool.false_eq_true, ↓reduceIte, Prod.norm_def, max_le_iff] at hle
          · linarith [hle.1]
          · linarith [hle.2]
        cases b <;> simp only [box, Bool.false_eq_true, ↓reduceIte, ann, Set.mem_setOf_eq]
        · exact ⟨div_mul_cancel₀ _ (disc_ne_zero y), hdiv, hnd⟩
        · exact ⟨mul_div_cancel₀ _ (disc_ne_zero y), hnd, hdiv⟩
      have hflat_lt : ‖g.flat p j b (y 1, y 0)‖ < η_d := by
        unfold G.flat
        dsimp only
        split_ifs with ha
        · exact ((hOld j b (y 1) (y 0) (le_trans (le_max_left _ _) hy1)).1).trans (half_lt_self hη_d)
        · have hS : 0 ≤ length (p.1 j) := by linarith [hlen_gt ha]
          rw [AtlasPlumbing.preglue_eq_sum g.blend hS]
          have hy2' : R ≤ 6 * length (p.1 j) - y 1 := hy2.resolve_left ha
          have h1 : ‖g.old j b (y 1, y 0)‖ < η_d / 2 :=
            (hOld j b (y 1) (y 0) (le_trans (le_max_left _ _) hy1)).1
          have h2 : ‖g.old j (!b) (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0))‖ < η_d / 2 :=
            (hOld j (!b) _ _ (le_trans (le_max_left _ _) hy2')).1
          have hc1 : |g.blend.χ (length (p.1 j) - y 1)| ≤ 1 := by
            rw [abs_of_nonneg (g.blend.nonneg _)]; exact g.blend.le_one _
          have hc2 : |g.blend.χ (length (p.1 j) - (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0)).1)| ≤ 1 := by
            rw [abs_of_nonneg (g.blend.nonneg _)]; exact g.blend.le_one _
          set q₂ := bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0)
          calc ‖g.blend.χ (length (p.1 j) - y 1) • g.old j b (y 1, y 0) +
                g.blend.χ (length (p.1 j) - q₂.1) • g.old j (!b) q₂‖
              ≤ ‖g.blend.χ (length (p.1 j) - y 1) • g.old j b (y 1, y 0)‖ +
                ‖g.blend.χ (length (p.1 j) - q₂.1) • g.old j (!b) q₂‖ := norm_add_le _ _
            _ = |g.blend.χ (length (p.1 j) - y 1)| * ‖g.old j b (y 1, y 0)‖ +
                |g.blend.χ (length (p.1 j) - q₂.1)| * ‖g.old j (!b) q₂‖ := by
                simp only [norm_smul, Real.norm_eq_abs]
            _ ≤ 1 * ‖g.old j b (y 1, y 0)‖ + 1 * ‖g.old j (!b) q₂‖ :=
                add_le_add (mul_le_mul_of_nonneg_right hc1 (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
            _ < η_d / 2 + η_d / 2 := by linarith
            _ = η_d := add_halves η_d
      have hup_eq := ((hg.2.2.2.2.1.2.2 p hpΩ).2.2.2 j).2 b y hval |>.1
      have hmap : (w.tuple p ξ).map (g.c.endPt p j b y) =
          g.tube.exp (g.tube.exp (g.node j) (g.flat p j b (y 1, y 0)))
            (g.tube.pt (g.node j) (g.tube.exp (g.node j) (g.flat p j b (y 1, y 0)))
              ((g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y))) := by
        simp only [W.tuple]
        rw [fld_endPt_eq_pt hg hpΩ ξ j b hval, hup_eq]
      rw [hmap, hend_p]
      exact hDeep p hpΩ (hp_norm.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        _ hbox_ann hbox_lt _ hflat_lt _ ((hv_lt b y hval).trans_le (min_le_left _ _))
    -- Forward and backward containment for node `j`
    constructor
    · intro b y hy
      by_cases h1 : y 1 ≤ R
      · exact ⟨g.c.endPt 0 j b y, hRegI b y hy.1 h1⟩
      · push_neg at h1
        by_cases h2 : p.1 j = 0 ∨ R ≤ 6 * length (p.1 j) - y 1
        · exact ⟨g.c.pair 0 j 0, (hRegIII b y h1.le h2).trans (half_lt_self hδ)⟩
        · push_neg at h2
          have hseam : g.c.endPt p j b y = g.c.endPt p j (!b) (seam (p.1 j) y) := by
            have hcyl := (((hg.2.2.1.2 p hpΩ).2.2 j |>.2.2.2 b).2 y (valid_subset_wide hy)).2.2.2.2 h2.1
            exact congrArg (g.D.norm p).ν hcyl
          rw [hseam]
          have hsy0 : 0 ≤ seam (p.1 j) y 1 := by
            simp only [seam, plane_one]
            rcases hy.2 with ha | hle
            · exact (h2.1 ha).elim
            · linarith
          have hsyR : seam (p.1 j) y 1 ≤ R := by simp only [seam, plane_one]; linarith [h2.2]
          exact ⟨g.c.endPt 0 j (!b) (seam (p.1 j) y), hRegI (!b) (seam (p.1 j) y) hsy0 hsyR⟩
    · intro z hz
      -- Helper: a point on `C p` within `δ/2` of the node `(pair 0 j 0, node j)`
      have hmid : ∃ q : g.D.C p,
          @dist (g.D.S.P.T × I.X) mTX.toDist
            (q.val, (w.tuple p ξ).map q) ((g.c.pair 0 j 0).val, g.node j) < δ / 2 := by
        by_cases ha : p.1 j = 0
        · exact ⟨g.c.pair p j 0, hpNode ξ (hξ.trans (min_le_left _ _)) j ha⟩
        · let y_mid : PlaneCoord := plane (3 * length (p.1 j)) 0
          have hy1 : R ≤ y_mid 1 := by simp only [y_mid, plane_one]; linarith [hlen_gt ha]
          have hy2 : R ≤ 6 * length (p.1 j) - y_mid 1 := by
            simp only [y_mid, plane_one]; linarith [hlen_gt ha]
          exact ⟨g.c.endPt p j true y_mid, hRegIII true y_mid hy1 (Or.inr hy2)⟩
      by_cases hz0 : z = 0
      · rw [hz0]
        obtain ⟨q, hq⟩ := hmid
        exact ⟨q, hq.trans (half_lt_self hδ)⟩
      · obtain ⟨b, y, hy_val, hy_wide, rfl⟩ := ann_mem_box hz hz0
        have hend0 : g.c.endPt 0 j b y = g.c.pair 0 j (box 0 b y) :=
          ((hg.2.2.1.2 0 (zero_mem_Omega hg)).2.2 j |>.2.2.2 b).2 y hy_wide |>.1
        rw [← hend0]
        by_cases hyR : y 1 ≤ R
        · exact ⟨g.c.endPt p j b y, hRegI b y hy_val.1 hyR⟩
        · push_neg at hyR
          obtain ⟨q, hq⟩ := hmid
          have h0close : @dist (g.D.S.P.T × I.X) mTX.toDist
              ((g.c.endPt 0 j b y).val, g.u 0 (g.c.endPt 0 j b y))
              ((g.c.pair 0 j 0).val, g.node j) < δ / 2 := by
            have hy_eq : plane (y 1) (y 0) = y := by
              ext k; fin_cases k <;> rfl
            have h := (hOld j b (y 1) (y 0) (le_trans (le_max_left _ _) hyR.le)).2
            rwa [hy_eq] at h
          refine ⟨q, ?_⟩
          calc dist (q.val, (w.tuple p ξ).map q) ((g.c.endPt 0 j b y).val, g.u 0 (g.c.endPt 0 j b y))
              ≤ dist (q.val, (w.tuple p ξ).map q) ((g.c.pair 0 j 0).val, g.node j) +
                  dist ((g.c.pair 0 j 0).val, g.node j)
                    ((g.c.endPt 0 j b y).val, g.u 0 (g.c.endPt 0 j b y)) := dist_triangle _ _ _
            _ = dist (q.val, (w.tuple p ξ).map q) ((g.c.pair 0 j 0).val, g.node j) +
                  dist ((g.c.endPt 0 j b y).val, g.u 0 (g.c.endPt 0 j b y))
                    ((g.c.pair 0 j 0).val, g.node j) := by rw [dist_comm ((g.c.pair 0 j 0).val, g.node j)]
            _ < δ / 2 + δ / 2 := add_lt_add hq h0close
            _ = δ := add_halves δ
  choose rj hrj_pos hrj_ev using hfor_j
  by_cases hN : Nonempty (Fin g.D.N)
  · have hFne : (Finset.univ : Finset (Fin g.D.N)).Nonempty := Finset.univ_nonempty
    let rmin := Finset.univ.inf' hFne rj
    have hrmin : 0 < rmin := (Finset.lt_inf'_iff hFne).2 (fun j _ => hrj_pos j)
    refine ⟨rmin, hrmin, ?_⟩
    filter_upwards [Filter.eventually_all.2 hrj_ev] with p hpAll ξ hξ
    refine ⟨fun j b y hy => (hpAll j ξ (hξ.trans (Finset.inf'_le _ (Finset.mem_univ j)))).1 b y hy,
      fun j z hz => (hpAll j ξ (hξ.trans (Finset.inf'_le _ (Finset.mem_univ j)))).2 z hz⟩
  · exact ⟨1, zero_lt_one, Eventually.of_forall fun _ _ _ =>
      ⟨fun j => (hN ⟨j⟩).elim, fun j => (hN ⟨j⟩).elim⟩⟩

end CombinedNeck

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
