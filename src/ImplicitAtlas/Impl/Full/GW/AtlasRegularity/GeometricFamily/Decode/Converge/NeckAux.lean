import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.Core
import ImplicitAtlas.Specs.Full.GW.AtlasPlumbing

/-! Auxiliary neck/annulus coordinate, field bound, and asymptotic decay lemmas
for `AtlasFamilyDecode.Converge`. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
open AN EL DM

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

section AnnulusCoords

@[simp] theorem plane_zero (s t : ℝ) : plane s t 0 = t := rfl
@[simp] theorem plane_one (s t : ℝ) : plane s t 1 = s := rfl
@[simp] theorem endToDisc_zero (y : PlaneCoord) :
    endToDisc y 0 = Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) := rfl
@[simp] theorem endToDisc_one (y : PlaneCoord) :
    endToDisc y 1 = -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) := rfl

theorem norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-y 1) := by
  rw [Complex.norm_eq_abs, Complex.abs_def]
  simp only [disc, Complex.normSq_apply, endToDisc_zero, endToDisc_one]
  have hsq :
      Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) *
          (Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0)) +
        -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) *
          -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) =
      (Real.exp (-y 1)) ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * y 0)
    nlinarith
  rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]

theorem disc_ne_zero (y : PlaneCoord) : disc y ≠ 0 := by
  intro h
  have h1 : ‖disc y‖ = 0 := by rw [h, norm_zero]
  rw [norm_disc] at h1
  exact (Real.exp_pos _).ne' h1

theorem disc_eq_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    ∃ y : PlaneCoord, y 1 = -Real.log ‖w‖ ∧ disc y = w := by
  let s : ℝ := -Real.log ‖w‖
  let t : ℝ := -Complex.arg w / (2 * Real.pi)
  refine ⟨plane s t, rfl, ?_⟩
  have h1 : Real.exp (-s) = ‖w‖ := by
    simp only [s, neg_neg]
    exact Real.exp_log (norm_pos_iff.2 hw)
  have h2 : 2 * Real.pi * t = -Complex.arg w := by
    simp only [t]
    field_simp [Real.pi_ne_zero]
    ring
  apply Complex.ext
  · simp only [disc, endToDisc_zero, plane_zero, plane_one, h1, h2, Real.cos_neg, Complex.norm_eq_abs]
    exact Complex.abs_mul_cos_arg w
  · simp only [disc, endToDisc_one, plane_zero, plane_one, h1, h2, Real.sin_neg, mul_neg, neg_neg,
      Complex.norm_eq_abs]
    exact Complex.abs_mul_sin_arg w

theorem valid_subset_wide {a : ℂ} {y : PlaneCoord} (hy : valid a (y 1)) : y ∈ wide a := by
  refine ⟨by linarith [hy.1], ?_⟩
  rcases hy.2 with ha | hle
  · exact Or.inl ha
  · exact Or.inr (by linarith)

theorem ann_mem_box {a : ℂ} {z : ℂ × ℂ} (hz : z ∈ ann a (Real.exp (-1 / 4))) (hne : z ≠ 0) :
    ∃ (b : Bool) (y : PlaneCoord), valid a (y 1) ∧ y ∈ wide a ∧ z = box a b y := by
  rcases hz with ⟨hmul, hz1, hz2⟩
  by_cases h1 : z.1 ≠ 0
  · obtain ⟨y, hy1, hdisc⟩ := disc_eq_of_ne_zero h1
    have hlog1 : Real.log ‖z.1‖ < -1 / 4 := by
      have := Real.log_lt_log (norm_pos_iff.2 h1) hz1
      rwa [Real.log_exp] at this
    have hy_pos : 1 / 4 < y 1 := by linarith
    have hval : valid a (y 1) := by
      refine ⟨by linarith, ?_⟩
      by_cases ha : a = 0
      · exact Or.inl ha
      · right
        have hlt1 : ‖z.2‖ < 1 := hz2.trans (Real.exp_lt_one_iff.2 (by norm_num))
        have hna : ‖a‖ < ‖z.1‖ := by
          rw [← hmul, norm_mul]
          exact mul_lt_of_lt_one_right (norm_pos_iff.2 h1) hlt1
        have hloga : Real.log ‖a‖ < Real.log ‖z.1‖ :=
          Real.log_lt_log (norm_pos_iff.2 ha) hna
        have hlen : 6 * length a = -Real.log ‖a‖ := by unfold length; ring
        linarith
    refine ⟨true, y, hval, valid_subset_wide hval, ?_⟩
    apply Prod.ext
    · simp only [box, ↓reduceIte, hdisc]
    · simp only [box, ↓reduceIte, hdisc]
      rw [← hmul, mul_div_cancel_left₀ _ h1]
  · push_neg at h1
    have ha : a = 0 := by rw [← hmul, h1, zero_mul]
    have h2 : z.2 ≠ 0 := by
      intro h2
      exact hne (Prod.ext h1 h2)
    obtain ⟨y, hy1, hdisc⟩ := disc_eq_of_ne_zero h2
    have hlog2 : Real.log ‖z.2‖ < -1 / 4 := by
      have := Real.log_lt_log (norm_pos_iff.2 h2) hz2
      rwa [Real.log_exp] at this
    have hval : valid a (y 1) := ⟨by linarith, Or.inl ha⟩
    refine ⟨false, y, hval, valid_subset_wide hval, ?_⟩
    apply Prod.ext
    · simp only [box, Bool.false_eq_true, ↓reduceIte, ha, zero_div, h1]
    · simp only [box, Bool.false_eq_true, ↓reduceIte, hdisc]

theorem norm_box_le_of_ge {a : ℂ} {b : Bool} {y : PlaneCoord} {R : ℝ}
    (h1 : R ≤ y 1) (h2 : a = 0 ∨ R ≤ 6 * length a - y 1) :
    ‖box a b y‖ ≤ Real.exp (-R) := by
  have hd : ‖disc y‖ ≤ Real.exp (-R) := by
    rw [norm_disc]
    exact Real.exp_le_exp.2 (by linarith)
  have hdiv : ‖a / disc y‖ ≤ Real.exp (-R) := by
    rcases h2 with rfl | h2
    · simp only [zero_div, norm_zero]
      exact (Real.exp_pos _).le
    · by_cases ha : a = 0
      · simp only [ha, zero_div, norm_zero]
        exact (Real.exp_pos _).le
      · rw [norm_div, norm_disc]
        have hna : ‖a‖ = Real.exp (-(6 * length a)) := by
          have : -(6 * length a) = Real.log ‖a‖ := by unfold length; ring
          rw [this, Real.exp_log (norm_pos_iff.2 ha)]
        rw [hna, ← Real.exp_sub]
        exact Real.exp_le_exp.2 (by linarith)
  cases b <;> simp only [box, Bool.false_eq_true, ↓reduceIte, Prod.norm_def, max_le_iff]
  · exact ⟨hdiv, hd⟩
  · exact ⟨hd, hdiv⟩

end AnnulusCoords

section FieldBounds

variable {I : Context} {g : G I} {w : W g}

theorem isConstant_bubbleEnd_unique {ι : Type*} [Fintype ι] {f : PlaneCoord → ι → ℝ}
    {c₁ c₂ : ι → ℝ} (h1 : PieceKind.bubbleEnd.IsConstant f c₁)
    (h2 : PieceKind.bubbleEnd.IsConstant f c₂) : c₁ = c₂ := by
  by_contra hne
  have hpos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨R₁, hR₁⟩ := h1 (‖c₁ - c₂‖ / 2) (half_pos hpos)
  obtain ⟨R₂, hR₂⟩ := h2 (‖c₁ - c₂‖ / 2) (half_pos hpos)
  let s := max (max R₁ R₂) 1
  let y : PlaneCoord := plane s 0
  have hy1 : y 1 = s := rfl
  have hlt1 : ‖f y - c₁‖ < ‖c₁ - c₂‖ / 2 :=
    hR₁ y (by rw [hy1]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (by rw [hy1]; exact le_trans (le_max_left _ _) (le_max_left _ _))
  have hlt2 : ‖f y - c₂‖ < ‖c₁ - c₂‖ / 2 :=
    hR₂ y (by rw [hy1]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (by rw [hy1]; exact le_trans (le_max_right _ _) (le_max_left _ _))
  have htri : ‖c₁ - c₂‖ ≤ ‖f y - c₁‖ + ‖f y - c₂‖ := by
    have : c₁ - c₂ = -(f y - c₁) + (f y - c₂) := by abel
    rw [this]
    exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

theorem neck_field_bounds (hg : g.Good) (hw : w.Good) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X,
      (∀ j b y, valid (p.1 j) (y 1) → ‖g.neckField p (w.fld p ξ) j b y‖ ≤ 2 * C * ‖ξ‖) ∧
      (∀ j, p.1 j = 0 → ‖g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))‖ ≤ C * ‖ξ‖) := by
  obtain ⟨C, _, hC, _, hEmb⟩ := hw.2.2.2.2.1
  have hk : 0 + 2 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  have hδ : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEmb, hw.2.2.2.2.2] with p hpEmb hpRest ξ
  have hSp := hpRest.1
  constructor
  · intro j b y hy
    obtain ⟨c, _, hc, hdec⟩ := (hpEmb ξ).2.2.2 j
    have h0 := hdec b y hy 0 hk
    rw [norm_iteratedFDeriv_zero] at h0
    have hdist_nonneg : 0 ≤ (if p.1 j = 0 then PieceKind.bubbleEnd
        else PieceKind.bubbleNeck (length (p.1 j))).region.distance y := by
      split_ifs with ha
      · simp only [PieceKind.region, CylinderRegion.distance, sub_zero]
        exact hy.1
      · simp only [PieceKind.region, CylinderRegion.distance, sub_zero, le_min_iff]
        refine ⟨hy.1, ?_⟩
        rcases hy.2 with ha' | hle
        · exact (ha ha').elim
        · linarith
    have hexp_le : Real.exp (-g.D.δ * (if p.1 j = 0 then PieceKind.bubbleEnd
        else PieceKind.bubbleNeck (length (p.1 j))).region.distance y) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hsub_le : ‖g.neckField p (w.fld p ξ) j b y - c‖ ≤ C * ‖ξ‖ := by
      calc ‖g.neckField p (w.fld p ξ) j b y - c‖
          ≤ C * Real.exp (-g.D.δ * _) * ‖ξ‖ := h0
        _ ≤ C * 1 * ‖ξ‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hexp_le hC.le
        _ = C * ‖ξ‖ := by ring
    have htri : ‖g.neckField p (w.fld p ξ) j b y‖ ≤
        ‖g.neckField p (w.fld p ξ) j b y - c‖ + ‖c‖ := by
      calc ‖g.neckField p (w.fld p ξ) j b y‖
          = ‖(g.neckField p (w.fld p ξ) j b y - c) + c‖ := by congr 1; abel
        _ ≤ ‖g.neckField p (w.fld p ξ) j b y - c‖ + ‖c‖ := norm_add_le _ _
    linarith
  · intro j ha
    obtain ⟨c, hconst1, hc, _⟩ := (hpEmb ξ).2.2.2 j
    simp only [ha, ↓reduceIte] at hconst1
    have hsq := hSp.2.2.1 ξ
    obtain ⟨_, _, _, _, hcyl, _⟩ := hsq
    have hcj := hcyl j
    simp only [CylSq, ha, ↓reduceIte] at hcj
    obtain ⟨_, _, hpiece, _, _⟩ := hcj
    have hconst2 : PieceKind.bubbleEnd.IsConstant (g.neckField p (w.fld p ξ) j true)
        (g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))) := hpiece.2.2.1
    rw [isConstant_bubbleEnd_unique hconst2 hconst1]
    exact hc

end FieldBounds

section NodeAsymptotics

variable {I : Context} {g : G I}

theorem tube_log_self (hg : g.Good) (x : I.X) : g.tube.log x x = 0 := by
  have h0 := hg.2.2.2.1.2.2.2.2.2.1 x
  have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨x, 0⟩ h0.1).2
  simpa [h0.2.1] using h1

theorem pair_continuousOn (hg : g.Good) (j : Fin g.D.N) :
    ContinuousOn (fun t : g.D.P × (ℂ × ℂ) => (g.c.pair t.1 j t.2).val)
      {t : g.D.P × (ℂ × ℂ) | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 2} :=
  (hg.2.2.1.1 j).2.continuousOn

theorem old_small_and_close (hg : g.Good) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    letI := g.D.S.input.graphMetric.metric
    ∃ R : ℝ, 1 < R ∧ ∀ (j : Fin g.D.N) (b : Bool) (s t : ℝ), R ≤ s →
      ‖g.old j b (s, t)‖ < η ∧
      dist ((g.c.endPt 0 j b (plane s t)).val, g.u 0 (g.c.endPt 0 j b (plane s t)))
        ((g.c.pair 0 j 0).val, g.node j) < δ := by
  let mTX : MetricSpace (g.D.S.P.T × I.X) := g.D.S.input.graphMetric.metric
  letI : MetricSpace (g.D.S.P.T × I.X) := mTX
  have hfor_j : ∀ j : Fin g.D.N, ∃ Rj : ℝ, 1 < Rj ∧ ∀ (b : Bool) (s t : ℝ), Rj ≤ s →
      ‖g.old j b (s, t)‖ < η ∧
      @dist (g.D.S.P.T × I.X) mTX.toDist
        ((g.c.endPt 0 j b (plane s t)).val, g.u 0 (g.c.endPt 0 j b (plane s t)))
        ((g.c.pair 0 j 0).val, g.node j) < δ := by
    intro j
    have hpair0 : ContinuousOn (fun z : ℂ × ℂ => (g.c.pair 0 j z).val) (ann 0 2) :=
      (pair_continuousOn hg j).comp (continuous_const.prod_mk continuous_id).continuousOn
        (fun z hz => ⟨zero_mem_Omega hg, hz⟩)
    have hpair0_sub : ContinuousOn (fun z : ℂ × ℂ => g.c.pair 0 j z) (ann 0 2) :=
      continuousOn_iff_continuous_restrict.2
        ((continuousOn_iff_continuous_restrict.1 hpair0).subtype_mk _)
    have hu0_pair : ContinuousOn (fun z : ℂ × ℂ => g.u 0 (g.c.pair 0 j z)) (ann 0 2) :=
      (continuous_u0 hg).comp_continuousOn hpair0_sub
    have hgraph_cont : @ContinuousOn (ℂ × ℂ) (g.D.S.P.T × I.X) _
        mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (fun z => ((g.c.pair 0 j z).val, g.u 0 (g.c.pair 0 j z))) (ann 0 2) := by
      rw [g.D.S.input.graphMetric.compatible]
      exact hpair0.prod hu0_pair
    have h0ann : (0 : ℂ × ℂ) ∈ ann 0 2 := by simp [ann]
    obtain ⟨ρ₁, hρ₁, hball1⟩ :=
      @Metric.continuousWithinAt_iff (ℂ × ℂ) (g.D.S.P.T × I.X) _ mTX.toPseudoMetricSpace _ _ _
        |>.1 (hgraph_cont 0 h0ann) δ hδ
    have hlog_at : ContinuousAt (fun x : I.X => g.tube.log (g.node j) x) (g.u 0 (g.c.pair 0 j 0)) := by
      have hopen : IsOpen {x : I.X | (g.node j, x) ∈ g.tube.target} :=
        hg.2.2.2.1.2.1.preimage (continuous_const.prod_mk continuous_id)
      have hmem : g.node j ∈ {x : I.X | (g.node j, x) ∈ g.tube.target} := by
        have h0 := hg.2.2.2.1.2.2.2.2.2.1 (g.node j)
        have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ h0.1).1
        simpa [h0.2.1] using h1
      exact (continuousOn_tube_log_fixed hg (g.node j)).continuousAt (hopen.mem_nhds hmem)
    have hlog_pair : ContinuousWithinAt (fun z : ℂ × ℂ => g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j z)))
        (ann 0 2) 0 :=
      ContinuousAt.comp_continuousWithinAt (f := fun z => g.u 0 (g.c.pair 0 j z))
        (g := fun x => g.tube.log (g.node j) x) hlog_at (hu0_pair 0 h0ann)
    obtain ⟨ρ₂, hρ₂, hball2⟩ := Metric.continuousWithinAt_iff.1 hlog_pair η hη
    let ρ := min (min ρ₁ ρ₂) 1
    have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) zero_lt_one
    let Rj := max (-Real.log ρ + 1) 2
    refine ⟨Rj, by exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right _ _), ?_⟩
    intro b s t hs
    have hs_pos : 0 ≤ s := by linarith [le_max_right (-Real.log ρ + 1) 2]
    have hwide : plane s t ∈ wide (0 : ℂ) := ⟨by simp only [plane_one]; linarith, Or.inl rfl⟩
    have hend : g.c.endPt 0 j b (plane s t) = g.c.pair 0 j (box 0 b (plane s t)) :=
      ((hg.2.2.1.2 0 (zero_mem_Omega hg)).2.2 j |>.2.2.2 b).2 (plane s t) hwide |>.1
    have hnorm_box : ‖box 0 b (plane s t)‖ < ρ := by
      have hle := norm_box_le_of_ge (a := 0) (b := b) (y := plane s t) (R := Rj) hs (Or.inl rfl)
      have hlt : Real.exp (-Rj) < ρ := by
        have h1 : -Rj < Real.log ρ := by
          have : -Real.log ρ + 1 ≤ Rj := le_max_left _ _
          linarith
        calc Real.exp (-Rj) < Real.exp (Real.log ρ) := Real.exp_lt_exp.2 h1
          _ = ρ := Real.exp_log hρ
      exact lt_of_le_of_lt hle hlt
    have hnd : ‖disc (plane s t)‖ < 2 := by
      rw [norm_disc, plane_one]
      have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hann_mem : box 0 b (plane s t) ∈ ann 0 2 := by
      cases b <;> simp only [box, Bool.false_eq_true, ↓reduceIte, zero_div, ann, Set.mem_setOf_eq,
        mul_zero, zero_mul, norm_zero, true_and]
      · exact ⟨by norm_num, hnd⟩
      · exact ⟨hnd, by norm_num⟩
    have hdist0 : dist (box 0 b (plane s t)) 0 < ρ := by simpa [dist_zero_right] using hnorm_box
    constructor
    · unfold G.old
      rw [hend]
      have h2 := hball2 hann_mem (hdist0.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      simpa [tube_log_self hg, dist_zero_right] using h2
    · rw [hend]
      exact hball1 hann_mem (hdist0.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  choose Rj hRj_gt hRj using hfor_j
  by_cases hN : Nonempty (Fin g.D.N)
  · have hFne : (Finset.univ : Finset (Fin g.D.N)).Nonempty := Finset.univ_nonempty
    let R := Finset.univ.sup' hFne Rj
    refine ⟨R, ?_, fun j b s t hs => hRj j b s t (le_trans (Finset.le_sup' Rj (Finset.mem_univ j)) hs)⟩
    obtain ⟨j₀⟩ := hN
    exact lt_of_lt_of_le (hRj_gt j₀) (Finset.le_sup' Rj (Finset.mem_univ j₀))
  · exact ⟨2, by norm_num, fun j => (hN ⟨j⟩).elim⟩

end NodeAsymptotics

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
