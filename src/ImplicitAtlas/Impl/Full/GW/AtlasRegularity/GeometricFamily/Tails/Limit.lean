import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph

/-!
# Limits of points along a sequence of parameters tending to the centre

For a sequence of parameters tending to zero and points on the corresponding fibres, the
preglued map has, along every ultrafilter, the same limit as the central map at the limit point.
Together with the graph topology this shows that the actual solutions are uniformly close to the
preglued maps.
-/

noncomputable section

open Set Filter Metric Bundle
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

/-! ### Elementary plane and annulus facts -/

/-- The end coordinate of a nonzero complex number. -/
def yc (c : ℂ) : PlaneCoord := plane (-Real.log ‖c‖) (-Complex.arg c / (2 * Real.pi))

theorem yc_zero (c : ℂ) : yc c 0 = -Complex.arg c / (2 * Real.pi) := by simp [yc, plane]

theorem yc_one (c : ℂ) : yc c 1 = -Real.log ‖c‖ := by simp [yc, plane]

theorem plane_eta (y : PlaneCoord) : plane (y 1) (y 0) = y := by
  ext i; fin_cases i <;> simp [plane]

theorem disc_yc {c : ℂ} (hc : c ≠ 0) : disc (yc c) = c := by
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h3 : 2 * Real.pi * (-Complex.arg c / (2 * Real.pi)) = -Complex.arg c := by
    have := Real.pi_ne_zero; field_simp; ring
  apply Complex.ext
  · show Real.exp (-(yc c 1)) * Real.cos (2 * Real.pi * yc c 0) = c.re
    rw [yc_zero, yc_one, h3, neg_neg, Real.exp_log hn, Real.cos_neg, Complex.norm_eq_abs]
    exact Complex.abs_mul_cos_arg c
  · show -(Real.exp (-(yc c 1)) * Real.sin (2 * Real.pi * yc c 0)) = c.im
    rw [yc_zero, yc_one, h3, neg_neg, Real.exp_log hn, Real.sin_neg, mul_neg, neg_neg,
      Complex.norm_eq_abs]
    exact Complex.abs_mul_sin_arg c

/-- A point of one of the two central branches. -/
def side (b : Bool) (c : ℂ) : ℂ × ℂ := if b then (c, 0) else (0, c)

/-- The coordinate of branch `b`. -/
def sel (b : Bool) (w : ℂ × ℂ) : ℂ := if b then w.1 else w.2

/-- The other coordinate. -/
def osel (b : Bool) (w : ℂ × ℂ) : ℂ := if b then w.2 else w.1

theorem continuous_side (b : Bool) : Continuous (side b) := by
  cases b
  · exact continuous_const.prod_mk continuous_id
  · exact continuous_id.prod_mk continuous_const

theorem side_zero (b : Bool) : side b 0 = 0 := by
  cases b <;> rfl

theorem side_mem (b : Bool) {c : ℂ} (hc : ‖c‖ ≤ 1) : side b c ∈ ann 0 2 := by
  have h2 : ‖c‖ < 2 := hc.trans_lt one_lt_two
  have h0 : ‖(0 : ℂ)‖ < 2 := by rw [norm_zero]; exact two_pos
  cases b
  · exact ⟨zero_mul _, h0, h2⟩
  · exact ⟨mul_zero _, h2, h0⟩

theorem exists_sel {w : ℂ × ℂ} (hw : w ≠ 0) :
    ∃ b : Bool, sel b w ≠ 0 ∧ ‖osel b w‖ ≤ ‖sel b w‖ := by
  rcases le_total ‖w.2‖ ‖w.1‖ with h | h
  · refine ⟨true, fun h0 => hw ?_, h⟩
    have h1 : w.1 = 0 := h0
    rw [h1, norm_zero, norm_le_zero_iff] at h
    exact Prod.ext h1 h
  · refine ⟨false, fun h0 => hw ?_, h⟩
    have h2 : w.2 = 0 := h0
    rw [h2, norm_zero, norm_le_zero_iff] at h
    exact Prod.ext h h2

theorem box_yc {a : ℂ} {b : Bool} {w : ℂ × ℂ} (hw : w.1 * w.2 = a) (hc : sel b w ≠ 0) :
    box a b (yc (sel b w)) = w := by
  subst hw
  cases b
  · have hc' : w.2 ≠ 0 := hc
    show box (w.1 * w.2) false (yc w.2) = w
    simp [box, disc_yc hc', mul_div_cancel_right₀ _ hc']
  · have hc' : w.1 ≠ 0 := hc
    show box (w.1 * w.2) true (yc w.1) = w
    simp [box, disc_yc hc', mul_div_cancel_left₀ _ hc']

theorem ultra_exists {α β : Type*} [Finite β] (U : Ultrafilter α) {P : β → α → Prop}
    (h : ∀ᶠ x in (U : Filter α), ∃ b, P b x) : ∃ b, ∀ᶠ x in (U : Filter α), P b x := by
  by_contra hc
  have h' : ∀ b, ∀ᶠ x in (U : Filter α), ¬ P b x := fun b =>
    Ultrafilter.eventually_not.2 (not_exists.1 hc b)
  obtain ⟨x, ⟨b, hb⟩, hx⟩ := (h.and (eventually_all.2 h')).exists
  exact hx b hb

/-! ### The local addition -/

theorem tube_zero {I : Context} (T : Tube I) (hT : T.Good) (x : I.X) :
    T.exp x 0 = x ∧ (x, x) ∈ T.target ∧ T.log x x = 0 := by
  letI := I.J.ac.manifold
  obtain ⟨-, -, -, -, -, hzero, hsrc, -⟩ := hT
  have h := hsrc (⟨x, (0 : I.V)⟩ : I.TX) (hzero x).1
  have e : T.exp x 0 = x := (hzero x).2.1
  change (x, T.exp x 0) ∈ T.target ∧ T.log x (T.exp x 0) = (0 : I.V) at h
  rw [e] at h
  exact ⟨e, h⟩

theorem tube_tgt {I : Context} (T : Tube I) (hT : T.Good) {x y : I.X} (h : (x, y) ∈ T.target) :
    T.exp x (T.log x y) = y := by
  letI := I.J.ac.manifold
  obtain ⟨-, -, -, -, -, -, -, htgt⟩ := hT
  exact (htgt x y h).2.2.1

theorem continuousAt_exp {I : Context} (T : Tube I) (hT : T.Good) (x : I.X) :
    ContinuousAt (T.exp x) (0 : I.V) := by
  letI := I.J.ac.manifold
  obtain ⟨hso, -, hexp, -, -, hzero, -⟩ := hT
  have hc : ContinuousAt (fun t : I.TX => T.exp t.1 t.2) (⟨x, (0 : I.V)⟩ : I.TX) :=
    hexp.continuousOn.continuousAt (hso.mem_nhds (hzero x).1)
  have hm : Continuous (fun v : I.V => (⟨x, v⟩ : I.TX)) :=
    FiberBundle.continuous_totalSpaceMk I.V (TangentSpace 𝓘(ℝ, I.V)) x
  exact ContinuousAt.comp (g := fun t : I.TX => T.exp t.1 t.2) hc hm.continuousAt

theorem continuousOn_log {I : Context} (T : Tube I) (hT : T.Good) (x : I.X) :
    ContinuousOn (T.log x) {y | (x, y) ∈ T.target} := by
  letI := I.J.ac.manifold
  obtain ⟨-, -, -, hlog, -⟩ := hT
  have h1 : ContinuousOn (fun y : I.X => (⟨x, T.log x y⟩ : I.TX)) {y | (x, y) ∈ T.target} :=
    hlog.continuousOn.comp (continuous_const.prod_mk continuous_id).continuousOn
      (fun y hy => hy)
  exact (FiberBundle.totalSpaceMk_isInducing I.V (TangentSpace 𝓘(ℝ, I.V)) x).continuousOn_iff.2 h1

/-! ### The central data -/

section

variable {I : Context} {g : G I}

theorem zero_mem_dom (hg : g.Good) : (0 : g.D.P) ∈ g.D.Ω := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hg.1
  exact h

theorem isOpen_dom (hg : g.Good) : IsOpen g.D.Ω := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hg.1
  exact h

theorem base_zero (hg : g.Good) : g.D.base 0 = g.D.S.s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hg.1
  exact h

theorem center_moduli (hg : g.Good) : g.D.S.center.IsModuliPoint g.D.S.input := by
  obtain ⟨-, -, -, -, -, h, -⟩ := hg.1
  exact h ▸ g.D.origin.val.property

theorem center_continuous (hg : g.Good) : Continuous g.D.S.center.map := by
  obtain ⟨_, hsm, -⟩ := center_moduli hg
  exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph.continuous_map
    g.D.S.center hsm

theorem continuous_u0 (hg : g.Good) : Continuous (g.u 0) := by
  have hb : g.D.base 0 = g.D.S.s := base_zero hg
  have hmem : ∀ q : g.D.C 0, q.val ∈ g.D.S.P.F.fibre g.D.S.s := fun q => by
    rw [← hb]; exact q.2
  have h : g.u 0 = fun q => g.D.S.center.map ⟨q.val, hmem q⟩ :=
    funext fun q => hg.2.2.2.2.1.1 ⟨q.val, hmem q⟩ q rfl
  rw [h]
  exact (center_continuous hg).comp (continuous_subtype_val.subtype_mk _)

theorem continuousOn_pair0 (hg : g.Good) (j : Fin g.D.N) :
    ContinuousOn (g.c.pair 0 j) (ann 0 2) := by
  have h := (hg.2.2.1.1 j).2.continuousOn
  have h1 : ContinuousOn (fun z : ℂ × ℂ => (g.c.pair 0 j z).val) (ann 0 2) :=
    h.comp (continuous_const.prod_mk continuous_id).continuousOn
      (fun z hz => ⟨zero_mem_dom hg, hz⟩)
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.2 h1

theorem continuousOn_sideVal (hg : g.Good) (j : Fin g.D.N) (b : Bool) :
    ContinuousOn (fun c => g.u 0 (g.c.pair 0 j (side b c))) (closedBall (0 : ℂ) 1) :=
  (continuous_u0 hg).comp_continuousOn
    ((continuousOn_pair0 hg j).comp (continuous_side b).continuousOn
      (fun _ hc => side_mem b (mem_closedBall_zero_iff.1 hc)))

theorem central_endPt (hg : g.Good) (j : Fin g.D.N) (b : Bool) {c : ℂ} (hc0 : c ≠ 0)
    (hc : ‖c‖ ≤ 1) : g.c.endPt 0 j b (yc c) = g.c.pair 0 j (side b c) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := zero_mem_dom hg
  have ha : (0 : g.D.P).1 j = 0 := rfl
  have hy : yc c ∈ wide ((0 : g.D.P).1 j) := by
    refine ⟨?_, Or.inl ha⟩
    rw [yc_one]
    have := Real.log_nonpos (norm_nonneg c) hc
    linarith
  have h := ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b).2 (yc c) hy).1
  have hbox : box ((0 : g.D.P).1 j) b (yc c) = side b c := by
    rw [ha]
    cases b <;> simp [box, side, disc_yc hc0]
  rw [hbox] at h
  exact h

/-- The central map near the node, written in the local addition. -/
def chartF (g : G I) (j : Fin g.D.N) (b : Bool) (c : ℂ) : I.V :=
  g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (side b c)))

theorem target_side (hg : g.Good) (j : Fin g.D.N) (b : Bool) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    (g.node j, g.u 0 (g.c.pair 0 j (side b c))) ∈ g.tube.target := by
  by_cases hc0 : c = 0
  · rw [hc0, side_zero]
    exact (tube_zero g.tube hg.2.2.2.1 _).2.1
  · have h0 : (0 : g.D.P) ∈ g.D.Ω := zero_mem_dom hg
    have hvalid : valid ((0 : g.D.P).1 j) (yc c 1) := by
      refine ⟨?_, Or.inl rfl⟩
      rw [yc_one]
      have := Real.log_nonpos (norm_nonneg c) hc
      linarith
    have h := (((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 b (yc c) hvalid).2.2
    have h' := (((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 b (yc c) hvalid)
    have hu : g.u 0 (g.c.endPt 0 j b (yc c)) = g.u 0 (g.c.pair 0 j (side b c)) := by
      rw [central_endPt hg j b hc0 hc]
    letI := I.J.ac.manifold
    have htube := hg.2.2.2.1
    obtain ⟨-, -, -, -, -, -, hsrc, -⟩ := htube
    have h2 := (hsrc _ h'.2.1).1
    change (g.node j, g.tube.exp (g.node j) (g.flat 0 j b (yc c 1, yc c 0))) ∈ g.tube.target at h2
    have h3 : g.u 0 (g.c.endPt 0 j b (yc c))
        = g.tube.exp (g.node j) (g.flat 0 j b (yc c 1, yc c 0)) := h'.1
    rwa [← h3, hu] at h2

theorem chartF_zero (hg : g.Good) (j : Fin g.D.N) (b : Bool) : chartF g j b 0 = 0 := by
  unfold chartF
  rw [side_zero]
  exact (tube_zero g.tube hg.2.2.2.1 (g.node j)).2.2

theorem tendsto_chartF (hg : g.Good) (j : Fin g.D.N) (b : Bool) {α : Type*} {l : Filter α}
    {c : α → ℂ} (hc : Tendsto c l (𝓝 0)) : Tendsto (fun i => chartF g j b (c i)) l (𝓝 0) := by
  have hcont : ContinuousOn (chartF g j b) (closedBall (0 : ℂ) 1) :=
    (continuousOn_log g.tube hg.2.2.2.1 (g.node j)).comp (continuousOn_sideVal hg j b)
      (fun c hc => target_side hg j b (mem_closedBall_zero_iff.1 hc))
  have h0 : ContinuousAt (chartF g j b) 0 := hcont.continuousAt (closedBall_mem_nhds 0 one_pos)
  have h := h0.tendsto.comp hc
  rwa [chartF_zero hg] at h

/-! ### The preglued map on the neck -/

theorem flat_eq_smul (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (q : ℝ × ℝ)
    (hq : p.1 j ≠ 0 → q.1 ≤ 5 * length (p.1 j)) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧ g.flat p j b q = κ • g.old j b q ∧
      ((p.1 j = 0 ∨ q.1 ≤ length (p.1 j) - 1) → κ = 1) := by
  by_cases ha : p.1 j = 0
  · refine ⟨1, zero_le_one, le_rfl, ?_, fun _ => rfl⟩
    rw [one_smul]
    exact if_pos ha
  · have hflat : g.flat p j b q = pregluedBubbleMap g.blend.χ (length (p.1 j)) (twist (p.1 j))
        (g.old j b) (g.old j (!b)) q := if_neg ha
    rw [hflat]
    unfold pregluedBubbleMap
    by_cases h1 : q.1 ≤ length (p.1 j) - 1
    · refine ⟨1, zero_le_one, le_rfl, ?_, fun _ => rfl⟩
      rw [if_pos h1, one_smul]
    by_cases h2 : q.1 ≤ length (p.1 j)
    · refine ⟨g.blend.χ (length (p.1 j) - q.1), g.blend.nonneg _, g.blend.le_one _, ?_, ?_⟩
      · rw [if_neg h1, if_pos h2]; rfl
      · rintro (h | h); exacts [absurd h ha, absurd h h1]
    refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩
    · rw [if_neg h1, if_neg h2, if_pos (hq ha), zero_smul]
    · rintro (h | h); exacts [absurd h ha, absurd h h1]

/-- On the neck the preglued map is the central branch, cut off by a factor in `[0, 1]`. -/
theorem neck_point (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    {w : ℂ × ℂ} (hw : w ∈ ann (p.1 j) (Real.exp (-1/4))) (hc0 : sel b w ≠ 0)
    (hle : ‖osel b w‖ ≤ ‖sel b w‖) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧
      (⟨g.node j, κ • chartF g j b (sel b w)⟩ : I.TX) ∈ g.tube.source ∧
      g.u p (g.c.pair p j w) = g.tube.exp (g.node j) (κ • chartF g j b (sel b w)) ∧
      ((p.1 j = 0 ∨ -Real.log ‖sel b w‖ ≤ length (p.1 j) - 1) → κ = 1) := by
  have hcn : ‖sel b w‖ < Real.exp (-1/4) := by
    cases b
    exacts [hw.2.2, hw.2.1]
  have hc1 : ‖sel b w‖ < 1 := hcn.trans (by rw [Real.exp_lt_one_iff]; norm_num)
  have hcp : 0 < ‖sel b w‖ := norm_pos_iff.2 hc0
  have hs : 1/4 < -Real.log ‖sel b w‖ := by
    have h := Real.log_lt_log hcp hcn
    rw [Real.log_exp] at h
    linarith
  have hnorm : ‖p.1 j‖ = ‖sel b w‖ * ‖osel b w‖ := by
    rw [← hw.1, norm_mul]
    cases b
    exacts [mul_comm _ _, rfl]
  have hL : p.1 j ≠ 0 → -Real.log ‖sel b w‖ ≤ 3 * length (p.1 j) := by
    intro ha
    have hap : 0 < ‖p.1 j‖ := norm_pos_iff.2 ha
    have h2 : ‖p.1 j‖ ≤ ‖sel b w‖ ^ 2 := by
      rw [hnorm, sq]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    have h3 := Real.log_le_log hap h2
    rw [Real.log_pow] at h3
    push_cast at h3
    unfold length
    linarith
  have hN := (hg.2.2.1.2 p hp).2.2 j
  have h4 : p.1 j ≠ 0 → 4 < length (p.1 j) := hN.1
  have hwide : yc (sel b w) ∈ wide (p.1 j) := by
    refine ⟨by rw [yc_one]; linarith, ?_⟩
    by_cases ha : p.1 j = 0
    · exact Or.inl ha
    · refine Or.inr ?_
      rw [yc_one]
      have := h4 ha
      have := hL ha
      linarith
  have hcyl := ((hN.2.2.2 b).2 (yc (sel b w)) hwide).1
  rw [box_yc hw.1 hc0] at hcyl
  have hvalid : valid (p.1 j) (yc (sel b w) 1) := by
    rw [yc_one]
    refine ⟨by linarith, ?_⟩
    by_cases ha : p.1 j = 0
    · exact Or.inl ha
    · refine Or.inr ?_
      have := h4 ha
      have := hL ha
      linarith
  have hP := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b (yc (sel b w)) hvalid
  have hx : g.u p (g.c.endPt p j b (yc (sel b w)))
      = g.tube.exp (g.node j) (g.flat p j b (yc (sel b w) 1, yc (sel b w) 0)) := hP.1
  have hsrc : (⟨g.node j, g.flat p j b (yc (sel b w) 1, yc (sel b w) 0)⟩ : I.TX)
      ∈ g.tube.source := hP.2.1
  obtain ⟨κ, hκ0, hκ1, hflat, hκ⟩ := flat_eq_smul g p j b (yc (sel b w) 1, yc (sel b w) 0)
    (fun ha => by
      show yc (sel b w) 1 ≤ 5 * length (p.1 j)
      rw [yc_one]
      have := h4 ha
      have := hL ha
      linarith)
  have hold : g.old j b (yc (sel b w) 1, yc (sel b w) 0) = chartF g j b (sel b w) := by
    show g.tube.log (g.node j)
      (g.u 0 (g.c.endPt 0 j b (plane (yc (sel b w) 1) (yc (sel b w) 0)))) = _
    rw [plane_eta, central_endPt hg j b hc0 hc1.le]
    rfl
  rw [hflat, hold] at hx hsrc
  rw [hcyl] at hx
  refine ⟨κ, hκ0, hκ1, hsrc, hx, fun h => hκ (h.imp id fun h => ?_)⟩
  show yc (sel b w) 1 ≤ length (p.1 j) - 1
  rw [yc_one]
  exact h

/-! ### Limits of points -/

set_option maxHeartbeats 1000000 in
theorem limit_disk (hg : g.Good) (p : ℕ → g.D.P) (U : Ultrafilter ℕ)
    (hp : Tendsto p U (𝓝 0)) (hΩ : ∀ᶠ i in (U : Filter ℕ), p i ∈ g.D.Ω) (q : ∀ i, g.D.C (p i))
    (h : ∀ᶠ i in (U : Filter ℕ), q i ∉ g.c.middle (p i) (Real.exp (-1/4))) :
    ∃ q0 : g.D.C 0, Tendsto (fun i => (q i).val) U (𝓝 q0.val) ∧
      Tendsto (fun i => g.u (p i) (q i)) U (𝓝 (g.u 0 q0)) := by
  have hdisk : ∀ᶠ i in (U : Filter ℕ), ∃ l : Fin g.c.m, q i ∈ g.c.pos (p i) l '' disk 1 := by
    filter_upwards [h, hΩ] with i hi hpi
    exact (hg.2.1.2 (p i) hpi).2.1 hi
  obtain ⟨l, hl⟩ := ultra_exists U hdisk
  have hz : ∀ i, ∃ z : PlaneCoord, z ∈ closedBall (0 : PlaneCoord) 1 ∧
      (q i ∈ g.c.pos (p i) l '' disk 1 → g.c.pos (p i) l z = q i) := by
    intro i
    by_cases hi : q i ∈ g.c.pos (p i) l '' disk 1
    · obtain ⟨z, hz, e⟩ := hi
      exact ⟨z, ball_subset_closedBall hz, fun _ => e⟩
    · exact ⟨0, mem_closedBall_self zero_le_one, fun h' => absurd h' hi⟩
  choose z hz1 hz2 using hz
  obtain ⟨z0, hz0, hzlim⟩ := (isCompact_closedBall (0 : PlaneCoord) 1).ultrafilter_le_nhds
    (U.map z) (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hz1)))
  have hzt : Tendsto z U (𝓝 z0) := hzlim
  have hzD : ∀ i, z i ∈ disk 2 := fun i => closedBall_subset_ball one_lt_two (hz1 i)
  have hmem : ((0 : g.D.P), z0) ∈ g.D.Ω ×ˢ disk 2 :=
    ⟨zero_mem_dom hg, closedBall_subset_ball one_lt_two hz0⟩
  have hfc : ContinuousOn (g.c.fromDisk l) (g.D.Ω ×ˢ disk 2) := by
    obtain ⟨-, -, hf, -⟩ := hg.2.1.1 l
    exact hf.continuousOn
  have hopen : IsOpen (g.D.Ω ×ˢ disk 2) := (isOpen_dom hg).prod isOpen_ball
  have hat := (hfc.continuousAt (hopen.mem_nhds hmem)).tendsto
  have hf := hat.comp (hp.prod_mk_nhds hzt)
  have hpos0 : Tendsto (fun i => g.c.pos 0 l (z i)) U (𝓝 (g.c.pos 0 l z0)) := by
    rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun i => ((0 : g.D.P), z i)) U (𝓝 ((0 : g.D.P), z0)) :=
      tendsto_const_nhds.prod_mk_nhds hzt
    have h1 : Tendsto (fun i => g.c.fromDisk l ((0 : g.D.P), z i)) U
        (𝓝 (g.c.fromDisk l ((0 : g.D.P), z0))) :=
      Tendsto.comp (g := g.c.fromDisk l) (f := fun i => ((0 : g.D.P), z i)) hat h0
    exact h1
  refine ⟨g.c.pos 0 l z0, ?_, ?_⟩
  · refine hf.congr' ?_
    filter_upwards [hl] with i hi
    exact congrArg Subtype.val (hz2 i hi)
  · have hu := ((continuous_u0 hg).tendsto _).comp hpos0
    refine hu.congr' ?_
    filter_upwards [hl, hΩ] with i hi hpi
    show g.u 0 (g.c.pos 0 l (z i)) = g.u (p i) (q i)
    rw [← hz2 i hi]
    exact (((hg.2.2.2.2.1.2.2 (p i) hpi).2.1) l (z i) (hzD i)).symm

set_option maxHeartbeats 1000000 in
theorem limit_neck (hg : g.Good) (p : ℕ → g.D.P) (U : Ultrafilter ℕ)
    (hp : Tendsto p U (𝓝 0)) (hΩ : ∀ᶠ i in (U : Filter ℕ), p i ∈ g.D.Ω) (q : ∀ i, g.D.C (p i))
    (h : ∀ᶠ i in (U : Filter ℕ), q i ∈ g.c.middle (p i) (Real.exp (-1/4))) :
    ∃ q0 : g.D.C 0, Tendsto (fun i => (q i).val) U (𝓝 q0.val) ∧
      Tendsto (fun i => g.u (p i) (q i)) U (𝓝 (g.u 0 q0)) := by
  obtain ⟨j, hj⟩ := ultra_exists U (show ∀ᶠ i in (U : Filter ℕ), ∃ j : Fin g.D.N,
    q i ∈ g.c.pair (p i) j '' ann ((p i).1 j) (Real.exp (-1/4)) from h)
  have hr1 : Real.exp (-1/4) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have hw : ∀ i, ∃ w : ℂ × ℂ, ‖w‖ ≤ Real.exp (-1/4) ∧
      (q i ∈ g.c.pair (p i) j '' ann ((p i).1 j) (Real.exp (-1/4)) →
        w ∈ ann ((p i).1 j) (Real.exp (-1/4)) ∧ g.c.pair (p i) j w = q i) := by
    intro i
    by_cases hi : q i ∈ g.c.pair (p i) j '' ann ((p i).1 j) (Real.exp (-1/4))
    · obtain ⟨w, hw, e⟩ := hi
      exact ⟨w, norm_prod_le_iff.2 ⟨hw.2.1.le, hw.2.2.le⟩, fun _ => ⟨hw, e⟩⟩
    · exact ⟨0, by rw [norm_zero]; exact (Real.exp_pos _).le, fun h' => absurd h' hi⟩
  choose w hw1 hw2 using hw
  obtain ⟨w0, hw0, hwlim⟩ :=
    (isCompact_closedBall (0 : ℂ × ℂ) (Real.exp (-1/4))).ultrafilter_le_nhds (U.map w)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun i =>
        mem_closedBall_zero_iff.2 (hw1 i))))
  have hwt : Tendsto w U (𝓝 w0) := hwlim
  have ha : Tendsto (fun i => (p i).1 j) U (𝓝 0) :=
    (((continuous_apply j).comp continuous_fst).tendsto (0 : g.D.P)).comp hp
  have hww : ∀ᶠ i in (U : Filter ℕ),
      w i ∈ ann ((p i).1 j) (Real.exp (-1/4)) ∧ g.c.pair (p i) j (w i) = q i :=
    hj.mono fun i hi => hw2 i hi
  have hprod : w0.1 * w0.2 = 0 := by
    have h1 : Tendsto (fun i => (w i).1 * (w i).2) U (𝓝 (w0.1 * w0.2)) :=
      hwt.fst_nhds.mul hwt.snd_nhds
    have h2 : Tendsto (fun i => (w i).1 * (w i).2) U (𝓝 0) :=
      ha.congr' (hww.mono fun i hi => hi.1.1.symm)
    exact tendsto_nhds_unique h1 h2
  have hw0n : ‖w0‖ ≤ Real.exp (-1/4) := mem_closedBall_zero_iff.1 hw0
  have h12 : Real.exp (-1/4) < 2 := hr1.trans one_lt_two
  have hmem0 : w0 ∈ ann (0 : ℂ) 2 :=
    ⟨hprod, (norm_prod_le_iff.1 hw0n).1.trans_lt h12, (norm_prod_le_iff.1 hw0n).2.trans_lt h12⟩
  have hS : Tendsto (fun i => (p i, w i)) U
      (𝓝[{t : g.D.P × (ℂ × ℂ) | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 2}] (0, w0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hp.prod_mk_nhds hwt, ?_⟩
    filter_upwards [hww, hΩ] with i hi hpi
    exact ⟨hpi, hi.1.1, hi.1.2.1.trans h12, hi.1.2.2.trans h12⟩
  have hval : Tendsto (fun i => (q i).val) U (𝓝 (g.c.pair 0 j w0).val) := by
    have h3 := ((hg.2.2.1.1 j).2.continuousOn (0, w0) ⟨zero_mem_dom hg, hmem0⟩).tendsto.comp hS
    exact h3.congr' (hww.mono fun i hi => congrArg Subtype.val hi.2)
  refine ⟨g.c.pair 0 j w0, hval, ?_⟩
  by_cases h00 : w0 = 0
  · subst h00
    have hv : ∀ᶠ i in (U : Filter ℕ), ∃ v : I.V,
        g.u (p i) (q i) = g.tube.exp (g.node j) v ∧
        ‖v‖ ≤ ‖chartF g j true (w i).1‖ + ‖chartF g j false (w i).2‖ := by
      filter_upwards [hww, hΩ] with i hi hpi
      rw [← hi.2]
      by_cases hw00 : w i = 0
      · have ha0 : (p i).1 j = 0 := by rw [← hi.1.1, hw00]; exact mul_zero _
        refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
        rw [hw00, (tube_zero g.tube hg.2.2.2.1 (g.node j)).1]
        exact ((hg.2.2.2.2.1.2.2 (p i) hpi).2.2.2 j).1 ha0
      · obtain ⟨b, hb0, hble⟩ := exists_sel hw00
        obtain ⟨κ, hκ0, hκ1, -, he, -⟩ := neck_point hg hpi j b hi.1 hb0 hble
        refine ⟨κ • chartF g j b (sel b (w i)), he, ?_⟩
        rw [norm_smul, Real.norm_of_nonneg hκ0]
        refine (mul_le_of_le_one_left (norm_nonneg _) hκ1).trans ?_
        cases b
        · exact le_add_of_nonneg_left (norm_nonneg _)
        · exact le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨v, hv⟩ := Filter.skolem.1 hv
    have hbound : Tendsto (fun i => ‖chartF g j true (w i).1‖ + ‖chartF g j false (w i).2‖)
        U (𝓝 0) := by
      have h1 := (tendsto_chartF hg j true (c := fun i => (w i).1) hwt.fst_nhds).norm
      have h2 := (tendsto_chartF hg j false (c := fun i => (w i).2) hwt.snd_nhds).norm
      have h12 := h1.add h2
      rwa [norm_zero, add_zero] at h12
    have hv0 : Tendsto v U (𝓝 0) := squeeze_zero_norm' (hv.mono fun i hi => hi.2) hbound
    have hexp := (continuousAt_exp g.tube hg.2.2.2.1 (g.node j)).tendsto.comp hv0
    rw [(tube_zero g.tube hg.2.2.2.1 (g.node j)).1] at hexp
    exact hexp.congr' (hv.mono fun i hi => hi.1.symm)
  · obtain ⟨b, hb0, -⟩ := exists_sel h00
    have hos : osel b w0 = 0 := by
      have h0 : sel b w0 * osel b w0 = 0 := by
        cases b
        exacts [(mul_comm _ _).trans hprod, hprod]
      exact (mul_eq_zero.1 h0).resolve_left hb0
    have hside : side b (sel b w0) = w0 := by
      cases b
      · exact Prod.ext (show (0 : ℂ) = w0.1 from hos.symm) rfl
      · exact Prod.ext rfl (show (0 : ℂ) = w0.2 from hos.symm)
    have hct : Tendsto (fun i => sel b (w i)) U (𝓝 (sel b w0)) := by
      cases b
      exacts [hwt.snd_nhds, hwt.fst_nhds]
    have hot : Tendsto (fun i => osel b (w i)) U (𝓝 0) := by
      have h0 : Tendsto (fun i => osel b (w i)) U (𝓝 (osel b w0)) := by
        cases b
        exacts [hwt.fst_nhds, hwt.snd_nhds]
      rwa [hos] at h0
    have hbound : ∀ i, ‖sel b (w i)‖ ≤ 1 := fun i => by
      have h0 := norm_prod_le_iff.1 (hw1 i)
      cases b
      exacts [h0.2.trans hr1.le, h0.1.trans hr1.le]
    have hc1 : ‖sel b w0‖ ≤ 1 := by
      have h0 := norm_prod_le_iff.1 hw0n
      cases b
      exacts [h0.2.trans hr1.le, h0.1.trans hr1.le]
    have hcp : 0 < ‖sel b w0‖ := norm_pos_iff.2 hb0
    have hne : ∀ᶠ i in (U : Filter ℕ), sel b (w i) ≠ 0 := hct.eventually_ne hb0
    have hlec : ∀ᶠ i in (U : Filter ℕ), ‖osel b (w i)‖ ≤ ‖sel b (w i)‖ := by
      have h1 := hct.norm.sub hot.norm
      rw [norm_zero, sub_zero] at h1
      exact (h1.eventually_const_lt hcp).mono fun i hi => by linarith
    have hdeep : ∀ᶠ i in (U : Filter ℕ),
        (p i).1 j = 0 ∨ -Real.log ‖sel b (w i)‖ ≤ length ((p i).1 j) - 1 := by
      have hlog : Tendsto (fun i => -Real.log ‖sel b (w i)‖) U (𝓝 (-Real.log ‖sel b w0‖)) :=
        (hct.norm.log hcp.ne').neg
      have h1 : ∀ᶠ i in (U : Filter ℕ),
          -Real.log ‖sel b (w i)‖ < -Real.log ‖sel b w0‖ + 1 :=
        hlog.eventually_lt_const (by linarith)
      have h2 : ∀ᶠ i in (U : Filter ℕ),
          ‖(p i).1 j‖ < Real.exp (-6 * (-Real.log ‖sel b w0‖ + 2)) := by
        have h0 := ha.norm
        rw [norm_zero] at h0
        exact h0.eventually_lt_const (Real.exp_pos _)
      filter_upwards [h1, h2] with i h1 h2
      by_cases hai : (p i).1 j = 0
      · exact Or.inl hai
      · refine Or.inr ?_
        have h3 := Real.log_lt_log (norm_pos_iff.2 hai) h2
        rw [Real.log_exp] at h3
        unfold length
        linarith
    have hG : Tendsto (fun i => g.u 0 (g.c.pair 0 j (side b (sel b (w i))))) U
        (𝓝 (g.u 0 (g.c.pair 0 j (side b (sel b w0))))) :=
      ((continuousOn_sideVal hg j b) _ (mem_closedBall_zero_iff.2 hc1)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hct, Eventually.of_forall fun i =>
          mem_closedBall_zero_iff.2 (hbound i)⟩)
    rw [hside] at hG
    refine hG.congr' ?_
    filter_upwards [hww, hΩ, hne, hlec, hdeep] with i hi hpi h1 h2 h3
    obtain ⟨κ, -, -, -, he, hκ⟩ := neck_point hg hpi j b hi.1 h1 h2
    show g.u 0 (g.c.pair 0 j (side b (sel b (w i)))) = g.u (p i) (q i)
    rw [← hi.2, he, hκ h3, one_smul]
    exact (tube_tgt g.tube hg.2.2.2.1 (target_side hg j b (hbound i))).symm

/-! ### Uniform closeness of the actual maps -/

/-- A sequence of solutions of the slice equation tending to the centre, together with the
parameters of the fibres on which they live. -/
structure Seq (g : G I) where
  p : ℕ → g.D.P
  map : ∀ i, g.D.C (p i) → I.X
  pts : ∀ i, Fin I.r → g.D.C (p i)
  param : ℕ → g.D.S.E
  hp : Tendsto p atTop (𝓝 0)
  hΩ : ∀ᶠ i in atTop, p i ∈ g.D.Ω

/-- The tuple of the `i`-th solution. -/
abbrev Seq.tuple (σ : Seq g) (i : ℕ) : GWTuple g.D.S.input :=
  ⟨g.D.base (σ.p i), σ.map i, σ.pts i, σ.param i⟩

theorem exists_limit (hg : g.Good) (σ : Seq g) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) (q : ∀ i, g.D.C (σ.p i)) :
    ∃ q0 : g.D.C 0, Tendsto (fun i => (q i).val) U (𝓝 q0.val) ∧
      Tendsto (fun i => g.u (σ.p i) (q i)) U (𝓝 (g.u 0 q0)) := by
  have hpU : Tendsto σ.p U (𝓝 0) := σ.hp.mono_left hU
  have hΩU : ∀ᶠ i in (U : Filter ℕ), σ.p i ∈ g.D.Ω := hU σ.hΩ
  by_cases hmid : ∀ᶠ i in (U : Filter ℕ), q i ∈ g.c.middle (σ.p i) (Real.exp (-1/4))
  · exact limit_neck hg σ.p U hpU hΩU q hmid
  · exact limit_disk hg σ.p U hpU hΩU q (Ultrafilter.eventually_not.2 hmid)

theorem eventually_close (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center)) {O : Set (I.X × I.X)} (hO : IsOpen O)
    (hdiag : ∀ x, (x, x) ∈ O) :
    ∀ᶠ i in atTop, ∀ q : g.D.C (σ.p i), (g.u (σ.p i) q, σ.map i q) ∈ O := by
  by_contra hc
  rw [not_eventually] at hc
  set S : Set ℕ := {i | ∃ q : g.D.C (σ.p i), (g.u (σ.p i) q, σ.map i q) ∉ O} with hS
  have hfreq : ∃ᶠ i in atTop, i ∈ S := hc.mono fun i h => not_forall.1 h
  haveI : (atTop ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.1 hfreq
  let U := Ultrafilter.of (atTop ⊓ 𝓟 S)
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hUS : ∀ᶠ i in (U : Filter ℕ), i ∈ S :=
    (Ultrafilter.of_le (atTop ⊓ 𝓟 S)).trans inf_le_right (mem_principal_self S)
  have hq : ∀ i, ∃ q : g.D.C (σ.p i), i ∈ S → (g.u (σ.p i) q, σ.map i q) ∉ O := by
    intro i
    by_cases h : i ∈ S
    · obtain ⟨q, hq⟩ := h
      exact ⟨q, fun _ => hq⟩
    · have : Nonempty (g.D.C (σ.p i)) :=
        ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph.nonempty_fibre
          (I := g.D.S.input) (g.D.base (σ.p i))
      exact ⟨Classical.choice this, fun h' => absurd h' h⟩
  choose q hq using hq
  obtain ⟨q0, hval, hu⟩ := exists_limit hg σ U hU q
  haveI := I.M.hausdorff
  obtain ⟨hp, hm⟩ := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph.tendsto_map
    (I := g.D.S.input) U σ.tuple g.D.S.center (center_continuous hg) (hconv.mono_left hU) q hval
  have heq : g.D.S.center.map ⟨q0.val, hp⟩ = g.u 0 q0 :=
    (hg.2.2.2.2.1.1 ⟨q0.val, hp⟩ q0 rfl).symm
  rw [heq] at hm
  have hlim : Tendsto (fun i => (g.u (σ.p i) (q i), σ.map i (q i))) U
      (𝓝 (g.u 0 q0, g.u 0 q0)) := hu.prod_mk_nhds hm
  have hev : ∀ᶠ i in (U : Filter ℕ), (g.u (σ.p i) (q i), σ.map i (q i)) ∈ O :=
    hlim (hO.mem_nhds (hdiag _))
  obtain ⟨i, h1, h2⟩ := (hUS.and hev).exists
  exact hq i h1 h2

end

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
