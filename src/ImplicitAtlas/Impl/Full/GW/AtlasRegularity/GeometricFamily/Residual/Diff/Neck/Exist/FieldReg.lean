import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.FlatAndField

/-!
# `C^{k-2}` Regularity of `neckField` on `valid` and Compact Image in `exp2Dom` (`FieldReg`)

Proves:
1. `neckField_contDiffAt_valid`: for any `g.SourceSq p w_f e r_sq`, `g.neckField p w_f j b` is
   `ContDiffAt ℝ (g.D.k - 2)` at every `y` with `valid (p.1 j) (y 1)`.
2. `flatAndField_compact_image`: for `ξ ∈ w.dom p` with `g.SourceSq p (w.fld p ξ) (w.coeff p ξ) r`,
   the image of `y ↦ (flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y)` over
   `{y | valid (p.1 j) (y 1)}` lies in a compact set `K ⊆ exp2Dom g j`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open Set MeasureTheory Filter
open scoped Topology ContDiff Classical Manifold

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4000

variable {I : Context}

private lemma collar_not_middle_fr {g : G I} (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {y₀ : PlaneCoord} (hy₀_lo : 0 ≤ y₀ 1) (hy₀_hi : y₀ 1 ≤ 1 / 8) :
    g.c.endPt 0 j b y₀ ∉ g.c.middle 0 (Real.exp (-1 / 4)) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0j : (0 : g.D.P).1 j = 0 := rfl
  have hy₀_wide : y₀ ∈ wide (0 : ℂ) := by simp [wide]; linarith
  rintro ⟨l, ww, ⟨hwmul, hw1, hw2⟩, hwq⟩
  have hnd : ‖disc y₀‖ = Real.exp (-y₀ 1) := Small.norm_disc y₀
  have hnd_lt2 : ‖disc y₀‖ < 2 := by
    rw [hnd]; exact (Real.exp_le_one_iff.mpr (by linarith)).trans_lt (by norm_num)
  have hbox_ann : box ((0 : g.D.P).1 j) b y₀ ∈ ann ((0 : g.D.P).1 j) 2 := by
    rw [h0j]; cases b <;> simp [box, ann, ← Complex.norm_eq_abs, hnd_lt2]
  have hlt2 : Real.exp (-1 / 4 : ℝ) < 2 := (Real.exp_le_one_iff.mpr (by norm_num)).trans_lt (by norm_num)
  have hww_ann : ww ∈ ann ((0 : g.D.P).1 l) 2 := ⟨hwmul, hw1.trans hlt2, hw2.trans hlt2⟩
  have hend_eq : g.c.endPt 0 j b y₀ = g.c.pair 0 j (box ((0 : g.D.P).1 j) b y₀) :=
    ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b).2 y₀ (h0j ▸ hy₀_wide)).1
  have hlj : l = j := by
    by_contra hne
    exact Set.disjoint_left.mp ((hg.2.2.1.2 0 h0).2.1 l j hne)
      ⟨ww, hww_ann, hwq⟩ ⟨box ((0 : g.D.P).1 j) b y₀, hbox_ann, hend_eq.symm⟩
  subst hlj
  have hpair_eq : g.c.pair 0 l ww = g.c.pair 0 l (box ((0 : g.D.P).1 l) b y₀) := hwq.trans hend_eq
  have hxy := ((hg.2.2.1.2 0 h0).2.2 l).2.2.1
  have hww_eq : ww = box ((0 : g.D.P).1 l) b y₀ := by
    rw [← hxy ww hww_ann, ← hxy (box ((0 : g.D.P).1 l) b y₀) hbox_ann, hpair_eq]
  have hlt_exp : Real.exp (-y₀ 1) < Real.exp (-1 / 4) := by
    rw [← hnd]
    cases b
    · have : ww.2 = disc y₀ := by rw [hww_eq, h0j]; rfl
      rwa [← this]
    · have : ww.1 = disc y₀ := by rw [hww_eq, h0j]; rfl
      rwa [← this]
  linarith [Real.exp_lt_exp.mp hlt_exp]

private lemma neckField_contDiffAt_collar {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {w_f : g.Field p} {e : g.D.S.E} {r_sq : ℝ} (hsrc : g.SourceSq p w_f e r_sq)
    (j : Fin g.D.N) (b : Bool) {y₀ : PlaneCoord} (hy₀_lo : 0 ≤ y₀ 1) (hy₀_hi : y₀ 1 ≤ 1 / 8) :
    ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (g.neckField p w_f j b) y₀ := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0j : (0 : g.D.P).1 j = 0 := rfl
  have hy₀_wide : y₀ ∈ wide (0 : ℂ) := by simp [wide]; linarith
  have hnode0 := ((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b
  have hreg0 : (g.c.endPt 0 j b y₀).val ∈ g.D.reg := (hnode0.2 y₀ (h0j ▸ hy₀_wide)).2.1
  rcases (hg.2.1.2 0 h0).2.1 (collar_not_middle_fr hg j b hy₀_lo hy₀_hi) with ⟨i, z₀, hz₀_d1, hz₀_pos⟩
  have hcore0_i := (hg.2.1.2 0 h0).2.2.2.1 i
  have hd12 : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
  have hlift0 : g.c.cyl 0 j b y₀ = g.c.patch 0 i z₀ :=
    (g.D.norm 0).unique_lift _ _ hreg0 hz₀_pos.symm
  obtain ⟨W, V, Φ, Ψ, hyW, hW_w, hV_d1, hΦy, hT, hlift, _⟩ :=
    build_transition (wide_isOpen 0) hy₀_wide (h0j ▸ hnode0.1) (hnode0.2 y₀ (h0j ▸ hy₀_wide)).2.2.1
      Metric.isOpen_ball hz₀_d1 (hcore0_i.1.mono hd12) (hcore0_i.2 z₀ (hd12 hz₀_d1)).2 hlift0
  have ha_dom : InDom g 0 (.inr (j, b)) y₀ := ⟨by linarith, Or.inl rfl⟩
  obtain ⟨W', M, hW'_open, hyW', hW'W, hMs, hMmul⟩ :=
    frame_change_smooth (a := .inr (j, b)) (b := .inl i) hg h0 hyW hT hlift ha_dom (hd12 (hΦy ▸ hz₀_d1))
  obtain ⟨r_w0, hr_w0, hball_w0⟩ := Metric.isOpen_iff.mp hW'_open y₀ hyW'
  let r_w : ℝ := min r_w0 (1 / 8)
  have hr_w : 0 < r_w := lt_min hr_w0 (by norm_num)
  have hball_w : Metric.ball y₀ r_w ⊆ W' :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_w0
  obtain ⟨C_core, _, hcore⟩ := core_sobolev_bound hg
  obtain ⟨hcd_i, _⟩ := hcore p hp w_f e r_sq hsrc i
  have hΦ_cd : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) Φ (Metric.ball y₀ r_w) :=
    (hT.2.2.2.2.2.2.1.mono (fun y hy => hW'W (hball_w hy))).of_le (WithTop.coe_le_coe.mpr le_top)
  have hM_cd : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun y a l => M y a l) (Metric.ball y₀ r_w) :=
    (hMs.mono hball_w).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcomp_cd : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞)
      (fun y => (M y).mulVec (g.coreField p w_f i (Φ y))) (Metric.ball y₀ r_w) := by
    rw [contDiffOn_pi]
    intro a
    have hfun : (fun y => (M y).mulVec (g.coreField p w_f i (Φ y)) a) =
        fun y => ∑ l : G.UnitFrame (I := I), M y a l * g.coreField p w_f i (Φ y) l := by
      funext y; simp [Matrix.mulVec, dotProduct]
    rw [hfun]
    refine ContDiffOn.sum fun l _ => ?_
    have hM_al : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (fun y => M y a l) (Metric.ball y₀ r_w) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l).contDiff.comp_contDiffOn
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => G.UnitFrame (I := I) → ℝ) a).contDiff.comp_contDiffOn hM_cd)
    have hcf_l : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞)
        (fun y => g.coreField p w_f i (Φ y) l) (Metric.ball y₀ r_w) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) l).contDiff.comp_contDiffOn
        (hcd_i.comp hΦ_cd fun y hy => hV_d1 (hT.2.2.1 (hW'W (hball_w hy))))
    exact hM_al.mul hcf_l
  have hEqOn : Set.EqOn (g.neckField p w_f j b)
      (fun y => (M y).mulVec (g.coreField p w_f i (Φ y))) (Metric.ball y₀ r_w) := by
    intro y hy
    have hyW' : y ∈ W' := hball_w hy
    have hyW_y : y ∈ W := hW'W hyW'
    have hΦy_d2 : Φ y ∈ disk 2 := hd12 (hV_d1 (hT.2.2.1 hyW_y))
    have hy1 : y 1 ∈ Ioo (-(1 : ℝ) / 4) 1 := by
      have habs : |y 1 - y₀ 1| < r_w :=
        lt_of_le_of_lt (abs_coord_one_le_norm (y - y₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      have hrw1 : r_w ≤ 1 / 8 := min_le_right _ _
      exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
    have hpos0 : g.c.endPt 0 j b y = g.c.pos 0 i (Φ y) := congrArg (g.D.norm 0).ν (hlift y hyW_y)
    have hposp : g.c.endPt p j b y = g.c.pos p i (Φ y) :=
      (((hg.2.1.2 p hp).2.2.2.2.2.1 i (Φ y) hΦy_d2 j b y hy1).mpr hpos0.symm).symm
    have hup : g.u p (g.c.pos p i (Φ y)) = g.u 0 (g.c.endPt 0 j b y) := by
      rw [hpos0]; exact (hg.2.2.2.2.1.2.2 p hp).2.1 i (Φ y) hΦy_d2
    have hfr := hMmul y hyW' (w_f (g.c.endPt p j b y))
    simpa only [G.coreField, G.neckField, G.anchored, AtlasFamilyFibresPieces.frame,
      LinearEquiv.trans_apply, hposp, hup] using hfr
  exact (hcomp_cd.congr hEqOn).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_w))

/-- `g.neckField p w_f j b` is `ContDiffAt ℝ (g.D.k - 2)` at every `y` with `valid (p.1 j) (y 1)`. -/
lemma neckField_contDiffAt_valid {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {w_f : g.Field p} {e : g.D.S.E} {r_sq : ℝ} (hsrc : g.SourceSq p w_f e r_sq)
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true)
    {y : PlaneCoord} (hval : valid (p.1 j) (y 1)) :
    ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (g.neckField p w_f j b) y := by
  by_cases hy_lo : y 1 ≤ 1 / 8
  · exact neckField_contDiffAt_collar hg hp hsrc j b hval.1 hy_lo
  · push_neg at hy_lo
    by_cases hhi : p.1 j ≠ 0 ∧ 6 * length (p.1 j) - 1 / 8 ≤ y 1
    · rcases hhi with ⟨ha, hy_hi⟩
      have hy_le : y 1 ≤ 6 * length (p.1 j) := hval.2.resolve_left ha
      have hs_lo : 0 ≤ (seam (p.1 j) y) 1 := by rw [seam_apply_one_pf]; linarith
      have hs_hi : (seam (p.1 j) y) 1 ≤ 1 / 8 := by rw [seam_apply_one_pf]; linarith
      have hcd_s := neckField_contDiffAt_collar hg hp hsrc j (!b) hs_lo hs_hi
      have hseam_sm : ContDiffAt ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (seam (p.1 j)) y := by
        have : seam (p.1 j) = fun z => (!₂[twist (p.1 j), 6 * length (p.1 j)] : PlaneCoord) - z :=
          funext (Fibres.Insert.seam_eq_sub (p.1 j))
        rw [this]; exact contDiffAt_const.sub contDiffAt_id
      have hev : g.neckField p w_f j b =ᶠ[𝓝 y] fun z => g.neckField p w_f j (!b) (seam (p.1 j) z) := by
        filter_upwards [(wide_open (p.1 j)).mem_nhds (valid_mem_wide_pf hval)] with z hz
        have hend_s : g.c.endPt p j b z = g.c.endPt p j (!b) (seam (p.1 j) z) :=
          congrArg (g.D.norm p).ν (((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 z hz).2.2.2.2 ha)
        simp only [G.neckField, G.anchored, hend_s]
      exact (hcd_s.comp y hseam_sm).congr_of_eventuallyEq hev
    · have hk3 : 3 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
      have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
      obtain ⟨_, _, hint⟩ := cyl_interior_sobolev_bound (ι := G.UnitFrame (I := I)) g.D.k hk3 g.D.δ hδ0
      rcases hsrc with ⟨_, _, b_sq, _, hcyl, _⟩
      have hball : Metric.ball y (1 / 16 : ℝ) ⊆ (neckKind g p j).region.strip := by
        intro z hz
        have habs : |z 1 - y 1| < 1 / 16 :=
          lt_of_le_of_lt (abs_coord_one_le_norm (z - y)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
        by_cases ha : p.1 j = 0
        · simp only [neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
          linarith [(abs_lt.mp habs).1]
        · have hy_hi : y 1 < 6 * length (p.1 j) - 1 / 8 := by
            by_contra hc; exact hhi ⟨ha, not_lt.mp hc⟩
          simp only [neckKind, ha, ↓reduceIte, PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
          exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
      have hpiece : ∃ c s, ContinuousOn (g.neckField p w_f j b) (neckKind g p j).region.strip ∧
          IsPeriodicIn (neckKind g p j).region (g.neckField p w_f j b) ∧
          HasPieceNormSq (neckKind g p j).region 0 g.D.k g.D.δ c (g.neckField p w_f j b) s := by
        have hcj := hcyl j
        by_cases ha : p.1 j = 0
        · simp only [CylSq, ha, ↓reduceIte] at hcj
          simp only [neckKind, ha, ↓reduceIte]
          rcases hcj with ⟨x, y', hx, hy', _⟩
          cases b
          · exact ⟨_, y', hy'.1.mono fun z hz => ⟨le_of_lt hz, Or.inl rfl⟩, hy'.2.1, hy'.2.2.2⟩
          · exact ⟨_, x, hx.1.mono fun z hz => ⟨le_of_lt hz, Or.inl rfl⟩, hx.2.1, hx.2.2.2⟩
        · have hbt : b = true := hb.resolve_left ha
          subst hbt
          simp only [CylSq, ha, ↓reduceIte] at hcj
          simp only [neckKind, ha, ↓reduceIte]
          rcases hcj with ⟨c, hc⟩
          exact ⟨c, b_sq j, hc.1.mono fun z hz => ⟨le_of_lt hz.1, Or.inr (le_of_lt hz.2)⟩,
            hc.2.1, hc.2.2.2⟩
      rcases hpiece with ⟨c, s, hcont, hper, hnorm⟩
      have hcd_sub := (hint (neckKind g p j).region (g.neckField p w_f j b) c s hcont hper hnorm y hball).1
      have hcd_add : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (g.neckField p w_f j b)
          (Metric.ball y (1 / 16 : ℝ)) := by
        simpa [sub_add_cancel] using hcd_sub.add (contDiffOn_const (c := c))
      exact hcd_add.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))

/-- For `ξ ∈ w.dom p`, `(flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y)` lies in a compact
subset `K ⊆ exp2Dom g j` for all `y` with `valid (p.1 j) (y 1)`. -/
lemma flatAndField_compact_image {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p) (hsrc : g.SourceSq p (w.fld p ξ) (w.coeff p ξ) (‖ξ‖ ^ 2))
    (j : Fin g.D.N) (b : Bool) (hb : p.1 j = 0 ∨ b = true) :
    ∃ K : Set (I.V × I.R), IsCompact K ∧ K ⊆ exp2Dom g j ∧
      ∀ y : PlaneCoord, valid (p.1 j) (y 1) →
        (flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y) ∈ K := by
  let z : PlaneCoord → I.V × I.R := fun y => (flatPlane g p j b y, g.neckField p (w.fld p ξ) j b y)
  have hz_mem : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → z y ∈ exp2Dom g j := by
    intro y hval
    have hpre := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
    have hpre1 : g.u p (g.c.endPt p j b y) = g.tube.exp (g.node j) (flatPlane g p j b y) := hpre.1
    have hq_src : (⟨g.u p (g.c.endPt p j b y), w.fld p ξ (g.c.endPt p j b y)⟩ : I.TX) ∈ g.tube.source :=
      hdom.2.2.1 (g.c.endPt p j b y)
    have htar1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, flatPlane g p j b y⟩ hpre.2.1).1
    have htar1' := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1).1
    have hpt_inv : g.tube.pt (g.node j) (g.tube.exp (g.node j) (flatPlane g p j b y))
        ((g.nodeFrame j).symm (g.neckField p (w.fld p ξ) j b y)) =
        w.fld p ξ (g.c.endPt p j b y) := by
      rw [G.neckField, G.anchored, LinearEquiv.symm_apply_apply, hpre1]
      exact (((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar1').2.2.2 _).1)
    exact ⟨hpre.2.1, by rw [hpt_inv, ← hpre1]; exact hq_src⟩
  have hz_cont : ContinuousOn z {y | valid (p.1 j) (y 1)} := by
    obtain ⟨ε, hε0, _, hsm_f, _⟩ := flatPlane_smooth_and_decay hg hp j b hb
    have hU_open : IsOpen {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} := by
      by_cases ha : p.1 j = 0
      · have : {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} =
            {y | -ε < y 1} := by ext y; simp [ha]
        rw [this]; exact isOpen_lt continuous_const coord1_cont
      · have : {y : PlaneCoord | -ε < y 1 ∧ (p.1 j = 0 ∨ y 1 < 6 * length (p.1 j) + ε)} =
            {y | -ε < y 1} ∩ {y | y 1 < 6 * length (p.1 j) + ε} := by ext y; simp [ha]
        rw [this]; exact (isOpen_lt continuous_const coord1_cont).inter (isOpen_lt coord1_cont continuous_const)
    intro y hy
    have hf_c : ContinuousAt (flatPlane g p j b) y :=
      (hsm_f.continuousOn.continuousAt (hU_open.mem_nhds ⟨by linarith [hy.1], hy.2.imp id fun h => by linarith⟩))
    have hv_c : ContinuousAt (g.neckField p (w.fld p ξ) j b) y :=
      (neckField_contDiffAt_valid hg hp hsrc j b hb hy).continuousAt
    exact (hf_c.prod hv_c).continuousWithinAt
  have hz_per : ∀ y : PlaneCoord, valid (p.1 j) (y 1) → ∀ n : ℤ,
      z (y + (n : ℝ) • planeDir 0) = z y := fun y hy n =>
    Prod.ext (flatPlane_add_int_valid hg hp j b hy n)
      (neckField_add_int_wide hg hp (w.fld p ξ) j b (valid_mem_wide_pf hy) n)
  have hrect_cpt : ∀ M : ℝ, IsCompact (planeProdEquiv ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) M)) := fun M => by
    have hcont : Continuous planeProdEquiv.symm :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
    have h := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := M))).image hcont
    convert h using 1; ext y; constructor
    · intro hy; exact ⟨planeProdEquiv y, hy, planeProdEquiv.symm_apply_apply y⟩
    · rintro ⟨q, hq, rfl⟩; simp only [mem_preimage, planeProdEquiv.apply_symm_apply]; exact hq
  by_cases ha : p.1 j = 0
  · let c : I.R := g.nodeFrame j (w.fld p ξ (g.c.pair p j 0))
    have h0c_mem : ((0 : I.V), c) ∈ exp2Dom g j := by
      have h0_src := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j))
      have hunode : g.u p (g.c.pair p j 0) = g.node j := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).1 ha
      have hq_src : (⟨g.node j, w.fld p ξ (g.c.pair p j 0)⟩ : I.TX) ∈ g.tube.source := by
        rw [← hunode]; exact hdom.2.2.1 (g.c.pair p j 0)
      refine ⟨h0_src.1, ?_⟩
      change (⟨g.tube.exp (g.node j) 0,
        g.tube.pt (g.node j) (g.tube.exp (g.node j) 0) ((g.nodeFrame j).symm c)⟩ : I.TX) ∈ g.tube.source
      rw [h0_src.2.1]
      simpa [h0_src.2.2.2, c] using hq_src
    obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp (exp2Dom_open hg j) (0, c) h0c_mem
    letI : FiniteDimensional ℝ I.V := I.J.ac.finite
    haveI : T2Space I.V := ⟨fun x y hxy => by
      have hpos : 0 < dist x y := dist_pos.mpr hxy
      refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
        Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hpos),
        Metric.mem_ball_self (half_pos hpos), Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
      have h1 : dist z x < dist x y / 2 := Metric.mem_ball.mp hzx
      have h2 : dist z y < dist x y / 2 := Metric.mem_ball.mp hzy
      linarith [dist_triangle x z y, dist_comm z x]⟩
    haveI : T2Space I.R := ⟨fun x y hxy => by
      have hpos : 0 < dist x y := dist_pos.mpr hxy
      refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
        Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hpos),
        Metric.mem_ball_self (half_pos hpos), Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
      have h1 : dist z x < dist x y / 2 := Metric.mem_ball.mp hzx
      have h2 : dist z y < dist x y / 2 := Metric.mem_ball.mp hzy
      linarith [dist_triangle x z y, dist_comm z x]⟩
    let hLf : I.V →L[ℝ] I.R := LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap
    let hLs : I.R →L[ℝ] I.V := LinearMap.toContinuousLinearMap (g.nodeFrame j).symm.toLinearMap
    have he_cont : Continuous (g.nodeFrame j) := by simpa [hLf] using hLf.continuous
    have hes_cont : Continuous (g.nodeFrame j).symm := by simpa [hLs] using hLs.continuous
    obtain ⟨r₁, hr₁_pos, hr₁⟩ : ∃ r₁ > 0, ∀ v : I.R, ‖v‖ ≤ r₁ → ‖(g.nodeFrame j).symm v‖ < ρ := by
      have h0 : ContinuousAt (g.nodeFrame j).symm 0 := hes_cont.continuousAt
      rw [Metric.continuousAt_iff] at h0
      obtain ⟨δ, hδ, hδ_lt⟩ := h0 ρ hρ_pos
      refine ⟨δ / 2, half_pos hδ, fun v hv => ?_⟩
      simpa [dist_eq_norm] using hδ_lt (by simpa [dist_eq_norm] using hv.trans_lt (half_lt_self hδ))
    obtain ⟨r₀, hr₀_pos, hr₀⟩ : ∃ r₀ > 0, ∀ x : I.V, ‖x‖ ≤ r₀ → ‖g.nodeFrame j x‖ ≤ r₁ := by
      have h0 : ContinuousAt (g.nodeFrame j) 0 := he_cont.continuousAt
      rw [Metric.continuousAt_iff] at h0
      obtain ⟨δ, hδ, hδ_lt⟩ := h0 r₁ hr₁_pos
      refine ⟨δ / 2, half_pos hδ, fun x hx => ?_⟩
      exact le_of_lt (by
        simpa [dist_eq_norm] using
          hδ_lt (by simpa [dist_eq_norm] using hx.trans_lt (half_lt_self hδ)))
    let ρ' : ℝ := min r₀ (ρ / 2)
    have hρ'_pos : 0 < ρ' := lt_min hr₀_pos (half_pos hρ_pos)
    let B₁ : Set I.V := (g.nodeFrame j).symm '' Set.pi Set.univ (fun _ => Icc (-r₁) r₁)
    let B₂ : Set I.R := Set.pi Set.univ (fun i => Icc (c i - ρ / 2) (c i + ρ / 2))
    have hB_cpt : IsCompact (B₁ ×ˢ B₂) :=
      ((isCompact_univ_pi fun _ => isCompact_Icc).image hes_cont).prod
        (isCompact_univ_pi fun _ => isCompact_Icc)
    have hB_sub : B₁ ×ˢ B₂ ⊆ exp2Dom g j := by
      rintro ⟨x, v⟩ ⟨⟨u, hu, rfl⟩, hv⟩
      apply hball_sub
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
      have hu_norm : ‖u‖ ≤ r₁ := (pi_norm_le_iff_of_nonneg hr₁_pos.le).mpr fun i => by
        rw [Real.norm_eq_abs, abs_le]; exact hu i (mem_univ i)
      have hv_norm : ‖v - c‖ < ρ := by
        have hle : ‖v - c‖ ≤ ρ / 2 := (pi_norm_le_iff_of_nonneg (half_pos hρ_pos).le).mpr fun i => by
          rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
          have hvi := hv i (mem_univ i)
          exact ⟨by linarith [hvi.1], by linarith [hvi.2]⟩
        exact hle.trans_lt (half_lt_self hρ_pos)
      exact max_lt (by simpa using hr₁ u hu_norm) hv_norm
    obtain ⟨_, _, _, _, _, C₁, hC₁0, hdec₁⟩ := oldPlane_smooth_and_decay g hg j b
    obtain ⟨C₂, hC₂0, hneck⟩ := neck_sobolev_bound hg
    obtain ⟨c', hconst', _, hdec₂⟩ := hneck p hp (w.fld p ξ) (w.coeff p ξ) (‖ξ‖ ^ 2) hsrc j
    have hc_eq : c' = c := by
      rcases hsrc with ⟨_, _, _, _, hcyl, _⟩
      have hcj := hcyl j
      simp only [CylSq, ha, ↓reduceIte] at hcj
      rcases hcj with ⟨x, _, hx, _, _⟩
      have hc1 : PieceKind.bubbleEnd.IsConstant (g.neckField p (w.fld p ξ) j true) c := hx.2.2.1
      have hc2 : PieceKind.bubbleEnd.IsConstant (g.neckField p (w.fld p ξ) j true) c' := by
        simpa [ha] using hconst'
      by_contra hne
      have hpos : 0 < ‖c' - c‖ := norm_sub_pos_iff.mpr hne
      obtain ⟨R₁, hR₁⟩ := hc1 (‖c' - c‖ / 2) (half_pos hpos)
      obtain ⟨R₂, hR₂⟩ := hc2 (‖c' - c‖ / 2) (half_pos hpos)
      let y₀ : PlaneCoord := !₂[0, max 1 (max R₁ R₂)]
      have hy₀1 : y₀ 1 = max 1 (max R₁ R₂) := by simp [y₀]
      have h1 := hR₁ y₀ (by rw [hy₀1]; exact lt_of_lt_of_le one_pos (le_max_left _ _))
        (by rw [hy₀1]; exact le_trans (le_max_left _ _) (le_max_right _ _))
      have h2 := hR₂ y₀ (by rw [hy₀1]; exact lt_of_lt_of_le one_pos (le_max_left _ _))
        (by rw [hy₀1]; exact le_trans (le_max_right _ _) (le_max_right _ _))
      have htri : ‖c' - c‖ ≤ ‖g.neckField p (w.fld p ξ) j true y₀ - c‖ +
          ‖g.neckField p (w.fld p ξ) j true y₀ - c'‖ := by
        have : c' - c = (g.neckField p (w.fld p ξ) j true y₀ - c) -
            (g.neckField p (w.fld p ξ) j true y₀ - c') := by abel
        rw [this]; exact norm_sub_le _ _
      linarith
    subst hc_eq
    have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
    have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
    have hk2 : 0 + 2 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
    let A : ℝ := max C₁ (C₂ * Real.sqrt (‖ξ‖ ^ 2)) + 1
    have hA_pos : 0 < A := by positivity
    have hA1 : C₁ ≤ A := by dsimp only [A]; linarith [le_max_left C₁ (C₂ * Real.sqrt (‖ξ‖ ^ 2))]
    have hA2 : C₂ * Real.sqrt (‖ξ‖ ^ 2) ≤ A := by
      dsimp only [A]; linarith [le_max_right C₁ (C₂ * Real.sqrt (‖ξ‖ ^ 2))]
    let M : ℝ := max 1 ((Real.log (A / ρ') + 1) / g.D.δ)
    let R_rect : Set PlaneCoord := planeProdEquiv ⁻¹' (Icc 0 1 ×ˢ Icc 0 M)
    have hR_sub : R_rect ⊆ {y | valid (p.1 j) (y 1)} := fun y hy => ⟨hy.2.1, Or.inl ha⟩
    let K : Set (I.V × I.R) := (z '' R_rect) ∪ (B₁ ×ˢ B₂)
    refine ⟨K, ((hrect_cpt M).image_of_continuousOn (hz_cont.mono hR_sub)).union hB_cpt,
      ?_, fun y hy => ?_⟩
    · rintro q (⟨y, hyR, rfl⟩ | hq)
      · exact hz_mem y (hR_sub hyR)
      · exact hB_sub hq
    · by_cases hyM : y 1 ≤ M
      · left
        let n : ℤ := -⌊y 0⌋
        refine ⟨y + (n : ℝ) • planeDir 0, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hz_per y hy n⟩
        · change 0 ≤ (y + (n : ℝ) • planeDir 0) 0
          simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply,
            ↓reduceIte, smul_eq_mul, mul_one, n, Int.cast_neg]; linarith [Int.floor_le (y 0)]
        · change (y + (n : ℝ) • planeDir 0) 0 ≤ 1
          simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply,
            ↓reduceIte, smul_eq_mul, mul_one, n, Int.cast_neg]; linarith [Int.lt_floor_add_one (y 0)]
        · change 0 ≤ (y + (n : ℝ) • planeDir 0) 1
          simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]
          norm_num; exact hy.1
        · change (y + (n : ℝ) • planeDir 0) 1 ≤ M
          simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]
          norm_num; exact hyM
      · right
        push_neg at hyM
        have hexp_le : A * Real.exp (-g.D.δ * y 1) ≤ ρ' := by
          have hlog : Real.log (A / ρ') < g.D.δ * y 1 := by
            have hM_ge : (Real.log (A / ρ') + 1) / g.D.δ ≤ M := le_max_right _ _
            have := (div_le_iff₀ hδ0).mp hM_ge
            nlinarith
          have h1 : A / ρ' ≤ Real.exp (g.D.δ * y 1) := by
            rw [← Real.exp_log (by positivity : 0 < A / ρ')]
            exact Real.exp_le_exp.mpr hlog.le
          have h2 : A * Real.exp (-g.D.δ * y 1) = A / Real.exp (g.D.δ * y 1) := by
            rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
          rw [h2, div_le_iff₀ (Real.exp_pos _)]
          have h3 : A ≤ Real.exp (g.D.δ * y 1) * ρ' := (div_le_iff₀ hρ'_pos).mp h1
          linarith [mul_comm (Real.exp (g.D.δ * y 1)) ρ']
        have hfst : ‖flatPlane g p j b y‖ ≤ r₀ := by
          have hfeq : flatPlane g p j b y = oldPlane g j b y := by simp [flatPlane, G.flat, ha, oldPlane]
          rw [hfeq]
          calc ‖oldPlane g j b y‖ ≤ C₁ * Real.exp (-y 1) := (hdec₁ y hy.1).1
            _ ≤ A * Real.exp (-g.D.δ * y 1) :=
                mul_le_mul hA1 (Real.exp_le_exp.mpr (by nlinarith [hy.1])) (Real.exp_pos _).le hA_pos.le
            _ ≤ ρ' := hexp_le
            _ ≤ r₀ := min_le_left _ _
        have hsnd : ‖g.neckField p (w.fld p ξ) j b y - c‖ ≤ ρ / 2 := by
          have h0 := hdec₂ b y hy 0 hk2
          simp only [norm_iteratedFDeriv_zero, ha, ↓reduceIte, PieceKind.region,
            CylinderRegion.distance, sub_zero] at h0
          calc ‖g.neckField p (w.fld p ξ) j b y - c‖
              ≤ C₂ * Real.exp (-g.D.δ * y 1) * Real.sqrt (‖ξ‖ ^ 2) := h0
            _ = (C₂ * Real.sqrt (‖ξ‖ ^ 2)) * Real.exp (-g.D.δ * y 1) := by ring
            _ ≤ A * Real.exp (-g.D.δ * y 1) :=
                mul_le_mul_of_nonneg_right hA2 (Real.exp_pos _).le
            _ ≤ ρ' := hexp_le
            _ ≤ ρ / 2 := min_le_right _ _
        refine ⟨⟨g.nodeFrame j (flatPlane g p j b y), fun i _ => ?_,
            LinearEquiv.symm_apply_apply _ _⟩, fun i _ => ?_⟩
        · have hi : |g.nodeFrame j (flatPlane g p j b y) i| ≤ r₁ := by
            rw [← Real.norm_eq_abs]
            exact (norm_le_pi_norm (g.nodeFrame j (flatPlane g p j b y)) i).trans (hr₀ _ hfst)
          exact abs_le.mp hi
        · have hi : |g.neckField p (w.fld p ξ) j b y i - c i| ≤ ρ / 2 := by
            rw [← Real.norm_eq_abs]
            exact (norm_le_pi_norm (g.neckField p (w.fld p ξ) j b y - c) i).trans hsnd
          exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
  · let R_rect : Set PlaneCoord := planeProdEquiv ⁻¹' (Icc 0 1 ×ˢ Icc 0 (6 * length (p.1 j)))
    have hR_sub : R_rect ⊆ {y | valid (p.1 j) (y 1)} := fun y hy => ⟨hy.2.1, Or.inr hy.2.2⟩
    refine ⟨z '' R_rect, (hrect_cpt (6 * length (p.1 j))).image_of_continuousOn (hz_cont.mono hR_sub),
      ?_, fun y hy => ?_⟩
    · rintro q ⟨y, hyR, rfl⟩; exact hz_mem y (hR_sub hyR)
    · let n : ℤ := -⌊y 0⌋
      refine ⟨y + (n : ℝ) • planeDir 0, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hz_per y hy n⟩
      · change 0 ≤ (y + (n : ℝ) • planeDir 0) 0
        simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply,
          ↓reduceIte, smul_eq_mul, mul_one, n, Int.cast_neg]; linarith [Int.floor_le (y 0)]
      · change (y + (n : ℝ) • planeDir 0) 0 ≤ 1
        simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply,
          ↓reduceIte, smul_eq_mul, mul_one, n, Int.cast_neg]; linarith [Int.lt_floor_add_one (y 0)]
      · change 0 ≤ (y + (n : ℝ) • planeDir 0) 1
        simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]
        norm_num; exact hy.1
      · change (y + (n : ℝ) • planeDir 0) 1 ≤ 6 * length (p.1 j)
        simp only [planeDir, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]
        norm_num; exact hy.2.resolve_left ha

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
