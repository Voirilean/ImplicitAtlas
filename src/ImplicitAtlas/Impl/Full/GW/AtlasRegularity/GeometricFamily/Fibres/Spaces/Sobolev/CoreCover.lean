import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Frames
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.Pullback
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.NeckHelpers

/-! Uniform Core Disk Sobolev Bounds on `disk 1` for `g.coreField p w i`. -/

set_option maxHeartbeats 2400000

noncomputable section
open scoped Manifold ContDiff BigOperators
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open MeasureTheory Set Topology Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev

lemma abs_coord_one_le_norm (v : PlaneCoord) : |v 1| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simpa [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (f := fun i : Fin 2 => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 1)

private lemma local_core_point_bound {I : Context} {g : G I} (hg : g.Good)
    (i : Fin g.c.m) {z₀ : PlaneCoord} (hz₀ : z₀ ∈ closure (disk 1)) :
    ∃ (r_w C : ℝ), 0 < r_w ∧ 0 < C ∧
      ∀ p ∈ g.D.Ω, ∀ (w : g.Field p) (e : g.D.S.E) (r : ℝ), g.SourceSq p w e r →
        ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (g.coreField p w i) (Metric.ball z₀ r_w) ∧
        ∀ x ∈ Metric.closedBall z₀ (r_w / 2), ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (g.coreField p w i) x‖ ≤ C * Real.sqrt r := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk3 : 3 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  have hz₀_d2 : z₀ ∈ disk 2 :=
    (Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))) hz₀
  have hcore0_i := (hg.2.1.2 0 h0).2.2.2.1 i
  have hreg0 : (g.c.pos 0 i z₀).val ∈ g.D.reg := (hcore0_i.2 z₀ hz₀_d2).1
  by_cases hmid : g.c.pos 0 i z₀ ∈ g.c.middle 0 (Real.exp (-1 / 4))
  · -- Case B: covered by a cylinder end at `p = 0` with `y₀ 1 ∈ Ioo (1/4) 1`
    rcases hmid with ⟨j, ww, ⟨hwmul, hw1, hw2⟩, hwq⟩
    have h0j : (0 : g.D.P).1 j = 0 := rfl
    have hlt1 : Real.exp (-1 / 4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hne : ww.1 ≠ 0 ∨ ww.2 ≠ 0 := by
      by_contra hall; push_neg at hall
      have hnotreg : (g.c.pos 0 i z₀).val ∉ g.D.reg :=
        ((hg.2.2.1.2 0 h0).1 (g.c.pos 0 i z₀)).mpr
          ⟨j, rfl, hwq.symm.trans (congrArg (g.c.pair 0 j) (Prod.ext hall.1 hall.2))⟩
      exact hnotreg hreg0
    have hside_ex : ∃ (side : Bool) (y₀ : PlaneCoord),
        1 / 4 < y₀ 1 ∧ g.c.endPt 0 j side y₀ = g.c.pos 0 i z₀ := by
      rcases hne with h1 | h2
      · have hpos : 0 < ‖ww.1‖ := norm_pos_iff.mpr h1
        have hlog : Real.log ‖ww.1‖ < -1 / 4 := by
          rw [← Real.log_exp (-1 / 4)]; exact Real.log_lt_log hpos hw1
        refine ⟨true, invDisc ww.1, by rw [invDisc_one]; linarith, ?_⟩
        have hwy : invDisc ww.1 ∈ wide (0 : ℂ) := by
          simp [wide, invDisc_one, ← Complex.norm_eq_abs]; linarith
        rw [((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 true).2 _ (h0j ▸ hwy)).1, h0j]
        have hw20 : ww.2 = 0 := (mul_eq_zero.mp (h0j ▸ hwmul)).resolve_left h1
        have hbox : box (0 : ℂ) true (invDisc ww.1) = ww :=
          Prod.ext (by simp [box, disc_invDisc h1]) (by simp [box, hw20])
        rw [hbox, hwq]
      · have hpos : 0 < ‖ww.2‖ := norm_pos_iff.mpr h2
        have hlog : Real.log ‖ww.2‖ < -1 / 4 := by
          rw [← Real.log_exp (-1 / 4)]; exact Real.log_lt_log hpos hw2
        refine ⟨false, invDisc ww.2, by rw [invDisc_one]; linarith, ?_⟩
        have hwy : invDisc ww.2 ∈ wide (0 : ℂ) := by
          simp [wide, invDisc_one, ← Complex.norm_eq_abs]; linarith
        rw [((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 false).2 _ (h0j ▸ hwy)).1, h0j]
        have hw10 : ww.1 = 0 := (mul_eq_zero.mp (h0j ▸ hwmul)).resolve_right h2
        have hbox : box (0 : ℂ) false (invDisc ww.2) = ww :=
          Prod.ext (by simp [box, hw10]) (by simp [box, disc_invDisc h2])
        rw [hbox, hwq]
    obtain ⟨side, y₀, hy₀_lo, hy₀_end⟩ := hside_ex
    have hy₀_wide : y₀ ∈ wide (0 : ℂ) := by simp [wide]; linarith
    have hlift0 : g.c.patch 0 i z₀ = g.c.cyl 0 j side y₀ :=
      ((g.D.norm 0).unique_lift _ _ hreg0 hy₀_end.symm)
    have hnode0 := ((hg.2.2.1.2 0 h0).2.2 j).2.2.2 side
    obtain ⟨W, V, Φ, Ψ, hzW, hW_d2, hV_w, hΦz, hT, hlift, _⟩ :=
      build_transition Metric.isOpen_ball hz₀_d2 hcore0_i.1 (hcore0_i.2 z₀ hz₀_d2).2
        (wide_isOpen 0) hy₀_wide hnode0.1 (hnode0.2 y₀ hy₀_wide).2.2.1 hlift0
    have hy₀_hi : y₀ 1 < 1 := by
      obtain ⟨δ₁, hδ₁, hball_V⟩ := Metric.isOpen_iff.mp hT.2.1 y₀ (hΦz ▸ hT.2.2.1 hzW)
      let y' : PlaneCoord := y₀ + (δ₁ / 2) • planeDir 1
      have hy'_V : y' ∈ V := hball_V (by
        rw [Metric.mem_ball, dist_eq_norm, show y' - y₀ = (δ₁ / 2) • planeDir 1 by simp [y'],
          norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          show ‖planeDir (1 : Fin 2)‖ = 1 by simp [planeDir, EuclideanSpace.norm_eq]]
        linarith)
      have hΨy'_W : Ψ y' ∈ W := hT.2.2.2.1 hy'_V
      have hpos_eq : g.c.pos 0 i (Ψ y') = g.c.endPt 0 j side y' := by
        have h1 := congrArg (g.D.norm 0).ν (hlift (Ψ y') hΨy'_W)
        rwa [hT.2.2.2.2.2.1 hy'_V] at h1
      have hy'_le : y' 1 ≤ 1 := by
        by_contra hgt; push_neg at hgt
        have hnd : ‖disc y'‖ < Real.exp (-1) := by
          rw [norm_disc]; exact Real.exp_lt_exp.mpr (by linarith)
        have hann : box (0 : ℂ) side y' ∈ ann (0 : ℂ) (Real.exp (-1)) := by
          cases side <;> simp [box, ann, ← Complex.norm_eq_abs, hnd, Real.exp_pos]
        have hmem_mid : g.c.pos 0 i (Ψ y') ∈ g.c.middle 0 (Real.exp (-1)) := by
          refine ⟨j, box 0 side y', h0j ▸ hann, ?_⟩
          rw [hpos_eq, (hnode0.2 y' (h0j ▸ hV_w hy'_V)).1, h0j]
        have hmem_d2 : g.c.pos 0 i (Ψ y') ∈ g.c.disks 0 2 := ⟨i, Ψ y', hW_d2 hΨy'_W, rfl⟩
        exact Set.disjoint_left.mp (hg.2.1.2 0 h0).2.2.1 hmem_d2 hmem_mid
      have hy'1 : y' 1 = y₀ 1 + δ₁ / 2 := by simp [y', planeDir]
      linarith
    have hb_dom : InDom g 0 (.inr (j, side)) (Φ z₀) := by
      rw [hΦz]; exact ⟨by linarith, Or.inl rfl⟩
    obtain ⟨W', M, hW'_open, hzW', hW'W, hMs, hMmul⟩ :=
      frame_change_smooth (a := .inl i) (b := .inr (j, side)) hg h0 hzW hT hlift hz₀_d2 hb_dom
    obtain ⟨r_v0, hr_v0, hball_V⟩ := Metric.isOpen_iff.mp hT.2.1 y₀ (hΦz ▸ hT.2.2.1 hzW)
    let r_v : ℝ := min (min (1 / 16 : ℝ) ((1 - y₀ 1) / 2)) r_v0
    have hr_v : 0 < r_v := lt_min (lt_min (by norm_num) (by linarith)) hr_v0
    have hΦ_cont : ContinuousAt Φ z₀ := (hT.2.2.2.2.2.2.1.continuousOn).continuousAt (hT.1.mem_nhds hzW)
    have hnhds : W' ∩ Φ ⁻¹' Metric.ball y₀ r_v ∈ 𝓝 z₀ :=
      Filter.inter_mem (hW'_open.mem_nhds hzW')
        (hΦ_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hΦz ▸ Metric.mem_ball_self hr_v)))
    obtain ⟨r_w, hr_w, hball_w⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨C_int, hC_int, hneck⟩ := cyl_interior_neck_bound hg
    obtain ⟨C_pb, hC_pb, hpb⟩ := pullback_iteratedFDeriv_bound (ι := Component I)
      (W := Metric.ball z₀ r_w) (V := Metric.ball y₀ r_v) (K := Metric.closedBall z₀ (r_w / 2))
      (Φ := Φ) (M := M) Metric.isOpen_ball Metric.isOpen_ball (isCompact_closedBall z₀ (r_w / 2))
      (Metric.closedBall_subset_ball (by linarith))
      (hT.2.2.2.2.2.2.1.mono (fun x hx => hW'W (hball_w hx).1))
      (fun x hx => (hball_w hx).2) (hMs.mono (fun x hx => (hball_w hx).1)) (g.D.k - 2)
    refine ⟨r_w, C_pb * (C_int + 1), hr_w, by positivity, fun p hp w e r hsrc => ?_⟩
    rcases hsrc with ⟨_, a_sq, b_sq, hcomp, hcyl, hr_eq⟩
    have hb_le : b_sq j ≤ r := by
      have ha_nn : 0 ≤ ∑ i', a_sq i' := Finset.sum_nonneg fun i' _ => compactSq_nonneg (hcomp i')
      have hb_single : b_sq j ≤ ∑ j', b_sq j' :=
        Finset.single_le_sum (fun j' _ => cylSq_nonneg (hcyl j')) (Finset.mem_univ j)
      linarith [sq_nonneg ‖e‖]
    obtain ⟨c, _, hc_le, hneck_b⟩ := hneck p hp w j (b_sq j) (hcyl j)
    have hball_strip : ∀ y ∈ Metric.ball y₀ r_v,
        Metric.ball y (1 / 16 : ℝ) ⊆
          (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.strip := by
      intro y hy z hz
      have hy1_abs : |y 1 - y₀ 1| < r_v :=
        lt_of_le_of_lt (abs_coord_one_le_norm (y - y₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      have hz1_abs : |z 1 - y 1| < 1 / 16 :=
        lt_of_le_of_lt (abs_coord_one_le_norm (z - y)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
      have hrv1 : r_v ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
      have hrv2 : r_v ≤ (1 - y₀ 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hz1_pos : 0 < z 1 := by linarith [(abs_lt.mp hy1_abs).1, (abs_lt.mp hz1_abs).1]
      have hz1_lt : z 1 < 2 := by linarith [(abs_lt.mp hy1_abs).2, (abs_lt.mp hz1_abs).2]
      split_ifs with ha
      · exact hz1_pos
      · have hlen : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
        exact ⟨hz1_pos, by linarith⟩
    have hcd_neck : ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞)
        (g.neckField p w j side) (Metric.ball y₀ r_v) := by
      intro y hy
      have h1 := ((hneck_b side y (hball_strip y hy)).1.add (contDiffOn_const (c := c))).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp)).contDiffWithinAt
    have hbd_neck : ∀ y ∈ Φ '' Metric.closedBall z₀ (r_w / 2), ∀ l ≤ g.D.k - 2,
        ‖iteratedFDeriv ℝ l (g.neckField p w j side) y‖ ≤ (C_int + 1) * Real.sqrt r := by
      rintro y ⟨x, hx, rfl⟩ l hl
      have hyV : Φ x ∈ Metric.ball y₀ r_v := (hball_w (Metric.closedBall_subset_ball (by linarith) hx)).2
      have hbd0 := (hneck_b side (Φ x) (hball_strip (Φ x) hyV)).2 l (by omega)
      have hexp_le : Real.exp (-g.D.δ *
          (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance (Φ x)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
        have hdist_nn : 0 ≤ (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance (Φ x) := by
          have hm := hball_strip (Φ x) hyV (Metric.mem_ball_self (by norm_num))
          split_ifs at hm ⊢
          · simp only [PieceKind.region, CylinderRegion.distance, CylinderRegion.strip, mem_setOf_eq] at hm ⊢; linarith
          · simp only [PieceKind.region, CylinderRegion.distance, CylinderRegion.strip, mem_setOf_eq] at hm ⊢
            exact le_min (by linarith [hm.1]) (by linarith [hm.2])
        nlinarith
      have hsub_bd : ‖iteratedFDeriv ℝ l (fun z => g.neckField p w j side z - c) (Φ x)‖ ≤
          C_int * Real.sqrt r := by
        calc _ ≤ C_int * Real.exp _ * Real.sqrt (b_sq j) := hbd0
          _ ≤ C_int * 1 * Real.sqrt r := by
              exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hC_int.le)
                (Real.sqrt_le_sqrt hb_le) (Real.sqrt_nonneg _) (by positivity)
          _ = C_int * Real.sqrt r := by ring
      cases l with
      | zero =>
        rw [norm_iteratedFDeriv_zero] at hsub_bd ⊢
        have htri : ‖g.neckField p w j side (Φ x)‖ ≤
            ‖g.neckField p w j side (Φ x) - c‖ + ‖c‖ := by
          simpa using norm_add_le (g.neckField p w j side (Φ x) - c) c
        linarith [hc_le.trans (Real.sqrt_le_sqrt hb_le)]
      | succ l' =>
        have hcd_at : ContDiffAt ℝ ((l' + 1 : ℕ) : WithTop ℕ∞) (g.neckField p w j side) (Φ x) :=
          (hcd_neck.of_le (by exact_mod_cast hl)).contDiffAt (Metric.isOpen_ball.mem_nhds hyV)
        have heq_d : iteratedFDeriv ℝ (l' + 1) (fun z => g.neckField p w j side z - c) (Φ x) =
            iteratedFDeriv ℝ (l' + 1) (g.neckField p w j side) (Φ x) := by
          rw [show (fun z => g.neckField p w j side z - c) =
              fun z => g.neckField p w j side z + (fun _ => -c) z by funext z; simp [sub_eq_add_neg],
            iteratedFDeriv_add_at (l' + 1) hcd_at contDiffAt_const,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l'), Pi.zero_apply, add_zero]
        rw [← heq_d]; linarith [Real.sqrt_nonneg r]
    obtain ⟨hcd_pb, hbd_pb⟩ := hpb (g.neckField p w j side) ((C_int + 1) * Real.sqrt r)
      (by positivity) hcd_neck hbd_neck
    have hEqOn : Set.EqOn (g.coreField p w i)
        (fun x => (M x).mulVec (g.neckField p w j side (Φ x))) (Metric.ball z₀ r_w) := by
      intro x hx
      have hxW' : x ∈ W' := (hball_w hx).1
      have hxW : x ∈ W := hW'W hxW'
      have hΦx_V : Φ x ∈ Metric.ball y₀ r_v := (hball_w hx).2
      have hΦx1 : (Φ x) 1 ∈ Ioo (-(1 : ℝ) / 4) 1 := by
        have hy1_abs : |(Φ x) 1 - y₀ 1| < r_v :=
          lt_of_le_of_lt (abs_coord_one_le_norm (Φ x - y₀)) (by simpa [Metric.mem_ball, dist_eq_norm] using hΦx_V)
        have hrv1 : r_v ≤ 1 / 16 := (min_le_left _ _).trans (min_le_left _ _)
        have hrv2 : r_v ≤ (1 - y₀ 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
        exact ⟨by linarith [(abs_lt.mp hy1_abs).1], by linarith [(abs_lt.mp hy1_abs).2]⟩
      have hpos0 : g.c.pos 0 i x = g.c.endPt 0 j side (Φ x) := congrArg (g.D.norm 0).ν (hlift x hxW)
      have hposp : g.c.pos p i x = g.c.endPt p j side (Φ x) :=
        ((hg.2.1.2 p hp).2.2.2.2.2.1 i x (hW_d2 hxW) j side (Φ x) hΦx1).mpr hpos0
      have hup : g.u p (g.c.endPt p j side (Φ x)) = g.u 0 (g.c.endPt 0 j side (Φ x)) := by
        rw [← hposp, ← hpos0]; exact (hg.2.2.2.2.1.2.2 p hp).2.1 i x (hW_d2 hxW)
      have hfr := hMmul x hxW' (w (g.c.pos p i x))
      simpa only [G.coreField, G.neckField, G.anchored, frame, hposp, hup] using hfr
    refine ⟨hcd_pb.congr hEqOn, fun x hx l hl => ?_⟩
    have hev : g.coreField p w i =ᶠ[𝓝 x] fun z => (M z).mulVec (g.neckField p w j side (Φ z)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball z₀ r_w, Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hx), hEqOn⟩
    rw [(eventuallyEq_iteratedFDeriv hev l).self_of_nhds]
    simpa [mul_assoc] using hbd_pb x hx l (by omega)
  · -- Case A: covered by a core disk `disk 1` at `p = 0`
    rcases (hg.2.1.2 0 h0).2.1 hmid with ⟨l_idx, y₀, hy₀_d1, hy₀_pos⟩
    have hcore0_l := (hg.2.1.2 0 h0).2.2.2.1 l_idx
    have hd12 : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
    have hlift0 : g.c.patch 0 i z₀ = g.c.patch 0 l_idx y₀ :=
      (g.D.norm 0).unique_lift _ _ hreg0 hy₀_pos.symm
    obtain ⟨W, V, Φ, Ψ, hzW, hW_d2, hV_d1, hΦz, hT, hlift, _⟩ :=
      build_transition Metric.isOpen_ball hz₀_d2 hcore0_i.1 (hcore0_i.2 z₀ hz₀_d2).2
        Metric.isOpen_ball hy₀_d1 (hcore0_l.1.mono hd12) (hcore0_l.2 y₀ (hd12 hy₀_d1)).2 hlift0
    obtain ⟨W', M, hW'_open, hzW', hW'W, hMs, hMmul⟩ :=
      frame_change_smooth (a := .inl i) (b := .inl l_idx) hg h0 hzW hT hlift hz₀_d2 (hd12 (hΦz ▸ hy₀_d1))
    obtain ⟨r_v, hr_v, hball_V⟩ := Metric.isOpen_iff.mp hT.2.1 y₀ (hΦz ▸ hT.2.2.1 hzW)
    have hrel : IsChartRelCompact (Metric.ball y₀ (r_v / 2)) (disk 1) :=
      ⟨(isCompact_closedBall y₀ (r_v / 2)).of_isClosed_subset isClosed_closure
          Metric.closure_ball_subset_closedBall,
        (Metric.closure_ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball (by linarith))).trans (hball_V.trans hV_d1)⟩
    have hΦ_cont : ContinuousAt Φ z₀ := (hT.2.2.2.2.2.2.1.continuousOn).continuousAt (hT.1.mem_nhds hzW)
    have hnhds : W' ∩ Φ ⁻¹' Metric.ball y₀ (r_v / 2) ∈ 𝓝 z₀ :=
      Filter.inter_mem (hW'_open.mem_nhds hzW')
        (hΦ_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (hΦz ▸ Metric.mem_ball_self (by linarith))))
    obtain ⟨r_w, hr_w, hball_w⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨C_loc, hC_loc, hloc⟩ := local_sobolev_vec_bound (ι := Component I)
      (disk 1) (Metric.ball y₀ (r_v / 2)) Metric.isOpen_ball Metric.isOpen_ball hrel g.D.k hk3
    obtain ⟨C_pb, hC_pb, hpb⟩ := pullback_iteratedFDeriv_bound (ι := Component I)
      (W := Metric.ball z₀ r_w) (V := disk 1) (K := Metric.closedBall z₀ (r_w / 2))
      (Φ := Φ) (M := M) Metric.isOpen_ball Metric.isOpen_ball (isCompact_closedBall z₀ (r_w / 2))
      (Metric.closedBall_subset_ball (by linarith))
      (hT.2.2.2.2.2.2.1.mono (fun x hx => hW'W (hball_w hx).1))
      (fun x hx => hV_d1 (hball_V (Metric.ball_subset_ball (by linarith) (hball_w hx).2)))
      (hMs.mono (fun x hx => (hball_w hx).1)) (g.D.k - 2)
    refine ⟨r_w, C_pb * C_loc, hr_w, by positivity, fun p hp w e r hsrc => ?_⟩
    rcases hsrc with ⟨_, a_sq, b_sq, hcomp, hcyl, hr_eq⟩
    have ha_le : a_sq l_idx ≤ r := by
      have ha_single : a_sq l_idx ≤ ∑ i', a_sq i' :=
        Finset.single_le_sum (fun i' _ => compactSq_nonneg (hcomp i')) (Finset.mem_univ l_idx)
      have hb_nn : 0 ≤ ∑ j', b_sq j' := Finset.sum_nonneg fun j' _ => cylSq_nonneg (hcyl j')
      linarith [sq_nonneg ‖e‖]
    rcases hcomp l_idx with ⟨hcont_l, J_l, hJ_l, hwf_l, ha_eq⟩
    have hint_l : IntegrableOn (fun x => ∑ j ∈ Finset.range (g.D.k + 1),
        (pieceJets 0 (g.coreField p w l_idx) J_l x j) ^ 2) (disk 1) volume := by
      simpa only [weightedFinite, mul_zero, zero_mul, Real.exp_zero, mul_one] using hwf_l
    have hval_l : ∫ x in disk 1, ∑ j ∈ Finset.range (g.D.k + 1),
        (pieceJets 0 (g.coreField p w l_idx) J_l x j) ^ 2 = a_sq l_idx := by
      simpa only [weightedIntegral, mul_zero, zero_mul, Real.exp_zero, mul_one, zero_add] using ha_eq.symm
    obtain ⟨hcd_l, hbd_l⟩ := hloc (g.coreField p w l_idx) J_l (hcont_l.mono hd12)
      (hasCovJet_mono_open hJ_l hd12 Metric.isOpen_ball) hint_l
    obtain ⟨hcd_pb, hbd_pb⟩ := hpb (g.coreField p w l_idx) (C_loc * Real.sqrt r) (by positivity) hcd_l
      (fun y ⟨x, hx, hyx⟩ l hl => by
        rw [← hyx]
        have hxV : Φ x ∈ closure (Metric.ball y₀ (r_v / 2)) :=
          subset_closure (hball_w (Metric.closedBall_subset_ball (by linarith) hx)).2
        have h1 := hbd_l (Φ x) hxV l (by omega)
        rw [hval_l] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha_le) hC_loc.le))
    have hEqOn : Set.EqOn (g.coreField p w i)
        (fun x => (M x).mulVec (g.coreField p w l_idx (Φ x))) (Metric.ball z₀ r_w) := by
      intro x hx
      have hxW' : x ∈ W' := (hball_w hx).1
      have hxW : x ∈ W := hW'W hxW'
      have hΦx_d2 : Φ x ∈ disk 2 := hd12 (hV_d1 (hT.2.2.1 hxW))
      have hpos0 : g.c.pos 0 i x = g.c.pos 0 l_idx (Φ x) := congrArg (g.D.norm 0).ν (hlift x hxW)
      have hposp : g.c.pos p i x = g.c.pos p l_idx (Φ x) :=
        ((hg.2.1.2 p hp).2.2.2.2.1 i x (hW_d2 hxW) l_idx (Φ x) hΦx_d2).mpr hpos0
      have hfr := hMmul x hxW' (w (g.c.pos p i x))
      simpa only [G.coreField, frame, hposp] using hfr
    refine ⟨hcd_pb.congr hEqOn, fun x hx l hl => ?_⟩
    have hev : g.coreField p w i =ᶠ[𝓝 x] fun z => (M z).mulVec (g.coreField p w l_idx (Φ z)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball z₀ r_w, Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hx), hEqOn⟩
    rw [(eventuallyEq_iteratedFDeriv hev l).self_of_nhds]
    simpa [mul_assoc] using hbd_pb x hx l (by omega)

/-! ### 2. Global uniform core disk Sobolev bound -/

theorem core_sobolev_bound {I : Context} {g : G I} (hg : g.Good) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ g.D.Ω, ∀ (w : g.Field p) (e : g.D.S.E) (r : ℝ), g.SourceSq p w e r →
      ∀ i : Fin g.c.m,
        ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (g.coreField p w i) (disk 1) ∧
        ∀ z ∈ disk 1, ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (g.coreField p w i) z‖ ≤ C * Real.sqrt r := by
  have hper_i : ∀ i : Fin g.c.m, ∃ C_i : ℝ, 0 < C_i ∧
      ∀ p ∈ g.D.Ω, ∀ (w : g.Field p) (e : g.D.S.E) (r : ℝ), g.SourceSq p w e r →
        ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (g.coreField p w i) (disk 1) ∧
        ∀ z ∈ disk 1, ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (g.coreField p w i) z‖ ≤ C_i * Real.sqrt r := by
    intro i
    choose r_w C_w hr_w hC_w hloc using fun z : ↥(closure (disk 1)) =>
      local_core_point_bound hg i z.2
    have hcomp : IsCompact (closure (disk 1)) :=
      (isCompact_closedBall (0 : PlaneCoord) 1).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
      (fun z : ↥(closure (disk 1)) => Metric.ball z.1 (r_w z / 2))
      (fun _ => Metric.isOpen_ball)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hr_w ⟨x, hx⟩])⟩)
    let C_i : ℝ := 1 + ∑ z ∈ t, C_w z
    have hC_i : 0 < C_i := by
      have : 0 ≤ ∑ z ∈ t, C_w z := Finset.sum_nonneg fun z _ => (hC_w z).le
      dsimp only [C_i]; linarith
    refine ⟨C_i, hC_i, fun p hp w e r hsrc => ?_⟩
    have hcover : ∀ x ∈ disk 1, ∃ z ∈ t, x ∈ Metric.ball z.1 (r_w z / 2) := fun x hx => by
      have := ht (subset_closure hx); simpa only [Set.mem_iUnion, exists_prop] using this
    refine ⟨fun x hx => ?_, fun x hx l hl => ?_⟩
    · obtain ⟨z, _, hxz⟩ := hcover x hx
      have hcd := (hloc z p hp w e r hsrc).1
      exact (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith [hr_w z]) hxz))).contDiffWithinAt
    · obtain ⟨z, hzt, hxz⟩ := hcover x hx
      have hbd := (hloc z p hp w e r hsrc).2 x (Metric.ball_subset_closedBall hxz) l hl
      have hCz_le : C_w z ≤ C_i := by
        have h1 : C_w z ≤ ∑ z' ∈ t, C_w z' :=
          Finset.single_le_sum (fun z' _ => (hC_w z').le) hzt
        dsimp only [C_i]; linarith
      exact hbd.trans (mul_le_mul_of_nonneg_right hCz_le (Real.sqrt_nonneg r))
  choose C_i hC_i hbd_i using hper_i
  let C : ℝ := 1 + ∑ i : Fin g.c.m, C_i i
  have hC : 0 < C := by dsimp only [C]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (hC_i i).le]
  refine ⟨C, hC, fun p hp w e r hsrc i => ⟨(hbd_i i p hp w e r hsrc).1, fun z hz l hl => ?_⟩⟩
  have hCi_le : C_i i ≤ C := by
    dsimp only [C]; linarith [Finset.single_le_sum (fun i' _ => (hC_i i').le) (Finset.mem_univ i)]
  exact ((hbd_i i p hp w e r hsrc).2 z hz l hl).trans (mul_le_mul_of_nonneg_right hCi_le (Real.sqrt_nonneg r))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
