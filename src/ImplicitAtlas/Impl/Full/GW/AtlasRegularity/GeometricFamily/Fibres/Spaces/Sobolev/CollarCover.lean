import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CoreCover

/-! Uniform Neck Collar & Full Cylinder Sobolev Bounds. -/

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

private lemma disc_add_int (y : PlaneCoord) (n : ℤ) :
    disc (y + (n : ℝ) • planeDir 0) = disc y := by
  apply Complex.ext
  · change Real.exp (-(y + (n : ℝ) • planeDir 0) 1) * Real.cos (2 * Real.pi * (y + (n : ℝ) • planeDir 0) 0) =
      Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0)
    have h0 : (y + (n : ℝ) • planeDir 0) 0 = y 0 + (n : ℝ) := by simp [planeDir]
    have h1 : (y + (n : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [h0, h1, mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.cos_add_int_mul_two_pi]
  · change -(Real.exp (-(y + (n : ℝ) • planeDir 0) 1) * Real.sin (2 * Real.pi * (y + (n : ℝ) • planeDir 0) 0)) =
      -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0))
    have h0 : (y + (n : ℝ) • planeDir 0) 0 = y 0 + (n : ℝ) := by simp [planeDir]
    have h1 : (y + (n : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [h0, h1, mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.sin_add_int_mul_two_pi]

private lemma neckField_add_int {I : Context} {g : G I} (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (w : g.Field p) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) (hy : y ∈ wide (p.1 j)) (n : ℤ) :
    g.neckField p w j b (y + (n : ℝ) • planeDir 0) = g.neckField p w j b y := by
  have hy' : y + (n : ℝ) • planeDir 0 ∈ wide (p.1 j) := by
    have h1 : (y + (n : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir]
    by_cases ha : p.1 j = 0 <;> simp only [wide, ha, ↓reduceIte, mem_setOf_eq, h1] at hy ⊢ <;> exact hy
  have hbox : box (p.1 j) b (y + (n : ℝ) • planeDir 0) = box (p.1 j) b y := by
    cases b <;> simp [box, disc_add_int]
  have hend : g.c.endPt p j b (y + (n : ℝ) • planeDir 0) = g.c.endPt p j b y := by
    rw [((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 _ hy').1,
      ((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 _ hy).1, hbox]
  simp only [G.neckField, G.anchored, hend]

private lemma collar_not_middle {I : Context} {g : G I} (hg : g.Good)
    (j : Fin g.D.N) (b : Bool) {y₀ : PlaneCoord} (hy₀_lo : 0 ≤ y₀ 1) (hy₀_hi : y₀ 1 ≤ 1 / 8) :
    g.c.endPt 0 j b y₀ ∉ g.c.middle 0 (Real.exp (-1 / 4)) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0j : (0 : g.D.P).1 j = 0 := rfl
  have hy₀_wide : y₀ ∈ wide (0 : ℂ) := by simp [wide]; linarith
  rintro ⟨l, ww, ⟨hwmul, hw1, hw2⟩, hwq⟩
  have h0l : (0 : g.D.P).1 l = 0 := rfl
  have hnd : ‖disc y₀‖ = Real.exp (-y₀ 1) := norm_disc y₀
  have hnd_lt2 : ‖disc y₀‖ < 2 := by
    rw [hnd]; exact (Real.exp_le_one_iff.mpr (by linarith)).trans_lt (by norm_num)
  have hbox_ann : box ((0 : g.D.P).1 j) b y₀ ∈ ann ((0 : g.D.P).1 j) 2 := by
    rw [h0j]; cases b <;> simp [box, ann, ← Complex.norm_eq_abs, hnd_lt2]
  have hlt2 : Real.exp (-1 / 4 : ℝ) < 2 := (Real.exp_le_one_iff.mpr (by norm_num)).trans_lt (by norm_num)
  have hww_ann : ww ∈ ann ((0 : g.D.P).1 l) 2 :=
    ⟨hwmul, hw1.trans hlt2, hw2.trans hlt2⟩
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

private lemma local_collar_point_bound {I : Context} {g : G I} (hg : g.Good)
    (j : Fin g.D.N) (b : Bool) {y₀ : PlaneCoord} (hy₀_lo : 0 ≤ y₀ 1) (hy₀_hi : y₀ 1 ≤ 1 / 8) :
    ∃ (r_w C : ℝ), 0 < r_w ∧ 0 < C ∧
      ∀ p ∈ g.D.Ω, ∀ (w : g.Field p) (e : g.D.S.E) (r : ℝ), g.SourceSq p w e r →
        ContDiffOn ℝ ((g.D.k - 2 : ℕ) : WithTop ℕ∞) (g.neckField p w j b) (Metric.ball y₀ r_w) ∧
        ∀ y ∈ Metric.closedBall y₀ (r_w / 2), ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (g.neckField p w j b) y‖ ≤ C * Real.sqrt r := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0j : (0 : g.D.P).1 j = 0 := rfl
  have hy₀_wide : y₀ ∈ wide (0 : ℂ) := by simp [wide]; linarith
  have hnode0 := ((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b
  have hreg0 : (g.c.endPt 0 j b y₀).val ∈ g.D.reg := (hnode0.2 y₀ (h0j ▸ hy₀_wide)).2.1
  rcases (hg.2.1.2 0 h0).2.1 (collar_not_middle hg j b hy₀_lo hy₀_hi) with ⟨i, z₀, hz₀_d1, hz₀_pos⟩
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
  obtain ⟨C_core, hC_core, hcore⟩ := core_sobolev_bound hg
  obtain ⟨C_pb, hC_pb, hpb⟩ := pullback_iteratedFDeriv_bound (ι := Component I)
    (W := Metric.ball y₀ r_w) (V := disk 1) (K := Metric.closedBall y₀ (r_w / 2))
    (Φ := Φ) (M := M) Metric.isOpen_ball Metric.isOpen_ball (isCompact_closedBall y₀ (r_w / 2))
    (Metric.closedBall_subset_ball (by linarith))
    (hT.2.2.2.2.2.2.1.mono (fun y hy => hW'W (hball_w hy)))
    (fun y hy => hV_d1 (hT.2.2.1 (hW'W (hball_w hy))))
    (hMs.mono hball_w) (g.D.k - 2)
  refine ⟨r_w, C_pb * C_core, hr_w, by positivity, fun p hp w e r hsrc => ?_⟩
  have hk2 : 2 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  obtain ⟨hcd_i, hbd_i⟩ := hcore p hp w e r hsrc i
  obtain ⟨hcd_pb, hbd_pb⟩ := hpb (g.coreField p w i) (C_core * Real.sqrt r) (by positivity) hcd_i
    (fun z ⟨y, hy, hzy⟩ l hl => by
      rw [← hzy]
      exact hbd_i (Φ y) (hV_d1 (hT.2.2.1 (hW'W (hball_w (Metric.closedBall_subset_ball (by linarith) hy)))))
        l (by omega))
  have hEqOn : Set.EqOn (g.neckField p w j b)
      (fun y => (M y).mulVec (g.coreField p w i (Φ y))) (Metric.ball y₀ r_w) := by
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
    have hfr := hMmul y hyW' (w (g.c.endPt p j b y))
    simpa only [G.coreField, G.neckField, G.anchored, frame, LinearEquiv.trans_apply, hposp, hup] using hfr
  refine ⟨hcd_pb.congr hEqOn, fun y hy l hl => ?_⟩
  have hev : g.neckField p w j b =ᶠ[𝓝 y] fun z => (M z).mulVec (g.coreField p w i (Φ z)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball y₀ r_w, Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hy), hEqOn⟩
  rw [(eventuallyEq_iteratedFDeriv hev l).self_of_nhds]
  simpa [mul_assoc] using hbd_pb y hy l (by omega)

private lemma collar_strip_bound {I : Context} {g : G I} (hg : g.Good) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ g.D.Ω, ∀ (w : g.Field p) (e : g.D.S.E) (r : ℝ), g.SourceSq p w e r →
      ∀ (j : Fin g.D.N) (b : Bool) (y : PlaneCoord), 0 ≤ y 1 → y 1 ≤ 1 / 8 →
        ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (g.neckField p w j b) y‖ ≤ C * Real.sqrt r := by
  let K : Set PlaneCoord := {y | y 0 ∈ Icc (0 : ℝ) 1 ∧ y 1 ∈ Icc (0 : ℝ) (1 / 8)}
  have hK_closed : IsClosed K :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hK_sub : K ⊆ Metric.closedBall (0 : PlaneCoord) 2 := fun y ⟨h0, h1⟩ => by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
    rw [Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [h0.1, h0.2, h1.1, h1.2]
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : PlaneCoord) 2).of_isClosed_subset hK_closed hK_sub
  have hper : ∀ (j : Fin g.D.N) (b : Bool), ∃ C_jb : ℝ, 0 < C_jb ∧
      ∀ p ∈ g.D.Ω, ∀ (w : g.Field p) (e : g.D.S.E) (r : ℝ), g.SourceSq p w e r →
        ∀ y ∈ K, ∀ l : ℕ, l + 2 ≤ g.D.k →
          ‖iteratedFDeriv ℝ l (g.neckField p w j b) y‖ ≤ C_jb * Real.sqrt r := by
    intro j b
    choose r_w C_w hr_w hC_w hloc using fun y : ↥K => local_collar_point_bound hg j b y.2.2.1 y.2.2.2
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover
      (fun y : ↥K => Metric.ball y.1 (r_w y / 2)) (fun _ => Metric.isOpen_ball)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by linarith [hr_w ⟨x, hx⟩])⟩)
    let C_jb : ℝ := 1 + ∑ y ∈ t, C_w y
    have hC_jb : 0 < C_jb := by
      dsimp only [C_jb]; linarith [Finset.sum_nonneg fun y (_ : y ∈ t) => (hC_w y).le]
    refine ⟨C_jb, hC_jb, fun p hp w e r hsrc x hx l hl => ?_⟩
    obtain ⟨y, hyt, hxy⟩ : ∃ y ∈ t, x ∈ Metric.ball y.1 (r_w y / 2) := by
      have := ht hx; simpa only [Set.mem_iUnion, exists_prop] using this
    have hCy : C_w y ≤ C_jb := by
      dsimp only [C_jb]; linarith [Finset.single_le_sum (fun y' _ => (hC_w y').le) hyt]
    exact ((hloc y p hp w e r hsrc).2 x (Metric.ball_subset_closedBall hxy) l hl).trans
      (mul_le_mul_of_nonneg_right hCy (Real.sqrt_nonneg r))
  choose C_jb hC_jb hbd_jb using hper
  let C : ℝ := 1 + ∑ j : Fin g.D.N, (C_jb j true + C_jb j false)
  have hC : 0 < C := by
    dsimp only [C]
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => add_nonneg (hC_jb j true).le (hC_jb j false).le]
  refine ⟨C, hC, fun p hp w e r hsrc j b y hy_lo hy_hi l hl => ?_⟩
  let n : ℤ := -⌊y 0⌋
  let y' : PlaneCoord := y + (n : ℝ) • planeDir 0
  have hy'_K : y' ∈ K := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : y' 0 = y 0 - (⌊y 0⌋ : ℝ) := by simp [y', n, planeDir, sub_eq_add_neg]
      rw [this]; linarith [Int.floor_le (y 0)]
    · have : y' 0 = y 0 - (⌊y 0⌋ : ℝ) := by simp [y', n, planeDir, sub_eq_add_neg]
      rw [this]; linarith [Int.lt_floor_add_one (y 0)]
    · simpa [y', planeDir] using hy_lo
    · simpa [y', planeDir] using hy_hi
  have hy_wide : y ∈ wide (p.1 j) := by
    by_cases ha : p.1 j = 0
    · simp [wide, ha]; linarith
    · have hlen := ((hg.2.2.1.2 p hp).2.2 j).1 ha
      simp [wide, ha]; exact ⟨by linarith, by linarith⟩
  have hev : g.neckField p w j b =ᶠ[𝓝 y] fun z => g.neckField p w j b (z + (n : ℝ) • planeDir 0) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨wide (p.1 j), (wide_isOpen (p.1 j)).mem_nhds hy_wide,
        fun z hz => (neckField_add_int hg hp w j b z hz n).symm⟩
  rw [(eventuallyEq_iteratedFDeriv hev l).self_of_nhds,
    show (fun z => g.neckField p w j b (z + (n : ℝ) • planeDir 0)) =
      fun z => g.neckField p w j b ((n : ℝ) • planeDir 0 + z) by funext z; rw [add_comm],
    iteratedFDeriv_comp_add_left, show (n : ℝ) • planeDir 0 + y = y' by rw [add_comm]]
  have hCjb_le : C_jb j b ≤ C := by
    have h1 : C_jb j b ≤ C_jb j true + C_jb j false := by
      cases b <;> linarith [hC_jb j true, hC_jb j false]
    have h2 : C_jb j true + C_jb j false ≤ ∑ j' : Fin g.D.N, (C_jb j' true + C_jb j' false) :=
      Finset.single_le_sum (fun j' _ => add_nonneg (hC_jb j' true).le (hC_jb j' false).le) (Finset.mem_univ j)
    dsimp only [C]; linarith
  exact (hbd_jb j b p hp w e r hsrc y' hy'_K l hl).trans
    (mul_le_mul_of_nonneg_right hCjb_le (Real.sqrt_nonneg r))

theorem neck_sobolev_bound {I : Context} {g : G I} (hg : g.Good) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ g.D.Ω, ∀ (w : g.Field p) (e : g.D.S.E) (r : ℝ), g.SourceSq p w e r →
      ∀ j : Fin g.D.N,
        let a := p.1 j
        let f := g.neckField p w j
        let kind := if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)
        ∃ c, kind.IsConstant (f true) c ∧ ‖c‖ ≤ C * Real.sqrt r ∧
          ∀ (b : Bool) (y : PlaneCoord), valid a (y 1) → ∀ l : ℕ, l + 2 ≤ g.D.k →
            ‖iteratedFDeriv ℝ l (fun z => f b z - c) y‖ ≤
              C * Real.exp (-g.D.δ * kind.region.distance y) * Real.sqrt r := by
  obtain ⟨C_int, hC_int, hint⟩ := cyl_interior_neck_bound hg
  obtain ⟨C_col, hC_col, hcol⟩ := collar_strip_bound hg
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  let C : ℝ := max (max C_int 1) ((C_col + 1) * Real.exp (g.D.δ / 8))
  have hC : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (le_max_left _ _)
  refine ⟨C, hC, fun p hp w e r hsrc j => ?_⟩
  rcases hsrc with ⟨hstub, a_sq, b_sq, hcomp, hcyl, hr_eq⟩
  have hsrc' : g.SourceSq p w e r := ⟨hstub, a_sq, b_sq, hcomp, hcyl, hr_eq⟩
  have hb_le : b_sq j ≤ r := by
    have ha_nn : 0 ≤ ∑ i', a_sq i' := Finset.sum_nonneg fun i' _ => compactSq_nonneg (hcomp i')
    have hb_single : b_sq j ≤ ∑ j', b_sq j' :=
      Finset.single_le_sum (fun j' _ => cylSq_nonneg (hcyl j')) (Finset.mem_univ j)
    linarith [sq_nonneg ‖e‖]
  obtain ⟨c, hconst, hc_le, hint_b⟩ := hint p hp w j (b_sq j) (hcyl j)
  have hC_ge1 : 1 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hc_bd : ‖c‖ ≤ C * Real.sqrt r := by
    calc ‖c‖ ≤ 1 * Real.sqrt (b_sq j) := by linarith [hc_le]
      _ ≤ C * Real.sqrt r := mul_le_mul hC_ge1 (Real.sqrt_le_sqrt hb_le) (Real.sqrt_nonneg _) hC.le
  refine ⟨c, hconst, hc_bd, fun b y hval l hl => ?_⟩
  have hcollar_est : ∀ (b' : Bool) (z : PlaneCoord), 0 ≤ z 1 → z 1 ≤ 1 / 8 →
      ‖iteratedFDeriv ℝ l (fun u => g.neckField p w j b' u - c) z‖ ≤ (C_col + 1) * Real.sqrt r := by
    intro b' z hz_lo hz_hi
    have hbd0 := hcol p hp w e r hsrc' j b' z hz_lo hz_hi l hl
    cases l with
    | zero =>
      rw [norm_iteratedFDeriv_zero] at hbd0 ⊢
      have htri : ‖g.neckField p w j b' z - c‖ ≤ ‖g.neckField p w j b' z‖ + ‖c‖ := norm_sub_le _ _
      linarith [hc_le.trans (Real.sqrt_le_sqrt hb_le)]
    | succ l' =>
      have hsub_eq : (fun u => g.neckField p w j b' u - c) =
          fun u => g.neckField p w j b' u + (fun _ => -c) u := by funext u; simp [sub_eq_add_neg]
      have hcd_loc : ContDiffAt ℝ ((l' + 1 : ℕ) : WithTop ℕ∞) (g.neckField p w j b') z := by
        obtain ⟨rw', _, hrw', _, hloc'⟩ := local_collar_point_bound hg j b' hz_lo hz_hi
        exact ((hloc' p hp w e r hsrc').1.of_le (by exact_mod_cast (show l' + 1 ≤ g.D.k - 2 by omega))).contDiffAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrw'))
      rw [hsub_eq, iteratedFDeriv_add_at (l' + 1) hcd_loc contDiffAt_const,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l'), Pi.zero_apply, add_zero]
      linarith [Real.sqrt_nonneg r]
  by_cases hy_lo : y 1 ≤ 1 / 8
  · have hy0 : 0 ≤ y 1 := by by_cases ha : p.1 j = 0 <;> simp [valid, ha] at hval <;> linarith
    have hdist_le : (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y ≤ 1 / 8 := by
      split_ifs <;> simp only [PieceKind.region, CylinderRegion.distance]
      · linarith
      · exact (min_le_left _ _).trans (by linarith)
    have hexp_ge : 1 ≤ Real.exp (g.D.δ / 8) * Real.exp (-g.D.δ *
        (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hC_col_le : (C_col + 1) * Real.exp (g.D.δ / 8) ≤ C := le_max_right _ _
    calc ‖iteratedFDeriv ℝ l (fun z => g.neckField p w j b z - c) y‖
        ≤ (C_col + 1) * Real.sqrt r * 1 := by rw [mul_one]; exact hcollar_est b y hy0 hy_lo
      _ ≤ (C_col + 1) * Real.sqrt r * (Real.exp (g.D.δ / 8) * Real.exp (-g.D.δ *
            (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y)) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = ((C_col + 1) * Real.exp (g.D.δ / 8)) * Real.exp (-g.D.δ *
            (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y) * Real.sqrt r := by ring
      _ ≤ C * Real.exp _ * Real.sqrt r := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_col_le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
  · push_neg at hy_lo
    by_cases hhi : p.1 j ≠ 0 ∧ 6 * length (p.1 j) - 1 / 8 ≤ y 1
    · rcases hhi with ⟨ha, hy_hi⟩
      have hy_le : y 1 ≤ 6 * length (p.1 j) := by simp [valid, ha] at hval; exact hval.2
      have hs_lo : 0 ≤ (seam (p.1 j) y) 1 := by simp [seam, plane]; linarith
      have hs_hi : (seam (p.1 j) y) 1 ≤ 1 / 8 := by simp [seam, plane]; linarith
      have hy_wide : y ∈ wide (p.1 j) := Cover.valid_mem_wide hval
      have hev : (fun z => g.neckField p w j b z - c) =ᶠ[𝓝 y]
          fun z => g.neckField p w j (!b) (seam (p.1 j) z) - c :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨wide (p.1 j), (wide_isOpen (p.1 j)).mem_nhds hy_wide, fun z hz => by
            have hend_s : g.c.endPt p j b z = g.c.endPt p j (!b) (seam (p.1 j) z) :=
              congrArg (g.D.norm p).ν (((((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).2 z hz).2.2.2.2 ha)
            simp only [G.neckField, G.anchored, hend_s]⟩
      rw [(eventuallyEq_iteratedFDeriv hev l).self_of_nhds,
        norm_iteratedFDeriv_comp_seam (p.1 j) (fun z => g.neckField p w j (!b) z - c) y l]
      have hdist_le : (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y ≤ 1 / 8 := by
        simp only [ha, ↓reduceIte, PieceKind.region, CylinderRegion.distance]
        exact (min_le_right _ _).trans (by linarith)
      have hexp_ge : 1 ≤ Real.exp (g.D.δ / 8) * Real.exp (-g.D.δ *
          (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      have hC_col_le : (C_col + 1) * Real.exp (g.D.δ / 8) ≤ C := le_max_right _ _
      calc ‖iteratedFDeriv ℝ l (fun z => g.neckField p w j (!b) z - c) (seam (p.1 j) y)‖
          ≤ (C_col + 1) * Real.sqrt r * 1 := by rw [mul_one]; exact hcollar_est (!b) (seam (p.1 j) y) hs_lo hs_hi
        _ ≤ (C_col + 1) * Real.sqrt r * (Real.exp (g.D.δ / 8) * Real.exp (-g.D.δ *
              (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y)) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        _ = ((C_col + 1) * Real.exp (g.D.δ / 8)) * Real.exp (-g.D.δ *
              (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance y) * Real.sqrt r := by ring
        _ ≤ C * Real.exp _ * Real.sqrt r := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_col_le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    · have hball : Metric.ball y (1 / 16 : ℝ) ⊆
          (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.strip := by
        intro z hz
        have habs : |z 1 - y 1| < 1 / 16 :=
          lt_of_le_of_lt (abs_coord_one_le_norm (z - y)) (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
        split_ifs with ha
        · simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
          linarith [(abs_lt.mp habs).1]
        · have hy_hi : y 1 < 6 * length (p.1 j) - 1 / 8 := by
            by_contra hc; exact hhi ⟨ha, not_lt.mp hc⟩
          simp only [PieceKind.region, CylinderRegion.strip, mem_setOf_eq]
          exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
      have hC_int_le : C_int ≤ C := (le_max_left _ _).trans (le_max_left _ _)
      exact ((hint_b b y hball).2 l hl).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hC_int_le (Real.exp_pos _).le)
          (Real.sqrt_le_sqrt hb_le) (Real.sqrt_nonneg _) (by positivity))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
