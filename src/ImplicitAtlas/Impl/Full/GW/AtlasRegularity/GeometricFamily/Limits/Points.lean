import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Conv

/-!
Convergence of the points of the graphs of the solution maps, case by case: points of the
core disks, points of the near half of a neck, points running into the centre of a
pinching neck, and nodes.
-/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

variable {I : Context} {g : G I} {w : W g}

local instance vfinPoints (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

/-- The point of the graph of the solution map carried by `c`. -/
def graphPt (g : G I) (p : g.D.P) (v : g.Field p) (c : g.D.C p) : g.D.S.P.T × I.X :=
  (c.val, g.tube.exp (g.u p c) (v c))

theorem base_open (hg : g.Good) : IsOpen g.D.Ω := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hΩ, -, -⟩ := hg.1
  exact hΩ

theorem base_zero (hg : g.Good) : (0 : g.D.P) ∈ g.D.Ω := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h0, -⟩ := hg.1
  exact h0

theorem tendsto_exp (hg : g.Good) {x : ℕ → I.X} {v : ℕ → I.V} {x0 : I.X} {v0 : I.V}
    (h : letI := I.J.ac.manifold
      Tendsto (fun n => (⟨x n, v n⟩ : I.TX)) atTop (𝓝 ⟨x0, v0⟩))
    (hs : (⟨x0, v0⟩ : I.TX) ∈ g.tube.source) :
    Tendsto (fun n => g.tube.exp (x n) (v n)) atTop (𝓝 (g.tube.exp x0 v0)) := by
  letI := I.J.ac.manifold
  have hT := hg.2.2.2.1
  have hc : ContinuousAt (fun t : I.TX => g.tube.exp t.1 t.2) ⟨x0, v0⟩ :=
    hT.2.2.1.continuousOn.continuousAt (hT.1.mem_nhds hs)
  exact hc.tendsto.comp h

/-- Transport from a node back to nearby points, for convergent data. -/
theorem tendsto_unanchor (hg : g.Good) (j : Fin g.D.N) {x : ℕ → I.X} {x0 : I.X}
    {v : ℕ → I.V} {v0 : I.V} (hx : Tendsto x atTop (𝓝 x0)) (hv : Tendsto v atTop (𝓝 v0))
    (ht : (g.node j, x0) ∈ g.tube.target) :
    letI := I.J.ac.manifold
    Tendsto (fun n => (⟨x n, g.tube.pt (g.node j) (x n) (v n)⟩ : I.TX)) atTop
      (𝓝 ⟨x0, g.tube.pt (g.node j) x0 v0⟩) := by
  letI := I.J.ac.manifold
  have hT := hg.2.2.2.1
  have hopen : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
    hT.2.1.preimage (((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ,I.V))).comp
      continuous_fst).prod_mk continuous_snd)
  have hc := hT.2.2.2.2.1.continuousOn.continuousAt
    (x := ((⟨g.node j, v0⟩ : I.TX), x0)) (hopen.mem_nhds ht)
  have hmk := (FiberBundle.continuous_totalSpaceMk I.V (TangentSpace 𝓘(ℝ,I.V))
    (g.node j)).tendsto v0
  exact hc.tendsto.comp ((hmk.comp hv).prod_mk_nhds hx)

theorem lipschitz_closure {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {s : Set E} {K : ℝ} (hf : ContinuousOn f (closure s))
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖f y - f z‖ ≤ K * ‖y - z‖) :
    ∀ y ∈ closure s, ∀ z ∈ closure s, ‖f y - f z‖ ≤ K * ‖y - z‖ := by
  intro y hy z hz
  have hyz : (y, z) ∈ closure (s ×ˢ s) := by
    rw [closure_prod_eq]; exact ⟨hy, hz⟩
  have h1 : ContinuousOn (fun t : E × E => ‖f t.1 - f t.2‖) (closure (s ×ˢ s)) := by
    rw [closure_prod_eq]
    exact ((hf.comp continuousOn_fst (fun t ht => ht.1)).sub
      (hf.comp continuousOn_snd (fun t ht => ht.2))).norm
  have h2 : ContinuousOn (fun t : E × E => K * ‖t.1 - t.2‖) (closure (s ×ˢ s)) :=
    (continuous_const.mul (continuous_fst.sub continuous_snd).norm).continuousOn
  exact le_on_closure (fun t ht => h _ ht.1 _ ht.2) h1 h2 hyz

/-! ### Points of the core disks -/

theorem Data.core_graph (hg : g.Good) {C R : ℝ} (d : Data w C R) (i : Fin g.c.m)
    {z : ℕ → PlaneCoord} {z0 : PlaneCoord} (hz : ∀ n, z n ∈ disk 1)
    (hlim : Tendsto z atTop (𝓝 z0)) :
    z0 ∈ disk 2 ∧
      Tendsto (fun n => graphPt g (d.p n) (w.fld (d.p n) (d.ξ n)) (g.c.pos (d.p n) i (z n)))
        atTop (𝓝 (graphPt g d.q (w.fld d.q d.η) (g.c.pos d.q i z0))) := by
  letI := I.J.ac.manifold
  have hz1 : z0 ∈ closure (disk 1) := mem_closure_of_tendsto hlim (Eventually.of_forall hz)
  have hsub : closure (disk 1) ⊆ disk 2 := by
    unfold disk
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hz2 : z0 ∈ disk 2 := hsub hz1
  refine ⟨hz2, ?_⟩
  have hΩ := base_open hg
  have h1 : Tendsto (fun n => (g.c.pos (d.p n) i (z n)).val) atTop
      (𝓝 (g.c.pos d.q i z0).val) := by
    have hc : ContinuousAt (g.c.fromDisk i) (d.q, z0) :=
      (hg.2.1.1 i).2.2.1.continuousOn.continuousAt
        ((hΩ.prod isOpen_ball).mem_nhds ⟨d.baseq.mem, hz2⟩)
    exact hc.tendsto.comp (d.lim.prod_mk_nhds hlim)
  have hu : ∀ n, g.u (d.p n) (g.c.pos (d.p n) i (z n)) = g.u 0 (g.c.pos 0 i (z n)) := fun n =>
    (hg.2.2.2.2.1.2.2 (d.p n) (d.base n).mem).2.1 i (z n) (hsub (subset_closure (hz n)))
  have huq : g.u d.q (g.c.pos d.q i z0) = g.u 0 (g.c.pos 0 i z0) :=
    (hg.2.2.2.2.1.2.2 d.q d.baseq.mem).2.1 i z0 hz2
  have h2 : Tendsto (fun n => g.coreField (d.p n) (w.fld (d.p n) (d.ξ n)) i (z n)) atTop
      (𝓝 (g.coreField d.q (w.fld d.q d.η) i z0)) := by
    have hlipn : ∀ n, ∀ y ∈ closure (disk 1), ∀ y' ∈ closure (disk 1),
        ‖g.coreField (d.p n) (w.fld (d.p n) (d.ξ n)) i y
          - g.coreField (d.p n) (w.fld (d.p n) (d.ξ n)) i y'‖ ≤ (C * R) * ‖y - y'‖ := by
      intro n
      apply lipschitz_closure
      · intro y hy
        exact (smooth_coreField hg (d.base n).mem (d.sol n).src (d.sol n).read i
          (hsub hy)).continuousAt.continuousWithinAt
      · intro y hy y' hy'
        exact ((d.bounded hg n).1 i).lipschitz (convex_ball _ _) hy hy'
    refine tendsto_lipschitz_apply (Eventually.of_forall hlipn) hz1
      (Eventually.of_forall fun n => subset_closure (hz n)) hlim ?_
    have e : ∀ n, g.coreField (d.p n) (w.fld (d.p n) (d.ξ n)) i z0
        = g.coreField d.q (w.fld d.q (d.ζ n)) i z0 := fun n => ((d.moved n).core i z0 hz2).symm
    simp only [e]
    exact d.tendsto_core_zeta hg i z0
  have hΦ : ContinuousAt (fun t : PlaneCoord × I.R =>
      (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX))
      (z0, g.coreField d.q (w.fld d.q d.η) i z0) :=
    (hg.2.2.2.2.1.2.1 i).continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz2, mem_univ _⟩)
  have h3 : Tendsto (fun n => (⟨g.u (d.p n) (g.c.pos (d.p n) i (z n)),
        w.fld (d.p n) (d.ξ n) (g.c.pos (d.p n) i (z n))⟩ : I.TX)) atTop
      (𝓝 ⟨g.u d.q (g.c.pos d.q i z0), w.fld d.q d.η (g.c.pos d.q i z0)⟩) := by
    have h := hΦ.tendsto.comp (hlim.prod_mk_nhds h2)
    have key : ∀ (p : g.D.P) (v : g.Field p) (y : PlaneCoord),
        (g.frame i y).symm (g.coreField p v i y) = v (g.c.pos p i y) := fun p v y =>
      (g.frame i y).symm_apply_apply _
    simp only [Function.comp_def, key] at h
    have e : (⟨g.u d.q (g.c.pos d.q i z0), w.fld d.q d.η (g.c.pos d.q i z0)⟩ : I.TX)
        = ⟨g.u 0 (g.c.pos 0 i z0), w.fld d.q d.η (g.c.pos d.q i z0)⟩ :=
      congrArg (fun x => (⟨x, w.fld d.q d.η (g.c.pos d.q i z0)⟩ : I.TX)) huq
    rw [e]
    refine h.congr fun n => ?_
    rw [hu n]
  exact h1.prod_mk_nhds (tendsto_exp hg h3 (d.solq _))

/-! ### Points of the necks -/

theorem continuous_disc : Continuous disc := by
  have h : disc = fun y : PlaneCoord =>
      Complex.exp (-(y 1 : ℂ) - 2 * Real.pi * (y 0 : ℂ) * Complex.I) := funext disc_eq_exp
  rw [h]
  have h0 : Continuous (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h1).neg.sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp h0)).mul continuous_const))

theorem tendsto_box {a : ℕ → ℂ} {a0 : ℂ} {y : ℕ → PlaneCoord} {y0 : PlaneCoord} (b : Bool)
    (ha : Tendsto a atTop (𝓝 a0)) (hy : Tendsto y atTop (𝓝 y0)) :
    Tendsto (fun n => box (a n) b (y n)) atTop (𝓝 (box a0 b y0)) := by
  have hd : Tendsto (fun n => disc (y n)) atTop (𝓝 (disc y0)) :=
    (continuous_disc.tendsto y0).comp hy
  have h := ha.div hd (disc_ne_zero y0)
  unfold box
  cases b
  · exact h.prod_mk_nhds hd
  · exact hd.prod_mk_nhds h

/-- Points running towards the centre of a neck go to the node in the annulus coordinates. -/
theorem tendsto_box_far {a : ℕ → ℂ} {y : ℕ → PlaneCoord} (b : Bool)
    (h1 : ∀ n, a n ≠ 0 → y n 1 ≤ 3 * length (a n))
    (hfar : Tendsto (fun n => y n 1) atTop atTop) :
    Tendsto (fun n => box (a n) b (y n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => Real.exp (-(y n 1))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hfar
  have hd : Tendsto (fun n => disc (y n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [norm_disc] using he)
  have hr : Tendsto (fun n => a n / disc (y n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => Real.exp (-(y n 1))) (fun n => ?_) he
    by_cases ha : a n = 0
    · rw [ha, zero_div, norm_zero]; exact (Real.exp_pos _).le
    · rw [norm_div_disc ha]
      exact Real.exp_le_exp.2 (by have := h1 n ha; linarith)
  unfold box
  cases b
  · exact hr.prod_mk_nhds hd
  · exact hd.prod_mk_nhds hr

theorem tendsto_pair (hg : g.Good) (j : Fin g.D.N) {p : ℕ → g.D.P} {q : g.D.P}
    {z : ℕ → ℂ × ℂ} {z0 : ℂ × ℂ} (hp : ∀ n, p n ∈ g.D.Ω) (hq : q ∈ g.D.Ω)
    (hz : ∀ n, z n ∈ ann ((p n).1 j) 2) (hz0 : z0 ∈ ann (q.1 j) 2)
    (hlp : Tendsto p atTop (𝓝 q)) (hlz : Tendsto z atTop (𝓝 z0)) :
    Tendsto (fun n => (g.c.pair (p n) j (z n)).val) atTop (𝓝 (g.c.pair q j z0).val) := by
  have hc := (hg.2.2.1.1 j).2.continuousOn (q, z0) ⟨hq, hz0⟩
  have ht : Tendsto (fun n => (p n, z n)) atTop
      (𝓝[{t : g.D.P × (ℂ × ℂ) | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 2}] (q, z0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlp.prod_mk_nhds hlz,
      Eventually.of_forall fun n => ⟨hp n, hz n⟩⟩
  exact hc.tendsto.comp ht

theorem box_wide_mem {a : ℂ} (b : Bool) {y : PlaneCoord} (hy : y ∈ wide a) :
    box a b y ∈ ann a 2 :=
  box_mem b (wide_norms hy).1 (wide_norms hy).2

theorem near_valid (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) {j : Fin g.D.N} {s : ℝ}
    (h0 : 0 ≤ s) (h1 : p.1 j ≠ 0 → s ≤ 3 * length (p.1 j)) : valid (p.1 j) s := by
  refine ⟨h0, ?_⟩
  by_cases ha : p.1 j = 0
  · exact Or.inl ha
  · have := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    exact Or.inr (by have := h1 ha; linarith)

/-- The factor by which pregluing damps the old neck field on the near half. -/
def nearScale (g : G I) (p : g.D.P) (j : Fin g.D.N) (y : PlaneCoord) : ℝ :=
  if p.1 j = 0 then 1 else g.blend.χ (length (p.1 j) - y 1)

theorem nearScale_mem (p : g.D.P) (j : Fin g.D.N) (y : PlaneCoord) :
    0 ≤ nearScale g p j y ∧ nearScale g p j y ≤ 1 := by
  unfold nearScale
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨g.blend.nonneg _, g.blend.le_one _⟩

theorem flat_eq (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) (h1 : p.1 j ≠ 0 → y 1 ≤ 3 * length (p.1 j)) :
    g.flat p j b (y 1, y 0) = nearScale g p j y • g.old j b (y 1, y 0) := by
  unfold G.flat nearScale
  dsimp only
  by_cases ha : p.1 j = 0
  · rw [if_pos ha, if_pos ha, one_smul]
  have hL := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have h3 := h1 ha
  have h5 : ((y 1, y 0) : ℝ × ℝ).1 ≤ 5 * length (p.1 j) := by
    change y 1 ≤ 5 * length (p.1 j); linarith
  rw [if_neg ha, if_neg ha, pregluedBubbleMap_eq_flattened_left h5]
  dsimp only
  by_cases hc1 : y 1 ≤ length (p.1 j) - 1
  · rw [if_pos hc1, g.blend.one_of_one_le _ (by linarith), one_smul]
  rw [if_neg hc1]
  by_cases hc2 : y 1 ≤ length (p.1 j)
  · rw [if_pos hc2]; rfl
  rw [if_neg hc2, g.blend.zero_of_nonpos _ (by linarith), zero_smul]

theorem tendsto_snd_coord {y : ℕ → PlaneCoord} {y0 : PlaneCoord}
    (h : Tendsto y atTop (𝓝 y0)) : Tendsto (fun n => y n 1) atTop (𝓝 (y0 1)) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.tendsto _).comp h

theorem Data.tendsto_scale {C R : ℝ} (d : Data w C R) (j : Fin g.D.N)
    {y : ℕ → PlaneCoord} {y0 : PlaneCoord} (hy : Tendsto y atTop (𝓝 y0)) :
    Tendsto (fun n => nearScale g (d.p n) j (y n)) atTop (𝓝 (nearScale g d.q j y0)) := by
  have hy1 := tendsto_snd_coord hy
  have ha := d.tendsto_coord j
  by_cases hq : d.q.1 j = 0
  · rw [hq] at ha
    have h1 : ∀ᶠ n in atTop, nearScale g (d.p n) j (y n) = 1 := by
      filter_upwards [eventually_le_length ha (y0 1 + 2),
        hy1.eventually_lt_const (show y0 1 < y0 1 + 1 by linarith)] with n hL hy1n
      unfold nearScale
      split_ifs with h
      · rfl
      · exact g.blend.one_of_one_le _ (by have := hL h; linarith)
    have e : nearScale g d.q j y0 = 1 := by unfold nearScale; rw [if_pos hq]
    rw [e]
    exact tendsto_const_nhds.congr' (h1.mono fun n hn => hn.symm)
  · have h1 : ∀ᶠ n in atTop, (d.p n).1 j ≠ 0 := ha.eventually_ne hq
    have e : nearScale g d.q j y0 = g.blend.χ (length (d.q.1 j) - y0 1) := by
      unfold nearScale; rw [if_neg hq]
    rw [e]
    have hL : Tendsto (fun n => length ((d.p n).1 j)) atTop (𝓝 (length (d.q.1 j))) :=
      (continuousAt_length hq).tendsto.comp ha
    have h2 := (g.blend.smooth.continuous.tendsto _).comp (hL.sub hy1)
    refine h2.congr' (h1.mono fun n hn => ?_)
    unfold nearScale
    dsimp only [Function.comp_apply]
    rw [if_neg hn]

/-- The data given by the pregluing identity at a valid neck point. -/
theorem neck_value (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    (z : PlaneCoord) (hz : valid (p.1 j) (z 1)) :
    g.u p (g.c.endPt p j b z) = g.tube.exp (g.node j) (g.flat p j b (z 1, z 0)) ∧
      (⟨g.node j, g.flat p j b (z 1, z 0)⟩ : I.TX) ∈ g.tube.source ∧
      (g.node j, g.u p (g.c.endPt p j b z)) ∈ g.tube.target ∧
      (g.u p (g.c.endPt p j b z), g.node j) ∈ g.tube.target := by
  have hT := hg.2.2.2.1
  obtain ⟨e1, e2, -⟩ := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b z hz
  have h6 := (hT.2.2.2.2.2.2.1 _ e2).1
  have h7 := (hT.2.2.2.2.2.2.2 _ _ h6).1
  rw [← e1] at h6 h7
  exact ⟨e1, e2, h6, h7⟩

/-- The field at a neck point, read back from the anchored neck field. -/
theorem fld_of_neck (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) (j : Fin g.D.N) (b : Bool)
    (v : g.Field p) (z : PlaneCoord) (hz : valid (p.1 j) (z 1)) :
    g.tube.pt (g.node j) (g.u p (g.c.endPt p j b z))
      ((g.nodeFrame j).symm (g.neckField p v j b z)) = v (g.c.endPt p j b z) := by
  unfold G.neckField G.anchored
  rw [LinearEquiv.symm_apply_apply]
  exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (neck_value hg hp j b z hz).2.2.2).2.2.2 _).1

theorem plane_coords (z : PlaneCoord) : plane (z 1) (z 0) = z :=
  plane_ext (by simp [plane]) (by simp [plane])

/-- The old neck field converges, as a tangent vector at the node. -/
theorem tendsto_old (hg : g.Good) (j : Fin g.D.N) (b : Bool) {y : ℕ → PlaneCoord}
    {y0 : PlaneCoord} (hy : ∀ n, 0 ≤ y n 1) (hlim : Tendsto y atTop (𝓝 y0)) :
    Tendsto (fun n => (g.old j b (y n 1, y n 0) : I.V)) atTop
      (𝓝 (g.old j b (y0 1, y0 0))) := by
  letI := I.J.ac.manifold
  have h0Ω := base_zero hg
  have hy0 : 0 ≤ y0 1 := ge_of_tendsto' (tendsto_snd_coord hlim) hy
  have hpre := hg.2.2.2.2.1.2.2 0 h0Ω
  have hT := hg.2.2.2.1
  have hv : valid ((0 : g.D.P).1 j) (y0 1) := ⟨hy0, Or.inl rfl⟩
  have hcyl : ContinuousAt (g.c.cyl 0 j b) y0 :=
    (((hg.2.2.1.2 0 h0Ω).2.2 j).2.2.2 b).1.continuousOn.continuousAt
      ((isOpen_wide _).mem_nhds (valid_mem_wide hv))
  have hx0 : Tendsto (fun n => g.u 0 (g.c.endPt 0 j b (y n))) atTop
      (𝓝 (g.u 0 (g.c.endPt 0 j b y0))) :=
    (hpre.1.continuous.continuousAt.comp hcyl).tendsto.comp hlim
  have htar : (g.node j, g.u 0 (g.c.endPt 0 j b y0)) ∈ g.tube.target :=
    (neck_value hg h0Ω j b y0 hv).2.2.1
  have hlog : ContinuousAt (fun z : I.X × I.X => (⟨z.1, g.tube.log z.1 z.2⟩ : I.TX))
      (g.node j, g.u 0 (g.c.endPt 0 j b y0)) :=
    hT.2.2.2.1.continuousOn.continuousAt (hT.2.1.mem_nhds htar)
  have hmk : Tendsto (fun n => (⟨g.node j, g.old j b (y n 1, y n 0)⟩ : I.TX)) atTop
      (𝓝 ⟨g.node j, g.old j b (y0 1, y0 0)⟩) := by
    have h1 : Tendsto (fun n => (g.node j, g.u 0 (g.c.endPt 0 j b (y n)))) atTop
        (𝓝 (g.node j, g.u 0 (g.c.endPt 0 j b y0))) := tendsto_const_nhds.prod_mk_nhds hx0
    have h := hlog.tendsto.comp h1
    simp only [G.old, plane_coords]
    exact h
  exact (FiberBundle.totalSpaceMk_isInducing I.V (TangentSpace 𝓘(ℝ, I.V))
    (g.node j)).tendsto_nhds_iff.2 hmk

/-- The annulus coordinates give the point of the total space. -/
theorem Data.endPt_val (hg : g.Good) {C R : ℝ} (d : Data w C R) (j : Fin g.D.N) (b : Bool)
    {y : ℕ → PlaneCoord} {z0 : ℂ × ℂ} (hv : ∀ n, y n ∈ wide ((d.p n).1 j))
    (hz0 : z0 ∈ ann (d.q.1 j) 2)
    (hbox : Tendsto (fun n => box ((d.p n).1 j) b (y n)) atTop (𝓝 z0)) :
    Tendsto (fun n => (g.c.endPt (d.p n) j b (y n)).val) atTop
      (𝓝 (g.c.pair d.q j z0).val) := by
  refine (tendsto_pair hg j (fun n => (d.base n).mem) d.baseq.mem
    (fun n => box_wide_mem b (hv n)) hz0 d.lim hbox).congr fun n => ?_
  rw [endPt_eq hg (d.base n).mem j b (hv n)]

theorem Data.neck_graph (hg : g.Good) {C R : ℝ} (d : Data w C R) (j : Fin g.D.N) (b : Bool)
    {y : ℕ → PlaneCoord} {y0 : PlaneCoord} (h0 : ∀ n, 0 ≤ y n 1)
    (h1 : ∀ n, (d.p n).1 j ≠ 0 → y n 1 ≤ 3 * length ((d.p n).1 j))
    (hlim : Tendsto y atTop (𝓝 y0)) :
    valid (d.q.1 j) (y0 1) ∧
      Tendsto (fun n => graphPt g (d.p n) (w.fld (d.p n) (d.ξ n)) (g.c.endPt (d.p n) j b (y n)))
        atTop (𝓝 (graphPt g d.q (w.fld d.q d.η) (g.c.endPt d.q j b y0))) := by
  letI := I.J.ac.manifold
  have hT := hg.2.2.2.1
  have hy1 := tendsto_snd_coord hlim
  have hy00 : 0 ≤ y0 1 := ge_of_tendsto' hy1 h0
  have ha := d.tendsto_coord j
  have hq3 : d.q.1 j ≠ 0 → y0 1 ≤ 3 * length (d.q.1 j) := by
    intro hq
    have hL : Tendsto (fun n => 3 * length ((d.p n).1 j)) atTop
        (𝓝 (3 * length (d.q.1 j))) :=
      ((continuousAt_length hq).tendsto.comp ha).const_mul 3
    exact le_of_tendsto_of_tendsto hy1 hL ((ha.eventually_ne hq).mono fun n hn => h1 n hn)
  have hvq : valid (d.q.1 j) (y0 1) := near_valid hg d.baseq.mem hy00 hq3
  have hvn : ∀ n, valid ((d.p n).1 j) (y n 1) := fun n =>
    near_valid hg (d.base n).mem (h0 n) (h1 n)
  refine ⟨hvq, ?_⟩
  have hval : Tendsto (fun n => (g.c.endPt (d.p n) j b (y n)).val) atTop
      (𝓝 (g.c.endPt d.q j b y0).val) := by
    rw [endPt_eq hg d.baseq.mem j b (valid_mem_wide hvq)]
    exact d.endPt_val hg j b (fun n => valid_mem_wide (hvn n))
      (box_wide_mem b (valid_mem_wide hvq)) (tendsto_box b ha hlim)
  have hflat : Tendsto (fun n => (g.flat (d.p n) j b (y n 1, y n 0) : I.V)) atTop
      (𝓝 (g.flat d.q j b (y0 1, y0 0))) := by
    have e : ∀ n, g.flat (d.p n) j b (y n 1, y n 0)
        = nearScale g (d.p n) j (y n) • g.old j b (y n 1, y n 0) := fun n =>
      flat_eq hg (d.base n).mem j b (y n) (h1 n)
    simp only [e]
    rw [flat_eq hg d.baseq.mem j b y0 hq3]
    exact (d.tendsto_scale j hlim).smul (tendsto_old hg j b h0 hlim)
  have htx : Tendsto (fun n => (⟨g.node j, g.flat (d.p n) j b (y n 1, y n 0)⟩ : I.TX)) atTop
      (𝓝 ⟨g.node j, g.flat d.q j b (y0 1, y0 0)⟩) :=
    ((FiberBundle.continuous_totalSpaceMk I.V (TangentSpace 𝓘(ℝ,I.V))
      (g.node j)).tendsto _).comp hflat
  have hx : Tendsto (fun n => g.u (d.p n) (g.c.endPt (d.p n) j b (y n))) atTop
      (𝓝 (g.u d.q (g.c.endPt d.q j b y0))) := by
    have h := tendsto_exp hg htx (neck_value hg d.baseq.mem j b y0 hvq).2.1
    rw [← (neck_value hg d.baseq.mem j b y0 hvq).1] at h
    exact h.congr fun n => ((neck_value hg (d.base n).mem j b (y n) (hvn n)).1).symm
  have hv : Tendsto (fun n => g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b (y n)) atTop
      (𝓝 (g.neckField d.q (w.fld d.q d.η) j b y0)) := by
    set s : Set PlaneCoord := {z | 0 ≤ z 1 ∧ z 1 ≤ y0 1 + 1} with hs
    have hconv : Convex ℝ s :=
      (convex_Icc (0:ℝ) (y0 1 + 1)).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
    have hsub : ∀ᶠ n in atTop, s ⊆ {z | valid ((d.p n).1 j) (z 1)} := by
      by_cases hq : d.q.1 j = 0
      · rw [hq] at ha
        filter_upwards [eventually_le_length ha (y0 1 + 1)] with n hn z hz
        refine ⟨hz.1, ?_⟩
        by_cases hp : (d.p n).1 j = 0
        · exact Or.inl hp
        · have := hn hp
          have := ((hg.2.2.1.2 _ (d.base n).mem).2.2 j).1 hp
          exact Or.inr (by linarith [hz.2])
      · have hL : Tendsto (fun n => length ((d.p n).1 j)) atTop (𝓝 (length (d.q.1 j))) :=
          (continuousAt_length hq).tendsto.comp ha
        have h4 := ((hg.2.2.1.2 _ d.baseq.mem).2.2 j).1 hq
        filter_upwards [(Metric.tendsto_nhds.1 hL) 1 one_pos, ha.eventually_ne hq]
          with n hn hne z hz
        rw [Real.dist_eq, abs_lt] at hn
        have := hq3 hq
        exact ⟨hz.1, Or.inr (by linarith [hz.2, hn.1])⟩
    have hlip : ∀ᶠ n in atTop, ∀ z ∈ s, ∀ z' ∈ s,
        ‖g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b z
          - g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b z'‖ ≤ (C * R) * ‖z - z'‖ := by
      filter_upwards [hsub] with n hn z hz z' hz'
      exact (((d.bounded hg n).2 j b).mono hn le_rfl).lipschitz hconv hz hz'
    have hys : y0 ∈ s := ⟨hy00, by linarith⟩
    have hyn : ∀ᶠ n in atTop, y n ∈ s := by
      filter_upwards [hy1.eventually_lt_const (show y0 1 < y0 1 + 1 by linarith)] with n hn
      exact ⟨h0 n, hn.le⟩
    exact tendsto_lipschitz_apply hlip hys hyn hlim
      (d.neck_tendsto hg j b hy00 (fun hq => (hq3 hq).trans (by linarith)))
  have hv' := ((LinearMap.toContinuousLinearMap
    (g.nodeFrame j).symm.toLinearMap).continuous.tendsto _).comp hv
  have hun := tendsto_unanchor hg j hx hv' (neck_value hg d.baseq.mem j b y0 hvq).2.2.1
  have hsec : Tendsto (fun n => (⟨g.u (d.p n) (g.c.endPt (d.p n) j b (y n)),
        w.fld (d.p n) (d.ξ n) (g.c.endPt (d.p n) j b (y n))⟩ : I.TX)) atTop
      (𝓝 ⟨g.u d.q (g.c.endPt d.q j b y0), w.fld d.q d.η (g.c.endPt d.q j b y0)⟩) := by
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe]
      at hun
    rw [fld_of_neck hg d.baseq.mem j b _ y0 hvq] at hun
    refine hun.congr fun n => ?_
    rw [fld_of_neck hg (d.base n).mem j b _ (y n) (hvn n)]
  exact hval.prod_mk_nhds (tendsto_exp hg hsec (d.solq _))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
