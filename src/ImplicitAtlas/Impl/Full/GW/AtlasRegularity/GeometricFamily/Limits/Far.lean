import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Points

/-!
Points running towards the centre of a pinching neck, and nodes: the constant values of
the neck fields converge to the value of the limit field at the node.
-/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

variable {I : Context} {g : G I} {w : W g}

local instance vfinFar (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

theorem continuous_u0 (hg : g.Good) : Continuous (g.u 0) := by
  letI := g.D.S.P.geom.total_hausdorff
  letI := I.M.hausdorff
  have hq : Topology.IsQuotientMap (g.D.norm 0).ν :=
    (g.D.norm 0).continuous.isClosedMap.isQuotientMap (g.D.norm 0).continuous (g.D.norm 0).onto
  exact hq.continuous_iff.2 (hg.2.2.2.2.1.2.2 0 (base_zero hg)).1.continuous

/-- The constant of a neck field, with the decay on the near half. -/
theorem BaseOK.const_data (hg : g.Good) {C : ℝ} {p : g.D.P} (h : BaseOK g w C p)
    (ξ : (w.f p).X) (j : Fin g.D.N) :
    ∃ c, (pieceOf p j).IsConstant (g.neckField p (w.fld p ξ) j true) c ∧
      ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) → (p.1 j ≠ 0 → y 1 ≤ 3 * length (p.1 j)) →
        ‖g.neckField p (w.fld p ξ) j b y - c‖ ≤ C * Real.exp (-g.D.δ * y 1) * ‖ξ‖ := by
  obtain ⟨c, hc, -, hdec⟩ := ((h.est.zero hg) ξ).2.2 j
  refine ⟨c, hc, fun b y hy hside => ?_⟩
  have e : (pieceOf p j).region.distance y = y 1 := by
    unfold pieceOf
    by_cases ha : p.1 j = 0
    · rw [if_pos ha]
      change y 1 - 0 = y 1
      rw [sub_zero]
    · rw [if_neg ha]
      change min (y 1 - 0) (6 * length (p.1 j) - y 1) = y 1
      rw [sub_zero]
      apply min_eq_left
      have := hside ha
      linarith [hy.1]
  have := hdec b y hy
  rwa [e] at this

/-- The value of the limit field at a node, in the node frame. -/
def nodeValue {C R : ℝ} (d : Data w C R) (j : Fin g.D.N) : I.R :=
  g.nodeFrame j (w.fld d.q d.η (g.c.pair d.q j 0))

theorem exp_decay_zero (hg : g.Good) (C R : ℝ) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => C * Real.exp (-g.D.δ * T n) * R) atTop (𝓝 0) := by
  have h : Tendsto (fun n => Real.exp (-(g.D.δ * T n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT.const_mul_atTop (delta_pos hg))
  have h' := (h.const_mul C).mul_const R
  rw [mul_zero, zero_mul] at h'
  simpa only [neg_mul] using h'

/-- On a degenerating neck the constants converge to the value of the limit at the node. -/
theorem Data.tendsto_const (hg : g.Good) {C R : ℝ} (d : Data w C R) (j : Fin g.D.N)
    (hq : d.q.1 j = 0) :
    ∃ c : ℕ → I.R,
      (∀ n, (pieceOf (d.p n) j).IsConstant
        (g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true) (c n)) ∧
      (∀ n b (y : PlaneCoord), valid ((d.p n).1 j) (y 1) →
        ((d.p n).1 j ≠ 0 → y 1 ≤ 3 * length ((d.p n).1 j)) →
        ‖g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b y - c n‖
          ≤ C * Real.exp (-g.D.δ * y 1) * R) ∧
      Tendsto c atTop (𝓝 (nodeValue d j)) := by
  choose c hc hdec using fun n => (d.base n).const_data hg (d.ξ n) j
  have hdecR : ∀ n b (y : PlaneCoord), valid ((d.p n).1 j) (y 1) →
      ((d.p n).1 j ≠ 0 → y 1 ≤ 3 * length ((d.p n).1 j)) →
      ‖g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b y - c n‖
        ≤ C * Real.exp (-g.D.δ * y 1) * R := fun n b y hy hs =>
    (hdec n b y hy hs).trans
      (mul_le_mul_of_nonneg_left (d.ξR n) (mul_nonneg d.C0 (Real.exp_pos _).le))
  refine ⟨c, hc, hdecR, ?_⟩
  set T : ℕ → ℝ := fun n =>
    if (d.p n).1 j = 0 then (n : ℝ) else min (n : ℝ) (3 * length ((d.p n).1 j) - 1) with hTdef
  have hT0 : ∀ n, 0 ≤ T n := by
    intro n
    simp only [hTdef]
    split_ifs with h
    · exact n.cast_nonneg
    · have := Data.four_lt_length hg (d.base n).mem h
      exact le_min n.cast_nonneg (by linarith)
  have hTside : ∀ n, (d.p n).1 j ≠ 0 → T n ≤ 3 * length ((d.p n).1 j) - 1 := by
    intro n h
    simp only [hTdef]
    rw [if_neg h]
    exact min_le_right _ _
  have hTt : Tendsto T atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have ha : Tendsto (fun n => (d.p n).1 j) atTop (𝓝 0) := by
      have := d.tendsto_coord j
      rwa [hq] at this
    filter_upwards [eventually_le_length ha ((M + 1) / 3),
      tendsto_atTop.1 tendsto_natCast_atTop_atTop M] with n hn hMn
    simp only [hTdef]
    split_ifs with h
    · exact hMn
    · have := hn h
      exact le_min hMn (by linarith)
  set Y : ℕ → PlaneCoord := fun n => plane (T n) 0 with hY
  have hY1 : ∀ n, Y n 1 = T n := fun n => by simp [hY, plane]
  have hvalid : ∀ n, valid ((d.p n).1 j) (Y n 1) := by
    intro n
    rw [hY1]
    refine near_valid hg (d.base n).mem (hT0 n) fun h => ?_
    linarith [hTside n h]
  have hwide : ∀ n, Y n ∈ wide (d.q.1 j) := by
    intro n
    exact ⟨by rw [hY1]; linarith [hT0 n], Or.inl hq⟩
  have hmove : ∀ n, g.neckField d.q (w.fld d.q (d.ζ n)) j true (Y n)
      = g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j true (Y n) := by
    intro n
    by_cases h : (d.p n).1 j = 0
    · exact (d.moved n).nodal j h true (Y n) (hwide n)
    · refine (d.moved n).pinch j h hq true (Y n) (hwide n) ?_
      rw [hY1]
      exact hTside n h
  set v : ℕ → I.R := fun n => g.nodeFrame j (w.fld d.q (d.ζ n) (g.c.pair d.q j 0)) with hv
  have hvt : Tendsto v atTop (𝓝 (nodeValue d j)) :=
    ((LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap).continuous.tendsto _).comp
      (d.tendsto_fld_all hg (g.c.pair d.q j 0))
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hq' : ∀ n, ‖g.neckField d.q (w.fld d.q (d.ζ n)) j true (Y n) - v n‖
      ≤ C * Real.exp (-g.D.δ * T n) * R := by
    intro n
    have hvq : valid (d.q.1 j) (Y n 1) := ⟨by rw [hY1]; exact hT0 n, Or.inl hq⟩
    have h := (d.baseq.node_data (d.ζ n) hq).2 true (Y n) hvq 0 (by omega)
    rw [norm_iteratedFDeriv_zero, sub_zero, hY1] at h
    exact h.trans
      (mul_le_mul_of_nonneg_left (d.ζR n) (mul_nonneg d.C0 (Real.exp_pos _).le))
  have hdiff : Tendsto (fun n => c n - v n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => 2 * (C * Real.exp (-g.D.δ * T n) * R))
      (fun n => ?_) ?_
    · have h1 := hdecR n true (Y n) (hvalid n)
        (fun h => by rw [hY1]; linarith [hTside n h])
      rw [hY1, ← hmove n] at h1
      have h2 := hq' n
      calc ‖c n - v n‖
          = ‖(g.neckField d.q (w.fld d.q (d.ζ n)) j true (Y n) - v n)
              - (g.neckField d.q (w.fld d.q (d.ζ n)) j true (Y n) - c n)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
        _ ≤ C * Real.exp (-g.D.δ * T n) * R + C * Real.exp (-g.D.δ * T n) * R :=
            add_le_add h2 h1
        _ = 2 * (C * Real.exp (-g.D.δ * T n) * R) := by ring
    · simpa using (exp_decay_zero hg C R hTt).const_mul 2
  have := hdiff.add hvt
  rw [zero_add] at this
  simpa using this

theorem Data.far_neck (hg : g.Good) {C R : ℝ} (d : Data w C R) (j : Fin g.D.N) (b : Bool)
    (hq : d.q.1 j = 0) {y : ℕ → PlaneCoord} (h0 : ∀ n, 0 ≤ y n 1)
    (h1 : ∀ n, (d.p n).1 j ≠ 0 → y n 1 ≤ 3 * length ((d.p n).1 j))
    (hfar : Tendsto (fun n => y n 1) atTop atTop) :
    Tendsto (fun n => g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b (y n)) atTop
      (𝓝 (nodeValue d j)) := by
  obtain ⟨c, -, hdec, hc⟩ := d.tendsto_const hg j hq
  have hz : Tendsto (fun n => g.neckField (d.p n) (w.fld (d.p n) (d.ξ n)) j b (y n) - c n)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hdec n b (y n) (near_valid hg (d.base n).mem (h0 n) (h1 n))
      (h1 n)) (exp_decay_zero hg C R hfar)
  have := hz.add hc
  rw [zero_add] at this
  simpa using this

/-- The old neck field vanishes in the limit at the centre of the neck. -/
theorem tendsto_old_far (hg : g.Good) (j : Fin g.D.N) (b : Bool) {y : ℕ → PlaneCoord}
    (h0 : ∀ n, 0 ≤ y n 1) (hfar : Tendsto (fun n => y n 1) atTop atTop) :
    Tendsto (fun n => (g.old j b (y n 1, y n 0) : I.V)) atTop (𝓝 0) := by
  letI := I.J.ac.manifold
  have h0Ω := base_zero hg
  have hT := hg.2.2.2.1
  have hzero : ∀ a : Fin g.D.N, (0 : g.D.P).1 a = 0 := fun _ => rfl
  have hw : ∀ n, y n ∈ wide ((0 : g.D.P).1 j) := fun n =>
    ⟨by linarith [h0 n], Or.inl (hzero j)⟩
  have hbox : Tendsto (fun n => box ((0 : g.D.P).1 j) b (y n)) atTop (𝓝 0) :=
    tendsto_box_far (a := fun _ => (0 : g.D.P).1 j) b (fun n h => absurd (hzero j) h) hfar
  have hpair : Tendsto (fun n => (g.c.pair 0 j (box ((0 : g.D.P).1 j) b (y n))).val) atTop
      (𝓝 (g.c.pair 0 j 0).val) :=
    tendsto_pair hg j (p := fun _ => 0) (q := 0) (z0 := 0) (fun _ => h0Ω) h0Ω
      (fun n => box_wide_mem b (hw n)) (zero_mem_ann (hzero j) two_pos) tendsto_const_nhds hbox
  have hend : Tendsto (fun n => g.c.endPt 0 j b (y n)) atTop (𝓝 (g.c.pair 0 j 0)) := by
    refine tendsto_subtype_rng.2 (hpair.congr fun n => ?_)
    rw [endPt_eq hg h0Ω j b (hw n)]
  have hx : Tendsto (fun n => g.u 0 (g.c.endPt 0 j b (y n))) atTop (𝓝 (g.node j)) :=
    ((continuous_u0 hg).tendsto _).comp hend
  have hsrc := (hT.2.2.2.2.2.1 (g.node j)).1
  have hexp := (hT.2.2.2.2.2.1 (g.node j)).2.1
  have hlog0 := hT.2.2.2.2.2.2.1 _ hsrc
  dsimp only at hlog0
  rw [hexp] at hlog0
  have hlog : ContinuousAt (fun z : I.X × I.X => (⟨z.1, g.tube.log z.1 z.2⟩ : I.TX))
      (g.node j, g.node j) :=
    hT.2.2.2.1.continuousOn.continuousAt (hT.2.1.mem_nhds hlog0.1)
  have hmk : Tendsto (fun n => (⟨g.node j, g.old j b (y n 1, y n 0)⟩ : I.TX)) atTop
      (𝓝 ⟨g.node j, (0 : I.V)⟩) := by
    have h1 : Tendsto (fun n => (g.node j, g.u 0 (g.c.endPt 0 j b (y n)))) atTop
        (𝓝 (g.node j, g.node j)) := tendsto_const_nhds.prod_mk_nhds hx
    have h := hlog.tendsto.comp h1
    have e : (⟨g.node j, g.tube.log (g.node j) (g.node j)⟩ : I.TX) = ⟨g.node j, (0 : I.V)⟩ :=
      congrArg (fun v : I.V => (⟨g.node j, v⟩ : I.TX)) hlog0.2
    rw [e] at h
    simp only [G.old, plane_coords]
    exact h
  exact (FiberBundle.totalSpaceMk_isInducing I.V (TangentSpace 𝓘(ℝ, I.V))
    (g.node j)).tendsto_nhds_iff.2 hmk

/-- Points running to the centre of a neck converge to the node. -/
theorem Data.far_graph (hg : g.Good) {C R : ℝ} (d : Data w C R) (j : Fin g.D.N) (b : Bool)
    {y : ℕ → PlaneCoord} (h0 : ∀ n, 0 ≤ y n 1)
    (h1 : ∀ n, (d.p n).1 j ≠ 0 → y n 1 ≤ 3 * length ((d.p n).1 j))
    (hfar : Tendsto (fun n => y n 1) atTop atTop) :
    d.q.1 j = 0 ∧
      Tendsto (fun n => graphPt g (d.p n) (w.fld (d.p n) (d.ξ n)) (g.c.endPt (d.p n) j b (y n)))
        atTop (𝓝 (graphPt g d.q (w.fld d.q d.η) (g.c.pair d.q j 0))) := by
  letI := I.J.ac.manifold
  have hT := hg.2.2.2.1
  have hq : d.q.1 j = 0 := by
    by_contra hq
    have ha := d.tendsto_coord j
    have hL : Tendsto (fun n => length ((d.p n).1 j)) atTop (𝓝 (length (d.q.1 j))) :=
      (continuousAt_length hq).tendsto.comp ha
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hL.eventually_lt_const
      (show length (d.q.1 j) < length (d.q.1 j) + 1 by linarith)).and
      ((ha.eventually_ne hq).and
        (tendsto_atTop.1 hfar (3 * (length (d.q.1 j) + 1))))).exists
    have := h1 n hn2
    linarith
  refine ⟨hq, ?_⟩
  have hvn : ∀ n, valid ((d.p n).1 j) (y n 1) := fun n =>
    near_valid hg (d.base n).mem (h0 n) (h1 n)
  have hval : Tendsto (fun n => (g.c.endPt (d.p n) j b (y n)).val) atTop
      (𝓝 (g.c.pair d.q j 0).val) :=
    d.endPt_val hg j b (fun n => valid_mem_wide (hvn n)) (zero_mem_ann hq two_pos)
      (tendsto_box_far b h1 hfar)
  have hsrc := (hT.2.2.2.2.2.1 (g.node j)).1
  have hexp := (hT.2.2.2.2.2.1 (g.node j)).2.1
  have hpt := (hT.2.2.2.2.2.1 (g.node j)).2.2.2
  have htar := hT.2.2.2.2.2.2.1 _ hsrc
  dsimp only at htar
  rw [hexp] at htar
  have hflat : Tendsto (fun n => (g.flat (d.p n) j b (y n 1, y n 0) : I.V)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_old_far hg j b h0 hfar))
    rw [flat_eq hg (d.base n).mem j b (y n) (h1 n)]
    have h := nearScale_mem (g := g) (d.p n) j (y n)
    refine (norm_smul_le (nearScale g (d.p n) j (y n)) (g.old j b (y n 1, y n 0) : I.V)).trans ?_
    rw [Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have htx : Tendsto (fun n => (⟨g.node j, g.flat (d.p n) j b (y n 1, y n 0)⟩ : I.TX)) atTop
      (𝓝 ⟨g.node j, (0 : I.V)⟩) :=
    ((FiberBundle.continuous_totalSpaceMk I.V (TangentSpace 𝓘(ℝ,I.V))
      (g.node j)).tendsto _).comp hflat
  have hx : Tendsto (fun n => g.u (d.p n) (g.c.endPt (d.p n) j b (y n))) atTop
      (𝓝 (g.node j)) := by
    have h := tendsto_exp hg htx hsrc
    rw [hexp] at h
    exact h.congr fun n => ((neck_value hg (d.base n).mem j b (y n) (hvn n)).1).symm
  have hv := ((LinearMap.toContinuousLinearMap
    (g.nodeFrame j).symm.toLinearMap).continuous.tendsto _).comp
      (d.far_neck hg j b hq h0 h1 hfar)
  have hun := tendsto_unanchor hg j hx hv htar.1
  have hnode : g.u d.q (g.c.pair d.q j 0) = g.node j :=
    ((hg.2.2.2.2.1.2.2 d.q d.baseq.mem).2.2.2 j).1 hq
  have hsec : Tendsto (fun n => (⟨g.u (d.p n) (g.c.endPt (d.p n) j b (y n)),
        w.fld (d.p n) (d.ξ n) (g.c.endPt (d.p n) j b (y n))⟩ : I.TX)) atTop
      (𝓝 ⟨g.u d.q (g.c.pair d.q j 0), w.fld d.q d.η (g.c.pair d.q j 0)⟩) := by
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      nodeValue, LinearEquiv.symm_apply_apply] at hun
    rw [hpt] at hun
    have e : (⟨g.u d.q (g.c.pair d.q j 0), w.fld d.q d.η (g.c.pair d.q j 0)⟩ : I.TX)
        = ⟨g.node j, w.fld d.q d.η (g.c.pair d.q j 0)⟩ :=
      congrArg (fun x => (⟨x, w.fld d.q d.η (g.c.pair d.q j 0)⟩ : I.TX)) hnode
    rw [e]
    refine hun.congr fun n => ?_
    rw [fld_of_neck hg (d.base n).mem j b _ (y n) (hvn n)]
  exact hval.prod_mk_nhds (tendsto_exp hg hsec (d.solq _))

/-- Nodes of the terms converge to the node of the limit. -/
theorem Data.node_graph (hg : g.Good) {C R : ℝ} (d : Data w C R) (j : Fin g.D.N)
    (h : ∀ n, (d.p n).1 j = 0) :
    d.q.1 j = 0 ∧
      Tendsto (fun n => graphPt g (d.p n) (w.fld (d.p n) (d.ξ n)) (g.c.pair (d.p n) j 0))
        atTop (𝓝 (graphPt g d.q (w.fld d.q d.η) (g.c.pair d.q j 0))) := by
  letI := I.J.ac.manifold
  have hq : d.q.1 j = 0 := (d.moved 0).node j (h 0)
  refine ⟨hq, ?_⟩
  have hval : Tendsto (fun n => (g.c.pair (d.p n) j 0).val) atTop
      (𝓝 (g.c.pair d.q j 0).val) :=
    tendsto_pair hg j (z := fun _ => 0) (z0 := 0) (fun n => (d.base n).mem) d.baseq.mem
      (fun n => zero_mem_ann (h n) two_pos) (zero_mem_ann hq two_pos) d.lim tendsto_const_nhds
  have hnode : g.u d.q (g.c.pair d.q j 0) = g.node j :=
    ((hg.2.2.2.2.1.2.2 d.q d.baseq.mem).2.2.2 j).1 hq
  have hnoden : ∀ n, g.u (d.p n) (g.c.pair (d.p n) j 0) = g.node j := fun n =>
    ((hg.2.2.2.2.1.2.2 (d.p n) (d.base n).mem).2.2.2 j).1 (h n)
  obtain ⟨c, hc, -, hct⟩ := d.tendsto_const hg j hq
  have hce : ∀ n, c n = g.nodeFrame j (w.fld (d.p n) (d.ξ n) (g.c.pair (d.p n) j 0)) := by
    intro n
    have hpiece : pieceOf (d.p n) j = .bubbleEnd := if_pos (h n)
    have h1 := hc n
    rw [hpiece] at h1
    exact isConstant_unique (S := 0) (Or.inl rfl) h1 ((d.base n).node_const (d.ξ n) (h n))
  have hfld : Tendsto (fun n => w.fld (d.p n) (d.ξ n) (g.c.pair (d.p n) j 0) |> fun v : I.V => v)
      atTop (𝓝 (w.fld d.q d.η (g.c.pair d.q j 0))) := by
    have h1 := ((LinearMap.toContinuousLinearMap
      (g.nodeFrame j).symm.toLinearMap).continuous.tendsto _).comp hct
    simp only [Function.comp_def, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
      nodeValue, hce, LinearEquiv.symm_apply_apply] at h1
    exact h1
  have hsec : Tendsto (fun n => (⟨g.u (d.p n) (g.c.pair (d.p n) j 0),
        w.fld (d.p n) (d.ξ n) (g.c.pair (d.p n) j 0)⟩ : I.TX)) atTop
      (𝓝 ⟨g.u d.q (g.c.pair d.q j 0), w.fld d.q d.η (g.c.pair d.q j 0)⟩) := by
    have h1 := ((FiberBundle.continuous_totalSpaceMk I.V (TangentSpace 𝓘(ℝ,I.V))
      (g.node j)).tendsto _).comp hfld
    have e : (⟨g.u d.q (g.c.pair d.q j 0), w.fld d.q d.η (g.c.pair d.q j 0)⟩ : I.TX)
        = ⟨g.node j, w.fld d.q d.η (g.c.pair d.q j 0)⟩ :=
      congrArg (fun x => (⟨x, w.fld d.q d.η (g.c.pair d.q j 0)⟩ : I.TX)) hnode
    rw [e]
    refine h1.congr fun n => ?_
    exact (congrArg (fun x => (⟨x, w.fld (d.p n) (d.ξ n) (g.c.pair (d.p n) j 0)⟩ : I.TX))
      (hnoden n)).symm
  exact hval.prod_mk_nhds (tendsto_exp hg hsec (d.solq _))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
