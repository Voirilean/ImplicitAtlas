import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Jets

/-!
Uniqueness of the divisor crossing on a branch window, uniformly for small
base parameters and small vectors (Pardon arXiv:1309.2370v6, B.10.4).
-/

noncomputable section

open Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

variable {I : Context} {g : G I} {w : W g}

/-- Radii in a fibre grow with the annulus size. -/
theorem core_subset_disks (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    g.c.core p ⊆ g.c.disks p 1 := by
  intro q hq
  obtain ⟨-, hmid, -⟩ := hg.2.1.2 p hp
  refine hmid fun h => hq ?_
  obtain ⟨j, z, hz, rfl⟩ := h
  have hexp : Real.exp (-1 / 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  exact ⟨j, z, ⟨hz.1, lt_of_lt_of_le hz.2.1 hexp, lt_of_lt_of_le hz.2.2 hexp⟩, rfl⟩

theorem disk_one_subset_two : disk 1 ⊆ disk 2 :=
  ball_subset_ball (by norm_num)

theorem closedBall_one_subset_disk_two : closedBall (0 : PlaneCoord) 1 ⊆ disk 2 :=
  closedBall_subset_ball (by norm_num)

theorem isClosed_divisor (i : Fin I.r) : IsClosed (g.D.S.input.Dpt i).carrier := by
  letI := I.M.hausdorff
  exact ((FinFam I.data I.B (g.D.S.index.symm i).1).D.compact).isClosed

/-- The interior of a divisor is relatively open in the carrier. -/
theorem eventually_notMem_bdry (i : Fin I.r) {x : I.X}
    (hx : x ∈ (g.D.S.input.Dpt i).interior) :
    ∀ᶠ y in 𝓝 x, y ∉ (g.D.S.input.Dpt i).bdry := by
  obtain ⟨c, -, hxc, q, -, H⟩ := (g.D.S.input.Dpt i).localModel x hx.1
  rcases H.2.2 with h | h
  · filter_upwards [c.open_source.mem_nhds hxc] with y hy
    exact (h.2 y hy).2
  · exact absurd h.1 hx.2

theorem eventually_dom (hw : w.Good) :
    ∃ r > 0, ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r → ξ ∈ w.dom p := by
  obtain ⟨-, -, -, -, ⟨C, r, -, hr, h⟩, -⟩ := hw
  exact ⟨r, hr, h.mono fun p hp ξ hξ => (hp ξ).1 hξ⟩

/-- The central map sends the central intersection points into the interiors. -/
theorem center_pts_interior (hg : g.Good) (hw : w.Good) (i : Fin I.r) :
    g.D.S.center.map (g.D.S.center.pts i) ∈ (g.D.S.input.Dpt i).interior := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hbase, -⟩ := hg.1
  obtain ⟨r, hr, h⟩ := eventually_dom hw
  have h0 : (0 : (w.f 0).X) ∈ w.dom 0 := h.self_of_nhds 0 (by simpa using hr.le)
  obtain ⟨q, ⟨hqb, hqi⟩, -⟩ := h0.2.2.2 i
  have hmap : (w.tuple 0 0).map q = g.u 0 q := by
    have h1 : w.fld 0 0 q = 0 := by simp
    change g.tube.exp (g.u 0 q) (w.fld 0 0 q) = g.u 0 q
    rw [h1]
    exact (hg.2.2.2.1.2.2.2.2.2.1 (g.u 0 q)).2.1
  rw [hmap] at hqi
  have hfib : g.D.S.P.F.fibre (g.D.base 0) = g.D.S.P.F.fibre g.D.S.s := congrArg _ hbase
  let q' : g.D.S.P.F.fibre g.D.S.s := ⟨q.val, hfib.le q.2⟩
  have hu : g.u 0 q = g.D.S.center.map q' := hg.2.2.2.2.1.1 q' q rfl
  have hq' : q' = g.D.S.center.pts i :=
    (hg.2.2.2.2.2.1 i).2.2 q' (subset_closure hqb) (by rw [← hu]; exact hqi.1)
  rwa [hu, hq'] at hqi

/-- Uniformly near the center, a point of the closure of a branch window which
lands on the divisor lies in the window and lands in the interior. -/
theorem crossing (hg : g.Good) (hw : w.Good) :
    ∃ r > 0, ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r → ∀ i (q : g.D.C p),
      q.val ∈ closure (g.branch i) →
      (w.tuple p ξ).map q ∈ (g.D.S.input.Dpt i).carrier →
      q.val ∈ g.branch i ∧ (w.tuple p ξ).map q ∈ (g.D.S.input.Dpt i).interior := by
  by_contra hcon
  obtain ⟨-, -, -, -, -, -, -, -, hk6, -, -, -, hΩ, h0Ω, hbase, -⟩ := hg.1
  obtain ⟨C, rE, -, -, hemb⟩ := hw.2.2.2.2.1
  have H : ∀ n : ℕ, ∃ p : g.D.P, ‖p‖ < 1 / ((n : ℝ) + 1) ∧ p ∈ g.D.Ω ∧
      (∀ ξ : (w.f p).X, ∀ i z, z ∈ disk 1 → ∀ l : ℕ, l + 2 ≤ g.D.k →
        ‖iteratedFDeriv ℝ l (g.coreField p (w.fld p ξ) i) z‖ ≤ C * ‖ξ‖) ∧
      ∃ ξ : (w.f p).X, ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) ∧ ∃ i, ∃ q : g.D.C p,
        q.val ∈ closure (g.branch i) ∧
        (w.tuple p ξ).map q ∈ (g.D.S.input.Dpt i).carrier ∧
        ¬ (q.val ∈ g.branch i ∧ (w.tuple p ξ).map q ∈ (g.D.S.input.Dpt i).interior) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h1 : ¬ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ 1 / ((n : ℝ) + 1) →
        ∀ i (q : g.D.C p), q.val ∈ closure (g.branch i) →
        (w.tuple p ξ).map q ∈ (g.D.S.input.Dpt i).carrier →
        q.val ∈ g.branch i ∧ (w.tuple p ξ).map q ∈ (g.D.S.input.Dpt i).interior :=
      fun h => hcon ⟨_, hn, h⟩
    have hb : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ ball (0 : g.D.P) (1 / ((n : ℝ) + 1)) :=
      ball_mem_nhds 0 hn
    have hO : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω := hΩ.mem_nhds h0Ω
    have h2 := (not_eventually.1 h1).and_eventually (hb.and (hO.and hemb))
    obtain ⟨p, hbad, hp, hpΩ, hp'⟩ := h2.exists
    refine ⟨p, mem_ball_zero_iff.1 hp, hpΩ, fun ξ => (hp' ξ).2.2.1, ?_⟩
    push_neg at hbad
    obtain ⟨ξ, hξ, i, q, hq1, hq2, hq3⟩ := hbad
    exact ⟨ξ, hξ, i, q, hq1, hq2, fun h => hq3 h.1 h.2⟩
  choose p hp hpΩ hfield ξ hξ i q hcl hcar hbad using H
  have hcore : ∀ n, q n ∈ g.c.core (p n) ∧ (q n).val ∈ g.D.reg := fun n =>
    (hg.2.2.2.2.2.2 (p n) (hpΩ n)).1 (i n) (q n) (hcl n)
  have hdisk : ∀ n, ∃ k, ∃ z ∈ disk 1, g.c.pos (p n) k z = q n := fun n => by
    obtain ⟨k, z, hz, h⟩ := core_subset_disks hg (hpΩ n) (hcore n).1
    exact ⟨k, z, hz, h⟩
  choose k z hz hpos using hdisk
  have hK : IsCompact ((univ : Set (Fin I.r × Fin g.c.m)) ×ˢ closedBall (0 : PlaneCoord) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => ((i n, k n), z n))
    (fun n => ⟨mem_univ _, ball_subset_closedBall (hz n)⟩)
  obtain ⟨⟨i0, k0⟩, z0⟩ := a
  have hz0 : z0 ∈ disk 2 := closedBall_one_subset_disk_two ha.2
  have hdis : ∀ᶠ n in atTop, (i (φ n), k (φ n)) = (i0, k0) := by
    have h := (continuous_fst.tendsto _).comp hlim
    exact h.eventually ((isOpen_discrete {(i0, k0)}).mem_nhds rfl)
  have hzlim : Tendsto (fun n => z (φ n)) atTop (𝓝 z0) := (continuous_snd.tendsto _).comp hlim
  have h1n : Tendsto (fun n => (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have hplim : Tendsto (fun n => p (φ n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hp (φ n)).le) h1n
  have hξlim : Tendsto (fun n => ‖ξ (φ n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => hξ (φ n)) h1n
  have hzd : ∀ n, z n ∈ disk 2 := fun n => disk_one_subset_two (hz n)
  -- the source points converge
  have hsrc : Tendsto (fun n => (q (φ n)).val) atTop (𝓝 (g.c.pos 0 k0 z0).val) := by
    have hc := (hg.2.1.1 k0).2.2.1.continuousOn
    have hat : ContinuousAt (g.c.fromDisk k0) (0, z0) :=
      hc.continuousAt ((hΩ.prod isOpen_ball).mem_nhds ⟨h0Ω, hz0⟩)
    have ht : Tendsto (fun n => g.c.fromDisk k0 (p (φ n), z (φ n))) atTop
        (𝓝 (g.c.fromDisk k0 (0, z0))) := hat.tendsto.comp (hplim.prod_mk_nhds hzlim)
    refine ht.congr' ?_
    filter_upwards [hdis] with n hn
    change (g.c.pos (p (φ n)) k0 (z (φ n))).val = (q (φ n)).val
    rw [← (Prod.mk.inj hn).2, hpos (φ n)]
  have hcl0 : (g.c.pos 0 k0 z0).val ∈ closure (g.branch i0) := by
    refine isClosed_closure.mem_of_tendsto hsrc ?_
    filter_upwards [hdis] with n hn
    rw [← (Prod.mk.inj hn).1]
    exact hcl (φ n)
  -- the vectors in the fixed frame tend to zero
  have htlim : Tendsto (fun n => g.coreField (p (φ n)) (w.fld (p (φ n)) (ξ (φ n))) k0 (z (φ n)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C * ‖ξ (φ n)‖) (fun n => ?_)
      (by simpa using hξlim.const_mul C)
    have h := hfield (φ n) (ξ (φ n)) k0 (z (φ n)) (hz (φ n)) 0 (by omega)
    rwa [norm_iteratedFDeriv_zero] at h
  -- the images converge to the central image
  letI := I.J.ac.manifold
  set F : PlaneCoord × I.R → I.TX := fun s =>
    ⟨g.u 0 (g.c.pos 0 k0 s.1), (g.frame k0 s.1).symm s.2⟩ with hF
  have hFat : ContinuousAt F (z0, 0) :=
    (hg.2.2.2.2.1.2.1 k0).continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz0, mem_univ _⟩)
  set x0 : I.X := g.u 0 (g.c.pos 0 k0 z0) with hx0
  have hF0 : F (z0, 0) = (⟨x0, 0⟩ : I.TX) := by
    exact congrArg (fun v : I.V => (⟨x0, v⟩ : I.TX)) (map_zero (g.frame k0 z0).symm)
  have htube := hg.2.2.2.1
  have hsource : (⟨x0, 0⟩ : I.TX) ∈ g.tube.source := (htube.2.2.2.2.2.1 x0).1
  have hexp : ContinuousAt (fun s : I.TX => g.tube.exp s.1 s.2) (⟨x0, 0⟩ : I.TX) :=
    htube.2.2.1.continuousOn.continuousAt (htube.1.mem_nhds hsource)
  have himg : Tendsto (fun n => (w.tuple (p (φ n)) (ξ (φ n))).map (q (φ n))) atTop (𝓝 x0) := by
    have h1 : Tendsto (fun n => F (z (φ n),
        g.coreField (p (φ n)) (w.fld (p (φ n)) (ξ (φ n))) k0 (z (φ n)))) atTop
        (𝓝 (⟨x0, 0⟩ : I.TX)) := by
      rw [← hF0]
      exact hFat.tendsto.comp (hzlim.prod_mk_nhds htlim)
    have h2 := hexp.tendsto.comp h1
    rw [show g.tube.exp x0 0 = x0 from (htube.2.2.2.2.2.1 x0).2.1] at h2
    refine h2.congr' ?_
    filter_upwards [hdis] with n hn
    have hk : k (φ n) = k0 := (Prod.mk.inj hn).2
    have hq : g.c.pos (p (φ n)) k0 (z (φ n)) = q (φ n) := by rw [← hk]; exact hpos (φ n)
    have hu : g.u (p (φ n)) (q (φ n)) = g.u 0 (g.c.pos 0 k0 (z (φ n))) := by
      rw [← hq]
      exact (hg.2.2.2.2.1.2.2 (p (φ n)) (hpΩ (φ n))).2.1 k0 _ (hzd (φ n))
    have hv : (g.frame k0 (z (φ n))).symm
        (g.coreField (p (φ n)) (w.fld (p (φ n)) (ξ (φ n))) k0 (z (φ n))) =
        w.fld (p (φ n)) (ξ (φ n)) (q (φ n)) := by
      rw [← hq]
      exact (g.frame k0 (z (φ n))).symm_apply_apply _
    change g.tube.exp (g.u 0 (g.c.pos 0 k0 (z (φ n))))
        ((g.frame k0 (z (φ n))).symm
          (g.coreField (p (φ n)) (w.fld (p (φ n)) (ξ (φ n))) k0 (z (φ n)))) =
      g.tube.exp (g.u (p (φ n)) (q (φ n))) (w.fld (p (φ n)) (ξ (φ n)) (q (φ n)))
    rw [hu, hv]
  have hcar0 : x0 ∈ (g.D.S.input.Dpt i0).carrier := by
    refine (isClosed_divisor i0).mem_of_tendsto himg ?_
    filter_upwards [hdis] with n hn
    rw [← (Prod.mk.inj hn).1]
    exact hcar (φ n)
  -- identify the limit with the central intersection point
  have hfib : g.D.S.P.F.fibre (g.D.base 0) = g.D.S.P.F.fibre g.D.S.s := congrArg _ hbase
  let q' : g.D.S.P.F.fibre g.D.S.s :=
    ⟨(g.c.pos 0 k0 z0).val, hfib.le (g.c.pos 0 k0 z0).2⟩
  have hu0 : x0 = g.D.S.center.map q' := hg.2.2.2.2.1.1 q' (g.c.pos 0 k0 z0) rfl
  have hq' : q' = g.D.S.center.pts i0 :=
    (hg.2.2.2.2.2.1 i0).2.2 q' hcl0 (by rw [← hu0]; exact hcar0)
  have hwin : ∀ᶠ n in atTop, (q (φ n)).val ∈ g.branch i0 := by
    have hmem : (g.c.pos 0 k0 z0).val ∈ g.branch i0 := by
      have h := (hg.2.2.2.2.2.1 i0).2.1
      rw [← hq'] at h
      exact h
    exact hsrc.eventually ((hg.2.2.2.2.2.1 i0).1.mem_nhds hmem)
  have hint0 : x0 ∈ (g.D.S.input.Dpt i0).interior := by
    rw [hu0, hq']
    exact center_pts_interior (w := w) hg hw i0
  have hbd : ∀ᶠ n in atTop, (w.tuple (p (φ n)) (ξ (φ n))).map (q (φ n)) ∉
      (g.D.S.input.Dpt i0).bdry :=
    himg.eventually (eventually_notMem_bdry i0 hint0)
  obtain ⟨n, hn, hw1, hb⟩ := (hdis.and (hwin.and hbd)).exists
  have hi : i (φ n) = i0 := (Prod.mk.inj hn).1
  apply hbad (φ n)
  rw [hi]
  exact ⟨hw1, by rw [← hi]; exact hcar (φ n), hb⟩

/-- Near the center the marked points are the only points of the closed
windows which lie on the divisors. -/
theorem crossing_eq_pts (hg : g.Good) (hw : w.Good) :
    ∃ r > 0, ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      ξ ∈ w.dom p ∧ ∀ i,
        (w.pts p ξ i).val ∈ g.branch i ∧
        (w.tuple p ξ).map (w.pts p ξ i) ∈ (g.D.S.input.Dpt i).interior ∧
        ∀ q : g.D.C p, q.val ∈ closure (g.branch i) →
          (w.tuple p ξ).map q ∈ (g.D.S.input.Dpt i).carrier → q = w.pts p ξ i := by
  obtain ⟨r1, hr1, h1⟩ := crossing hg hw
  obtain ⟨r2, hr2, h2⟩ := eventually_dom hw
  refine ⟨min r1 r2, lt_min hr1 hr2, ?_⟩
  filter_upwards [h1, h2, hw.2.2.2.2.2] with p hp1 hp2 hp3 ξ hξ
  have hdom := hp2 ξ (hξ.trans (min_le_right _ _))
  refine ⟨hdom, fun i => ?_⟩
  obtain ⟨hx, hpts, -⟩ := hp3.2.1.1 ξ hdom
  refine ⟨(hpts i).1, (hpts i).2.1, fun q hq hcar => ?_⟩
  obtain ⟨hb, hi⟩ := hp1 ξ (hξ.trans (min_le_left _ _)) i q hq hcar
  obtain ⟨q1, -, huniq⟩ := hdom.2.2.2 i
  rw [huniq q ⟨hb, hi⟩, huniq (w.pts p ξ i) ⟨(hpts i).1, (hpts i).2.1⟩]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
