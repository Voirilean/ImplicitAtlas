import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.PregluingClass.NeckLimit

/-! Continuity of the preglued family map at every point of the central fibre,
yielding an open neighbourhood of the diagonal in the total space on which nearby
values of `g.u p` and `g.u 0` stay inside any prescribed open neighbourhood of the
diagonal in `I.X`. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.PregluingClass

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

variable {I : Context}

private theorem totalMap_continuousAt_central {g : G I} (hg : g.Good) (q₀ : g.D.C 0) :
    ContinuousAt (totalMap g) q₀.val := by
  letI := I.J.ac.manifold
  haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
  have hΩopen : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbaseOpen : IsOpen (g.D.base '' g.D.Ω) := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinv : LeftInvOn g.D.inv g.D.base g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hinvCont : ContinuousOn g.D.inv (g.D.base '' g.D.Ω) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.continuousOn
  by_cases hdisk : q₀ ∈ g.c.disks 0 2
  · obtain ⟨i, z₀, hz₀, hq₀⟩ := hdisk
    set U := g.D.Ω ×ˢ disk 2
    have hCi := hg.2.1.1 i
    have hopen : IsOpen (g.c.fromDisk i '' U) := hCi.1
    have hmem : q₀.val ∈ g.c.fromDisk i '' U :=
      ⟨(0, z₀), ⟨h0Ω, hz₀⟩, congrArg Subtype.val hq₀⟩
    have hcont_pos : ContinuousOn (fun z : PlaneCoord => g.u 0 (g.c.pos 0 i z)) (disk 2) := by
      have hU0 : Continuous (fun z : g.D.Riem 0 => g.u 0 ((g.D.norm 0).ν z)) :=
        (hg.2.2.2.2.1.2.2 0 h0Ω).1.continuous
      have hpatch : ContinuousOn (g.c.patch 0 i) (disk 2) :=
        ((hg.2.1.2 0 h0Ω).2.2.2.1 i).1.continuousOn
      exact hU0.comp_continuousOn hpatch
    have hcont_coord : ContinuousOn (g.c.coord i) (g.c.fromDisk i '' U) := hCi.2.2.2.continuousOn
    have hcont_rhs : ContinuousAt (fun w => g.u 0 (g.c.pos 0 i (g.c.coord i w).2)) q₀.val := by
      have h1 : ContinuousAt (fun w => (g.c.coord i w).2) q₀.val :=
        (continuous_snd.comp_continuousOn hcont_coord).continuousAt (hopen.mem_nhds hmem)
      have h2 : (g.c.coord i q₀.val).2 = z₀ := by
        have := hCi.2.1 (show (0, z₀) ∈ U from ⟨h0Ω, hz₀⟩)
        change g.c.coord i (g.c.pos 0 i z₀).val = (0, z₀) at this
        rw [hq₀] at this
        exact congrArg Prod.snd this
      exact (hcont_pos.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [h2]; exact hz₀))).comp h1
    refine hcont_rhs.congr ?_
    filter_upwards [hopen.mem_nhds hmem] with w hw
    obtain ⟨⟨p, z⟩, ⟨hp, hz⟩, rfl⟩ := hw
    have hcz : g.c.coord i (g.c.pos p i z).val = (p, z) := hCi.2.1 ⟨hp, hz⟩
    rw [totalMap_apply hg hp (g.c.pos p i z), (hg.2.2.2.2.1.2.2 p hp).2.1 i z hz, hcz]
  · have hnot1 : q₀ ∉ g.c.disks 0 1 := fun h => hdisk (by
      obtain ⟨i, z, hz, rfl⟩ := h
      exact ⟨i, z, Metric.ball_subset_ball (by norm_num) hz, rfl⟩)
    have hmid : q₀ ∈ g.c.middle 0 (Real.exp (-1/4)) := by
      by_contra h
      exact hnot1 ((hg.2.1.2 0 h0Ω).2.1 h)
    obtain ⟨j, z₀, hz₀, hq₀⟩ := hmid
    have hexp_lt : Real.exp (-(1 : ℝ) / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hz₀1 : z₀ ∈ ann 0 1 := ⟨hz₀.1, hz₀.2.1.trans hexp_lt, hz₀.2.2.trans hexp_lt⟩
    obtain ⟨K, hKc, hKnhds, hKsub⟩ := exists_compact_subset hΩopen h0Ω
    have hbaseK_open : IsOpen (g.D.base '' interior K) := by
      have heq : g.D.base '' interior K = (g.D.base '' g.D.Ω) ∩ g.D.inv ⁻¹' interior K := by
        ext b
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨⟨p, hKsub (interior_subset hp), rfl⟩, by
            rw [Set.mem_preimage, hinv (hKsub (interior_subset hp))]; exact hp⟩
        · rintro ⟨⟨p, hp, rfl⟩, hpi⟩
          rw [Set.mem_preimage, hinv hp] at hpi
          exact ⟨p, hpi, rfl⟩
      rw [heq]
      exact hinvCont.isOpen_inter_preimage hbaseOpen isOpen_interior
    have hCi_closed : ∀ i : Fin g.c.m,
        IsClosed (g.c.fromDisk i '' (K ×ˢ Metric.closedBall 0 1)) := fun i =>
      ((hKc.prod (isCompact_closedBall 0 1)).image_of_continuousOn
        ((hg.2.1.1 i).2.2.1.continuousOn.mono (Set.prod_mono hKsub
          (Metric.closedBall_subset_ball (by norm_num))))).isClosed
    have hCi_miss : ∀ i : Fin g.c.m,
        q₀.val ∉ g.c.fromDisk i '' (K ×ˢ Metric.closedBall 0 1) := by
      rintro i ⟨⟨p, z⟩, ⟨hpK, hz⟩, hEq⟩
      have hp0 : p = 0 := by
        have hproj : g.D.base p = g.D.base 0 := by
          have := congrArg g.D.S.P.F.proj hEq
          exact (g.c.pos p i z).property.symm.trans (this.trans q₀.property)
        exact (hinv (hKsub hpK)).symm.trans ((congrArg g.D.inv hproj).trans (hinv h0Ω))
      subst hp0
      exact hdisk ⟨i, z, Metric.closedBall_subset_ball (by norm_num) hz, Subtype.ext hEq⟩
    let Al : Fin g.D.N → Set (g.D.P × (ℂ × ℂ)) := fun l =>
      {t | t.1 ∈ K ∧ t.2.1 * t.2.2 = t.1.1 l ∧
        ‖t.2.1‖ ≤ Real.exp (-1/4) ∧ ‖t.2.2‖ ≤ Real.exp (-1/4)}
    let Ml : Fin g.D.N → Set g.D.S.P.T := fun l =>
      (fun t : g.D.P × (ℂ × ℂ) => (g.c.pair t.1 l t.2).val) '' Al l
    have hMl_closed : ∀ l : Fin g.D.N, IsClosed (Ml l) := fun l => by
      have hAc : IsCompact (Al l) := by
        refine (hKc.prod ((isCompact_closedBall (0:ℂ) (Real.exp (-1/4))).prod
          (isCompact_closedBall (0:ℂ) (Real.exp (-1/4))))).of_isClosed_subset ?_ ?_
        · have h1 : IsClosed {t : g.D.P × (ℂ × ℂ) | t.1 ∈ K} := hKc.isClosed.preimage continuous_fst
          have h2 : IsClosed {t : g.D.P × (ℂ × ℂ) | t.2.1 * t.2.2 = t.1.1 l} :=
            isClosed_eq ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))
              ((continuous_apply l).comp (continuous_fst.comp continuous_fst))
          have h3 : IsClosed {t : g.D.P × (ℂ × ℂ) | ‖t.2.1‖ ≤ Real.exp (-1/4)} :=
            isClosed_le (continuous_fst.comp continuous_snd).norm continuous_const
          have h4 : IsClosed {t : g.D.P × (ℂ × ℂ) | ‖t.2.2‖ ≤ Real.exp (-1/4)} :=
            isClosed_le (continuous_snd.comp continuous_snd).norm continuous_const
          exact h1.inter (h2.inter (h3.inter h4))
        · rintro ⟨p, z⟩ ⟨hpK, _, h1, h2⟩
          exact ⟨hpK, mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr h2⟩
      have hAsub : Al l ⊆ {t | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 l) 2} := by
        rintro ⟨p, z⟩ ⟨hpK, hmul, h1, h2⟩
        exact ⟨hKsub hpK, hmul, lt_of_le_of_lt h1 (by linarith), lt_of_le_of_lt h2 (by linarith)⟩
      exact (hAc.image_of_continuousOn ((hg.2.2.1.1 l).2.continuousOn.mono hAsub)).isClosed
    have hMl_miss : ∀ l : Fin g.D.N, l ≠ j → q₀.val ∉ Ml l := by
      rintro l hlj ⟨⟨p, z⟩, ⟨hpK, hmul, h1, h2⟩, hEq⟩
      have hp0 : p = 0 := by
        have hproj : g.D.base p = g.D.base 0 := by
          have := congrArg g.D.S.P.F.proj hEq
          exact (g.c.pair p l z).property.symm.trans (this.trans q₀.property)
        exact (hinv (hKsub hpK)).symm.trans ((congrArg g.D.inv hproj).trans (hinv h0Ω))
      subst hp0
      have hdisj := (hg.2.2.1.2 0 h0Ω).2.1 j l hlj.symm
      exact Set.disjoint_left.mp hdisj
        ⟨z₀, ⟨hz₀.1, by linarith [hz₀.2.1], by linarith [hz₀.2.2]⟩, hq₀⟩
        ⟨z, ⟨hmul, by linarith, by linarith⟩, Subtype.ext hEq⟩
    let W : Set g.D.S.P.T :=
      (g.D.S.P.F.proj ⁻¹' (g.D.base '' interior K)) ∩
      (⋃ i : Fin g.c.m, g.c.fromDisk i '' (K ×ˢ Metric.closedBall 0 1))ᶜ ∩
      (⋃ l : {l : Fin g.D.N // l ≠ j}, Ml l.val)ᶜ
    have hWopen : IsOpen W :=
      ((hbaseK_open.preimage g.D.S.P.hol.continuous).inter
        (isClosed_iUnion_of_finite hCi_closed).isOpen_compl).inter
        (isClosed_iUnion_of_finite fun l : {l : Fin g.D.N // l ≠ j} => hMl_closed l.val).isOpen_compl
    have hq₀W : q₀.val ∈ W := by
      refine ⟨⟨⟨0, hKnhds, q₀.property.symm⟩, ?_⟩, ?_⟩
      · simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact hCi_miss
      · simp only [mem_compl_iff, mem_iUnion, not_exists]
        intro l
        exact hMl_miss l.val l.property
    have hWmem : ∀ w ∈ W, ∃ p ∈ K, ∃ z ∈ ann (p.1 j) 1,
        g.D.inv (g.D.S.P.F.proj w) = p ∧ g.c.xy j w = z ∧ (g.c.pair p j z).val = w := by
      intro w ⟨⟨⟨p, hpI, hpb⟩, hnotD⟩, hnotM⟩
      have hpK : p ∈ K := interior_subset hpI
      have hpΩ : p ∈ g.D.Ω := hKsub hpK
      have hpinv : g.D.inv (g.D.S.P.F.proj w) = p := by rw [← hpb, hinv hpΩ]
      let q : g.D.C p := ⟨w, hpb.symm⟩
      have hqnot1 : q ∉ g.c.disks p 1 := by
        rintro ⟨i, z, hz, hqz⟩
        apply hnotD
        exact mem_iUnion.mpr ⟨i, (p, z), ⟨hpK, Metric.ball_subset_closedBall hz⟩, congrArg Subtype.val hqz⟩
      have hqmid : q ∈ g.c.middle p (Real.exp (-1/4)) := by
        by_contra h
        exact hqnot1 ((hg.2.1.2 p hpΩ).2.1 h)
      obtain ⟨l, z, hz, hql⟩ := hqmid
      have hlj : l = j := by
        by_contra hne
        apply hnotM
        exact mem_iUnion.mpr ⟨⟨l, hne⟩, (p, z), ⟨hpK, hz.1, hz.2.1.le, hz.2.2.le⟩,
          congrArg Subtype.val hql⟩
      subst hlj
      have hz1 : z ∈ ann (p.1 l) 1 := ⟨hz.1, hz.2.1.trans hexp_lt, hz.2.2.trans hexp_lt⟩
      have hz2 : z ∈ ann (p.1 l) 2 := ⟨hz.1, by linarith [hz1.2.1], by linarith [hz1.2.2]⟩
      have hxy : g.c.xy l w = z := by
        have hEq : w = (g.c.pair p l z).val := (congrArg Subtype.val hql).symm
        rw [hEq]
        exact ((hg.2.2.1.2 p hpΩ).2.2 l).2.2.1 z hz2
      exact ⟨p, hpK, z, hz1, hpinv, hxy, congrArg Subtype.val hql⟩
    set S : Set (g.D.P × (ℂ × ℂ)) := {t | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 1}
    let φ : g.D.S.P.T → g.D.P × (ℂ × ℂ) := fun w => (g.D.inv (g.D.S.P.F.proj w), g.c.xy j w)
    have hφ0 : φ q₀.val = (0, z₀) := by
      have hp0 : g.D.inv (g.D.S.P.F.proj q₀.val) = 0 := by
        rw [q₀.property, hinv h0Ω]
      have hz0' : g.c.xy j q₀.val = z₀ := by
        rw [← hq₀]
        exact ((hg.2.2.1.2 0 h0Ω).2.2 j).2.2.1 z₀ ⟨hz₀1.1, by linarith [hz₀1.2.1], by linarith [hz₀1.2.2]⟩
      exact Prod.ext hp0 hz0'
    have hφ_cont : ContinuousAt φ q₀.val := by
      have h1 : ContinuousAt (fun w => g.D.inv (g.D.S.P.F.proj w)) q₀.val :=
        (hinvCont.continuousAt (hbaseOpen.mem_nhds ⟨0, h0Ω, q₀.property.symm⟩)).comp
          g.D.S.P.hol.continuous.continuousAt
      have h2 : ContinuousAt (g.c.xy j) q₀.val := by
        have hsub : W ⊆ {q | ∃ p ∈ g.D.Ω, ∃ z ∈ ann (p.1 j) 2, (g.c.pair p j z).val = q} := by
          intro w hw
          obtain ⟨p, hpK, z, hz1, _, _, hEq⟩ := hWmem w hw
          exact ⟨p, hKsub hpK, z, ⟨hz1.1, by linarith [hz1.2.1], by linarith [hz1.2.2]⟩, hEq⟩
        exact ((hg.2.2.1.1 j).1.continuousOn.mono hsub).continuousAt (hWopen.mem_nhds hq₀W)
      exact h1.prod h2
    have hφ_tend : Tendsto φ (𝓝 q₀.val) (𝓝[S] (0, z₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hφ0 ▸ hφ_cont.tendsto, ?_⟩
      filter_upwards [hWopen.mem_nhds hq₀W] with w hw
      obtain ⟨p, hpK, z, hz1, hpinv, hxy, _⟩ := hWmem w hw
      exact ⟨by show g.D.inv (g.D.S.P.F.proj w) ∈ g.D.Ω; rw [hpinv]; exact hKsub hpK,
        by show g.c.xy j w ∈ ann ((g.D.inv (g.D.S.P.F.proj w)).1 j) 1; rw [hpinv, hxy]; exact hz1⟩
    have hexp_cont : ContinuousAt (g.tube.exp (g.node j)) (neckVec g j 0 z₀) :=
      (exp_smooth hg (g.node j)).continuousOn.continuousAt
        ((expDom_open hg (g.node j)).mem_nhds (neckVec_zero_mem_expDom hg j hz₀1))
    have htend : Tendsto (fun w => g.tube.exp (g.node j) (neckVec g j ((φ w).1.1 j) (φ w).2))
        (𝓝 q₀.val) (𝓝 (totalMap g q₀.val)) := by
      have hval : g.tube.exp (g.node j) (neckVec g j 0 z₀) = totalMap g q₀.val := by
        rw [totalMap_apply hg h0Ω q₀, ← hq₀, preglue_eq_exp_neckVec hg h0Ω j hz₀1]
        rfl
      rw [← hval]
      exact hexp_cont.tendsto.comp ((tendsto_neckVec hg j hz₀1).comp hφ_tend)
    refine htend.congr' ?_
    filter_upwards [hWopen.mem_nhds hq₀W] with w hw
    obtain ⟨p, hpK, z, hz1, hpinv, hxy, hEq⟩ := hWmem w hw
    have hpΩ : p ∈ g.D.Ω := hKsub hpK
    change g.tube.exp (g.node j) (neckVec g j ((g.D.inv (g.D.S.P.F.proj w)).1 j) (g.c.xy j w)) =
      totalMap g w
    rw [hpinv, hxy, ← hEq, totalMap_apply hg hpΩ (g.c.pair p j z),
      preglue_eq_exp_neckVec hg hpΩ j hz1]

/-- For any open neighbourhood `N_X` of the diagonal in `I.X`, there is an open
neighbourhood `U` of the diagonal in `g.D.S.P.T` such that `U`-close points in a nearby
fibre and the central fibre have `N_X`-close images under `g.u`. -/
theorem exists_close_total_nhd {g : G I} (hg : g.Good)
    {N_X : Set (I.X × I.X)} (hN_open : IsOpen N_X) (hN_diag : Set.diagonal I.X ⊆ N_X) :
    ∃ U : Set (g.D.S.P.T × g.D.S.P.T), IsOpen U ∧ Set.diagonal g.D.S.P.T ⊆ U ∧
      ∀ p ∈ g.D.Ω, ∀ (q : g.D.C p) (q₀ : g.D.C 0),
        (q.val, q₀.val) ∈ U → (g.u p q, g.u 0 q₀) ∈ N_X := by
  haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0 : g.D.base 0 = g.D.S.s := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set K : Set g.D.S.P.T := g.D.S.P.F.proj ⁻¹' {g.D.S.s}
  have hK_compact : IsCompact K := g.D.S.P.proper {g.D.S.s} isCompact_singleton
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hpoint : ∀ w ∈ K, ∃ O : Set g.D.S.P.T, IsOpen O ∧ w ∈ O ∧
      ∀ x ∈ O, ∀ y ∈ O, (totalMap g x, totalMap g y) ∈ N_X := by
    intro w hw
    have hq₀ : g.D.S.P.F.proj w = g.D.base 0 := by rw [hb0]; exact hw
    have hcont : ContinuousAt (totalMap g) w := totalMap_continuousAt_central hg ⟨w, hq₀⟩
    have hpair : ContinuousAt (fun p : g.D.S.P.T × g.D.S.P.T =>
        (totalMap g p.1, totalMap g p.2)) (w, w) :=
      ContinuousAt.prod
        (ContinuousAt.comp (g := totalMap g) (f := Prod.fst) (x := (w, w))
          hcont continuous_fst.continuousAt)
        (ContinuousAt.comp (g := totalMap g) (f := Prod.snd) (x := (w, w))
          hcont continuous_snd.continuousAt)
    have hnhds : (fun p : g.D.S.P.T × g.D.S.P.T => (totalMap g p.1, totalMap g p.2)) ⁻¹' N_X ∈
        𝓝 (w, w) := hpair (hN_open.mem_nhds (hN_diag rfl))
    rw [nhds_prod_eq] at hnhds
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hnhds
    obtain ⟨O, hOsub, hOopen, hwO⟩ := mem_nhds_iff.mp (Filter.inter_mem hA hB)
    exact ⟨O, hOopen, hwO, fun x hx y hy => @hAB (x, y) ⟨(hOsub hx).1, (hOsub hy).2⟩⟩
  choose O hO_open hwO hO_close using fun w : K => hpoint w.val w.property
  obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover (fun w : K => O w) (fun w => hO_open w)
    (fun w hw => Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hwO ⟨w, hw⟩⟩)
  refine ⟨(⋃ w ∈ s, O w ×ˢ O w) ∪ (Kᶜ ×ˢ Kᶜ), ?_, ?_, ?_⟩
  · exact (isOpen_biUnion fun w _ => (hO_open w).prod (hO_open w)).union
      (hK_closed.isOpen_compl.prod hK_closed.isOpen_compl)
  · rintro ⟨x, y⟩ (hxy : x = y)
    subst hxy
    by_cases hx : x ∈ K
    · left
      obtain ⟨w, hws, hxw⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion₂.mpr ⟨w, hws, hxw, hxw⟩
    · exact Or.inr ⟨hx, hx⟩
  · intro p hp q q₀ hmem
    have hq₀K : q₀.val ∈ K := by
      change g.D.S.P.F.proj q₀.val = g.D.S.s
      rw [← hb0]
      exact q₀.property
    rcases hmem with h1 | h2
    · obtain ⟨w, _, hqw, hq₀w⟩ := Set.mem_iUnion₂.mp h1
      rw [← totalMap_apply hg hp q, ← totalMap_apply hg h0Ω q₀]
      exact hO_close w q.val hqw q₀.val hq₀w
    · exact absurd hq₀K h2.2

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.PregluingClass
end
