import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Frame
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface

/-! Pardon B.3.1–3: the pregluing map and the frames of the compact part. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- A chart at a point with a single lift covers a neighbourhood of its image. -/
theorem chart_image_nhds {K F : Type} [TopologicalSpace K] [CompactSpace K] [ChartedSpace ℂ K]
    [IsManifold 𝓘(ℝ,ℂ) ∞ K] [TopologicalSpace F] [T2Space F] {ν : K → F} (hν : Continuous ν)
    (hs : Function.Surjective ν) {f : PlaneCoord → K} {U : Set PlaneCoord} (hU : IsOpen U)
    {z : PlaneCoord} (hz : z ∈ U) (hf : ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ∞ f U)
    (hd : Function.Bijective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) f z))
    (huniq : ∀ y, ν y = ν (f z) → y = f z) :
    (fun z => ν (f z)) '' U ∈ 𝓝 (ν (f z)) := by
  obtain ⟨g, hg, hgx, hfg, _⟩ := local_inverse (E := PlaneCoord) (F := ℂ) hU hz hf hd
  have hfU : f '' U ∈ 𝓝 (f z) := by
    have h1 : ∀ᶠ y in 𝓝 (f z), g y ∈ U :=
      hg.continuousAt.preimage_mem_nhds (by rw [hgx]; exact hU.mem_nhds hz)
    filter_upwards [h1, hfg] with y a b
    exact ⟨g y, a, b⟩
  have := image_mem_nhds_of_unique hν hs huniq hfU
  rwa [image_image] at this

theorem proved : PreglueProblem := by
  intro I A hsel T hT had P d W K B hw hp hn hcl hc _
  letI : TopologicalSpace I.Mod := I.τ I.B
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  obtain ⟨hTs, hTt, hTexp, hTlog, hTpt, hT0, hTinv, hTsym⟩ := hT
  obtain ⟨hNglob, hNloc⟩ := hn
  haveI : T2Space (presentation P).S.P.T := A.S.P.geom.total_hausdorff
  have hb0 : P.base 0 = A.S.s := hp.2.2.2.1
  have h0Ω : (0 : GWChartParameters P.N P.b) ∈ P.Ω := hp.2.2.1
  have h01 : ∀ j : Fin P.N, (0 : GWChartParameters P.N P.b).1 j = 0 := fun _ => rfl
  -- the central map, read on the fibre over `0`
  set u0 : (presentation P).C 0 → I.X := fun q => A.S.center.map
    ⟨q.val, by have h := q.2; change A.S.P.F.proj q.val = P.base 0 at h; rw [hb0] at h; exact h⟩
    with hu0def
  have hU0 : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun z => u0 (((presentation P).norm 0).ν z)) := by
    have key : ∀ s (_ : s = A.S.s), ∀ (hm : ∀ z : (A.S.P.geom.norm s).surface.carrier,
        A.S.P.F.proj ((A.S.P.geom.norm s).ν z).val = A.S.s),
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞
          (fun z => A.S.center.map ⟨((A.S.P.geom.norm s).ν z).val, hm z⟩) := by
      intro s hs hm
      subst hs
      exact (selected_center A hsel).choose_spec.1
    exact key (P.base 0) hb0 (fun z => by
      have h := (((presentation P).norm 0).ν z).2
      change A.S.P.F.proj (((presentation P).norm 0).ν z).val = P.base 0 at h
      rw [hb0] at h
      exact h)
  have hTdiag : ∀ x : I.X, (x, x) ∈ T.target := by
    intro x
    have h1 := (hTinv _ (hT0 x).1).1
    change (x, T.exp x 0) ∈ T.target at h1
    rwa [(hT0 x).2.1] at h1
  have hTlog0 : ∀ x : I.X, T.log x x = 0 := by
    intro x
    have h1 := (hTinv _ (hT0 x).1).2
    change T.log x (T.exp x 0) = 0 at h1
    rwa [(hT0 x).2.1] at h1
  have hTexplog : ∀ x y, (x, y) ∈ T.target → T.exp x (T.log x y) = y :=
    fun x y hxy => (hTsym x y hxy).2.2.1
  -- the tubes at the nodes
  set node : Fin P.N → I.X := fun j => u0 (d.pair 0 j 0) with hnode
  have htube : ∀ j : Fin P.N, ∃ U : Set I.X, TubeWindow T (node j) U ∧
      ∀ q ∈ ann 0 2, u0 (d.pair 0 j q) ∈ U := by
    intro j
    have hmem : (d.pair 0 j 0).val ∈ A.S.P.F.fibre A.S.s := by
      have h := (d.pair 0 j 0).2
      change A.S.P.F.proj (d.pair 0 j 0).val = P.base 0 at h
      rwa [hb0] at h
    set z : Central A := ⟨(d.pair 0 j 0).val, hmem⟩ with hz
    have hnreg : z.val ∉ regular A.S := by
      intro hreg
      exact ((hNloc 0 h0Ω).1 (d.pair 0 j 0)).mpr ⟨j, h01 j, rfl⟩ hreg
    refine ⟨W z, hw z hnreg, fun q hq => ?_⟩
    have hmemq : (d.pair 0 j q).val ∈ A.S.P.F.fibre A.S.s := by
      have h := (d.pair 0 j q).2
      change A.S.P.F.proj (d.pair 0 j q).val = P.base 0 at h
      rwa [hb0] at h
    exact hcl.2 j z rfl ⟨(d.pair 0 j q).val, hmemq⟩ ⟨q, hq, rfl⟩
  choose Wn hWn hWmem using htube
  -- the two branches
  set L : Fin P.N → Bool → ℂ → I.V := fun j b t => T.log (node j) (u0 (d.pair 0 j (inc b t)))
    with hLdef
  have hL0 : ∀ j b, L j b 0 = 0 := by
    intro j b
    change T.log (node j) (u0 (d.pair 0 j (inc b 0))) = 0
    rw [inc_zero]
    exact hTlog0 _
  have hLtar : ∀ j b (t : ℂ), ‖t‖ < 2 → (node j, u0 (d.pair 0 j (inc b t))) ∈ T.target :=
    fun j b t ht => ((hWn j).2.2 _ (hWmem j _ (inc_mem ht))).1
  have hLsrc : ∀ j b (t : ℂ), ‖t‖ < 2 → ∀ τ ∈ Icc (0:ℝ) 1,
      (⟨node j, τ • L j b t⟩ : I.TX) ∈ T.source :=
    fun j b t ht τ hτ => (((hWn j).2.2 _ (hWmem j _ (inc_mem ht))).2 τ hτ).1
  have hLexp : ∀ j b (t : ℂ), ‖t‖ < 2 → T.exp (node j) (L j b t) = u0 (d.pair 0 j (inc b t)) :=
    fun j b t ht => hTexplog _ _ (hLtar j b t ht)
  -- lengths
  have hlen : ∀ p ∈ P.Ω, ∀ j : Fin P.N, p.1 j ≠ 0 → 4 < length (p.1 j) :=
    fun p hp' j => (((hNloc p hp').2.2) j).1
  have hpairc : ∀ p ∈ P.Ω, ∀ j : Fin P.N,
      ContinuousOn (fun q : ℂ × ℂ => d.pair p j q) (ann (p.1 j) 2) := by
    intro p hp' j
    have h2 : ContinuousOn (fun q : ℂ × ℂ => (d.pair p j q).val) (ann (p.1 j) 2) :=
      (hNglob j).2.continuousOn.comp (continuous_const.prod_mk continuous_id).continuousOn
        (fun q hq => ⟨hp', hq⟩)
    exact continuousOn_iff_continuous_restrict.mpr
      (continuous_induced_rng.mpr (continuousOn_iff_continuous_restrict.mp h2))
  -- the map
  classical
  set u : ∀ p, (presentation P).C p → I.X := fun p q =>
    if hd : ∃ i, ∃ z ∈ disk 2, d.pos p i z = q then
      u0 (d.pos 0 hd.choose hd.choose_spec.choose)
    else if hn' : ∃ j, q ∈ d.pair p j '' ann (p.1 j) (5/4) then
      T.exp (node hn'.choose) (necked (p.1 hn'.choose) (L hn'.choose) (d.xy hn'.choose q.val))
    else u0 (((presentation P).norm 0).ν
      (Classical.choice ((presentation P).norm 0).surface.nonempty))
    with hudef
  have hA : ∀ p ∈ P.Ω, ∀ i (z : PlaneCoord), z ∈ disk 2 →
      u p (d.pos p i z) = u0 (d.pos 0 i z) := by
    intro p hp' i z hz
    obtain ⟨_,_,_,_,hover,_,_,_⟩ := hc.2 p hp'
    have hd : ∃ i', ∃ z' ∈ disk 2, d.pos p i' z' = d.pos p i z := ⟨i, z, hz, rfl⟩
    have e : u p (d.pos p i z) = u0 (d.pos 0 hd.choose hd.choose_spec.choose) := by
      simp only [hudef]
      exact dif_pos hd
    rw [e]
    obtain ⟨hz', heq⟩ := hd.choose_spec.choose_spec
    exact congrArg u0 ((hover _ _ hz' i z hz).mp heq)
  have h12 : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
  -- a point of a disk on an annulus has one coordinate of size more than `e⁻¹`
  have hC : ∀ p ∈ P.Ω, ∀ (j : Fin P.N) (w : ℂ × ℂ), w ∈ ann (p.1 j) (5/4) →
      d.pair p j w ∈ d.disks p 2 → ∃ b, Real.exp (-1) < ‖cmp b w‖ := by
    intro p hp' j w hwm hdw
    obtain ⟨_,_,hdisj,hpatch,_,_,_,_⟩ := hc.2 p hp'
    have hw2 : w ∈ ann (p.1 j) 2 := ann_mono (by norm_num) hwm
    by_contra hcon
    push_neg at hcon
    have hb1 : ‖w.1‖ ≤ Real.exp (-1) := hcon true
    have hb2 : ‖w.2‖ ≤ Real.exp (-1) := hcon false
    have hsmall : ∃ b, ‖cmp b w‖ < Real.exp (-1) := by
      by_contra hcon'
      push_neg at hcon'
      have e1 : ‖w.1‖ = Real.exp (-1) := le_antisymm hb1 (hcon' true)
      have e2 : ‖w.2‖ = Real.exp (-1) := le_antisymm hb2 (hcon' false)
      have hprod : ‖p.1 j‖ = Real.exp (-2) := by
        rw [← hwm.1, norm_mul, e1, e2, ← Real.exp_add]
        norm_num
      have ha : p.1 j ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hprod
        exact absurd hprod.symm (Real.exp_pos _).ne'
      have hl4 := hlen p hp' j ha
      unfold length at hl4
      rw [hprod, Real.log_exp] at hl4
      norm_num at hl4
    obtain ⟨b, hb⟩ := hsmall
    -- shrink the other coordinate
    set cur : ℝ → ℂ × ℂ := fun τ =>
      if b then (w.1 / (1 - (τ:ℂ)), (1 - (τ:ℂ)) * w.2)
      else ((1 - (τ:ℂ)) * w.1, w.2 / (1 - (τ:ℂ))) with hcur
    have h1c : ContinuousAt (fun τ : ℝ => (1 - (τ:ℂ))) 0 :=
      (continuous_const.sub Complex.continuous_ofReal).continuousAt
    have h2c : (1 - ((0:ℝ):ℂ)) ≠ 0 := by simp
    have hne1 : ∀ᶠ τ : ℝ in 𝓝 0, (1 - (τ:ℂ)) ≠ 0 := h1c.eventually_ne h2c
    have hcur0 : cur 0 = w := by
      cases b <;> simp [hcur]
    have hcurc : ContinuousAt cur 0 := by
      cases b
      · exact (h1c.mul continuousAt_const).prod (continuousAt_const.div h1c h2c)
      · exact (continuousAt_const.div h1c h2c).prod (h1c.mul continuousAt_const)
    have hprodc : ∀ᶠ τ : ℝ in 𝓝 0, (cur τ).1 * (cur τ).2 = p.1 j := by
      filter_upwards [hne1] with τ hτ
      rw [← hwm.1]
      cases b
      · change (1 - (τ:ℂ)) * w.1 * (w.2 / (1 - (τ:ℂ))) = w.1 * w.2
        field_simp
        try ring
      · change w.1 / (1 - (τ:ℂ)) * ((1 - (τ:ℂ)) * w.2) = w.1 * w.2
        field_simp
        try ring
    have hcurm : ∀ᶠ τ : ℝ in 𝓝 0, cur τ ∈ ann (p.1 j) 2 := by
      have n1 : ContinuousAt (fun τ => ‖(cur τ).1‖) 0 := hcurc.fst.norm
      have n2 : ContinuousAt (fun τ => ‖(cur τ).2‖) 0 := hcurc.snd.norm
      have l1 : ‖(cur 0).1‖ < 2 := by rw [hcur0]; exact hw2.2.1
      have l2 : ‖(cur 0).2‖ < 2 := by rw [hcur0]; exact hw2.2.2
      filter_upwards [hprodc, n1.eventually_lt_const l1, n2.eventually_lt_const l2] with τ a1 a2 a3
      exact ⟨a1, a2, a3⟩
    have hcont : Tendsto (fun τ => d.pair p j (cur τ)) (𝓝 0) (𝓝 (d.pair p j w)) := by
      have h1 : Tendsto cur (𝓝 0) (𝓝[ann (p.1 j) 2] w) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, hcurm⟩
        have := hcurc.tendsto
        rwa [hcur0] at this
      exact (hpairc p hp' j w hw2).tendsto.comp h1
    -- and the disks are a neighbourhood of the limit
    have hdn : d.disks p 2 ∈ 𝓝 (d.pair p j w) := by
      obtain ⟨i, z, hz, hpz⟩ := hdw
      have hreg : (d.pos p i z).val ∈ (presentation P).reg := ((hpatch i).2 z hz).1
      have h1 := chart_image_nhds ((presentation P).norm p).continuous
        ((presentation P).norm p).onto (f := d.patch p i) (U := disk 2) Metric.isOpen_ball hz
        (hpatch i).1 ((hpatch i).2 z hz).2
        (fun y hy => (((presentation P).norm p).unique_lift _ _ hreg hy.symm).symm)
      rw [← hpz]
      exact mem_of_superset h1 (by rintro q ⟨z', hz', rfl⟩; exact ⟨i, z', hz', rfl⟩)
    have hmid : ∀ᶠ τ : ℝ in 𝓝[>] 0, cur τ ∈ ann (p.1 j) (Real.exp (-1)) := by
      have hsm : ∀ᶠ τ : ℝ in 𝓝 0, ‖cmp b (cur τ)‖ < Real.exp (-1) := by
        have n1 : ContinuousAt (fun τ => ‖cmp b (cur τ)‖) 0 :=
          ((contDiff_cmp b).continuous.continuousAt.comp hcurc).norm
        refine n1.eventually_lt_const ?_
        change ‖cmp b (cur 0)‖ < Real.exp (-1)
        rw [hcur0]
        exact hb
      have hot : ∀ᶠ τ : ℝ in 𝓝[>] 0, ‖cmp (!b) (cur τ)‖ < Real.exp (-1) := by
        filter_upwards [Ioo_mem_nhdsWithin_Ioi' (show (0:ℝ) < 1 by norm_num)] with τ hτ
        have e : cmp (!b) (cur τ) = (1 - (τ:ℂ)) * cmp (!b) w := by
          cases b <;> rfl
        have hn1 : ‖(1 - (τ:ℂ))‖ = 1 - τ := by
          rw [show (1 - (τ:ℂ)) = ((1 - τ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hτ.2])]
        rw [e, norm_mul, hn1]
        have h1 : ‖cmp (!b) w‖ ≤ Real.exp (-1) := hcon (!b)
        have h2 : (1 - τ) * ‖cmp (!b) w‖ ≤ (1 - τ) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hτ.2])
        have h3 : (1 - τ) * Real.exp (-1) < Real.exp (-1) := by
          have := mul_pos hτ.1 (Real.exp_pos (-1))
          linarith
        linarith
      filter_upwards [hot, hsm.filter_mono nhdsWithin_le_nhds,
        hprodc.filter_mono nhdsWithin_le_nhds] with τ a1 a2 a3
      refine ⟨a3, ?_, ?_⟩
      · cases b
        · exact a1
        · exact a2
      · cases b
        · exact a2
        · exact a1
    have h1 : ∀ᶠ τ : ℝ in 𝓝[>] 0, d.pair p j (cur τ) ∈ d.disks p 2 :=
      (hcont.eventually hdn).filter_mono nhdsWithin_le_nhds
    obtain ⟨τ, t1, t2⟩ := (h1.and hmid).exists
    exact Set.disjoint_left.mp hdisj t1 ⟨j, _, t2, rfl⟩
  -- the value on the neck
  have hB : ∀ p ∈ P.Ω, ∀ (j : Fin P.N) (w : ℂ × ℂ), w ∈ ann (p.1 j) (5/4) →
      u p (d.pair p j w) = T.exp (node j) (necked (p.1 j) (L j) w) := by
    intro p hp' j w hwm
    have hw2 : w ∈ ann (p.1 j) 2 := ann_mono (by norm_num) hwm
    by_cases hd : ∃ i, ∃ z ∈ disk 2, d.pos p i z = d.pair p j w
    · obtain ⟨i, z, hz, hpz⟩ := hd
      obtain ⟨b, hb⟩ := hC p hp' j w hwm ⟨i, z, hz, hpz⟩
      obtain ⟨_,_,_,_,_,hcollar,_,_⟩ := hc.2 p hp'
      have hpos : 0 < ‖cmp b w‖ := lt_trans (Real.exp_pos _) hb
      have hne : cmp b w ≠ 0 := norm_pos_iff.mp hpos
      have hlt : ‖cmp b w‖ < 5/4 := cmp_norm_lt hwm b
      have hs1 : -Real.log ‖cmp b w‖ < 1 := by
        have := Real.log_lt_log (Real.exp_pos _) hb
        rw [Real.log_exp] at this
        linarith
      have hs0 : -1/4 < -Real.log ‖cmp b w‖ := by
        have := Real.log_le_sub_one_of_pos hpos
        linarith
      obtain ⟨y, hy, hy1⟩ := disc_surj hne
      have hyI : y 1 ∈ Ioo (-(1:ℝ)/4) 1 := by
        rw [hy1]; exact ⟨hs0, hs1⟩
      have hywide : y ∈ wide (p.1 j) := by
        refine ⟨hyI.1, ?_⟩
        by_cases ha : p.1 j = 0
        · exact Or.inl ha
        · refine Or.inr ?_
          have := hlen p hp' j ha
          linarith [hyI.2]
      have hend : d.endPt p j b y = d.pair p j w := by
        rw [((((hNloc p hp').2.2 j).2.2.2 b).2 y hywide).1, box_eq hwm.1 hy]
      have hend0 : d.endPt 0 j b y = d.pair 0 j (inc b (cmp b w)) := by
        have e : d.endPt 0 j b y = d.pair 0 j (box 0 b y) :=
          ((((hNloc 0 h0Ω).2.2 j).2.2.2 b).2 y ⟨hyI.1, Or.inl (h01 j)⟩).1
        rw [e, box_zero, hy]
      have hmove : d.pos 0 i z = d.pair 0 j (inc b (cmp b w)) := by
        rw [← hend0]
        exact (hcollar i z hz j b y hyI).mp (hpz.trans hend.symm)
      rw [← hpz, hA p hp' i z hz, hmove, necked_strong (L j) (hL0 j) (p.1 j) (hlen p hp' j) w
        hwm.1 b hne hs1]
      exact (hLexp j b _ (lt_trans hlt (by norm_num))).symm
    · have hn' : ∃ j', d.pair p j w ∈ d.pair p j' '' ann (p.1 j') (5/4) := ⟨j, w, hwm, rfl⟩
      have e : u p (d.pair p j w) = T.exp (node hn'.choose)
          (necked (p.1 hn'.choose) (L hn'.choose) (d.xy hn'.choose (d.pair p j w).val)) := by
        simp only [hudef]
        rw [dif_neg hd, dif_pos hn']
      have hj : hn'.choose = j := by
        by_contra hne
        obtain ⟨w', hw', he⟩ := hn'.choose_spec
        exact Set.disjoint_left.mp ((hNloc p hp').2.1 _ _ hne)
          ⟨w', ann_mono (by norm_num) hw', he⟩ ⟨w, hw2, rfl⟩
      rw [e, hj]
      have hxy : d.xy j (d.pair p j w).val = w := ((hNloc p hp').2.2 j).2.2.1 w hw2
      rw [hxy]
  -- disks and annuli cover every fibre
  have hcov : ∀ p ∈ P.Ω, ∀ q : (presentation P).C p,
      (∃ i, ∃ z ∈ disk 1, d.pos p i z = q) ∨ ∃ j, ∃ w ∈ ann (p.1 j) (5/4), d.pair p j w = q := by
    intro p hp' q
    obtain ⟨_,hcv,_,_,_,_,_,_⟩ := hc.2 p hp'
    by_cases h : q ∈ d.middle p (Real.exp (-1/4))
    · obtain ⟨j, w, hwm, e⟩ := h
      have h1 : Real.exp (-1/4) ≤ 5/4 := by
        have : Real.exp (-1/4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        linarith
      exact Or.inr ⟨j, w, ann_mono h1 hwm, e⟩
    · obtain ⟨i, z, hz, e⟩ := hcv h
      exact Or.inl ⟨i, z, hz, e⟩
  have hu0 : u 0 = u0 := by
    funext q
    rcases hcov 0 h0Ω q with ⟨i, z, hz, rfl⟩ | ⟨j, w, hwm, rfl⟩
    · exact hA 0 h0Ω i z (h12 hz)
    · rw [hB 0 h0Ω j w hwm]
      have ha : (0 : GWChartParameters P.N P.b).1 j = 0 := h01 j
      have hprod : w.1 * w.2 = 0 := hwm.1.trans ha
      obtain ⟨b, hb⟩ : ∃ b, cmp (!b) w = 0 := by
        rcases mul_eq_zero.mp hprod with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      have ew : inc b (cmp b w) = w := inc_cmp hb
      have en : necked ((0 : GWChartParameters P.N P.b).1 j) (L j) w = L j b (cmp b w) := by
        rw [ha]
        conv_lhs => rw [← ew]
        exact necked_zero_inc (L j) (hL0 j) b _
      have h2 : ‖cmp b w‖ < 2 := lt_trans (cmp_norm_lt hwm b) (by norm_num)
      change T.exp (node j) (necked ((0 : GWChartParameters P.N P.b).1 j) (L j) w) =
        u0 (d.pair 0 j w)
      rw [en, hLexp j b _ h2, ew]
  -- smoothness of the two branches
  have hLs : ∀ (j : Fin P.N) (b : Bool), ContDiffOn ℝ ∞ (L j b) (Metric.ball 0 2) := by
    intro j b t ht
    have ht2 : ‖t‖ < 2 := mem_ball_zero_iff.mp ht
    let N0 := (presentation P).norm 0
    have hQ : IsOpen (d.pair 0 j '' ann 0 2) := ((hNloc 0 h0Ω).2.2 j).2.1
    have hgP : ∀ w ∈ ann 0 2, d.xy j (d.pair 0 j w).val = w := ((hNloc 0 h0Ω).2.2 j).2.2.1
    have hg : ContinuousOn (fun q : (presentation P).C 0 => d.xy j q.val)
        (d.pair 0 j '' ann 0 2) :=
      (hNglob j).1.continuousOn.comp continuous_subtype_val.continuousOn
        (by rintro q ⟨w, hw', rfl⟩; exact ⟨0, h0Ω, w, hw', rfl⟩)
    have hP0 : ContinuousOn (fun w => d.pair 0 j w) (ann 0 2) := hpairc 0 h0Ω j
    have hfib : (N0.ν ⁻¹' {d.pair 0 j 0}).Finite := by
      have hns : (d.pair 0 j 0).val ∉ (presentation P).reg :=
        ((hNloc 0 h0Ω).1 (d.pair 0 j 0)).mpr ⟨j, h01 j, rfl⟩
      obtain ⟨z1, z2, _, hz12⟩ := N0.two_lifts _ hns
      exact (Set.toFinite {z1, z2}).subset (fun q hq => (hz12 q).mp hq)
    obtain ⟨ζ, hζ, haxis⟩ := one_axis N0.ν N0.continuous N0.onto (fun w => d.pair 0 j w)
      (fun q => d.xy j q.val) hQ hg hgP hP0 hfib b t ht2
    set O : Set N0.surface.carrier := N0.ν ⁻¹' (d.pair 0 j '' ann 0 2) with hOdef
    have hO : IsOpen O := hQ.preimage N0.continuous
    have hm : inc b t ∈ ann 0 2 := inc_mem ht2
    have hζO : ζ ∈ O := ⟨_, hm, hζ.symm⟩
    have hgzs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ) ∞ (fun z => d.xy j (N0.ν z).val) O :=
      (hNglob j).1.comp N0.smooth.contMDiffOn (by
        rintro z ⟨w, hw', e⟩; exact ⟨0, h0Ω, w, hw', congrArg Subtype.val e⟩)
    set f : N0.surface.carrier → ℂ := fun z => cmp b (d.xy j (N0.ν z).val) with hfdef
    have hfs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f O :=
      (contDiff_cmp b).contMDiff.comp_contMDiffOn hgzs
    have hfζ : f ζ = t := by
      change cmp b (d.xy j (N0.ν ζ).val) = t
      rw [hζ, hgP _ hm, cmp_inc]
    have hPb : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+A.S.stab.ℓ)) ∞
        (fun s => (d.pair 0 j (inc b s)).val) (Metric.ball 0 2) := by
      have h1 : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,GWChartParameters P.N P.b × (ℂ × ℂ)) ∞
          (fun s : ℂ => ((0 : GWChartParameters P.N P.b), inc b s)) :=
        (contDiff_const.prod (contDiff_inc b)).contMDiff
      exact (hNglob j).2.comp h1.contMDiffOn
        (fun s hs => ⟨h0Ω, inc_mem (mem_ball_zero_iff.mp hs)⟩)
    have heq : (fun z => (N0.ν z).val) =ᶠ[𝓝 ζ] (fun s => (d.pair 0 j (inc b s)).val) ∘ f := by
      filter_upwards [hO.mem_nhds hζO, haxis] with z hzO hz0
      obtain ⟨w, hw', e⟩ := hzO
      have hgw : d.xy j (N0.ν z).val = w := by rw [← e]; exact hgP w hw'
      have hzero : cmp (!b) w = 0 := by
        rw [← hgw]; exact hz0
      change (N0.ν z).val = (d.pair 0 j (inc b (cmp b (d.xy j (N0.ν z).val)))).val
      rw [hgw, inc_cmp hzero, e]
    have hfd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ :=
      (hfs.contMDiffAt (hO.mem_nhds hζO)).mdifferentiableAt (by exact_mod_cast le_top)
    have hPd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+A.S.stab.ℓ))
        (fun s => (d.pair 0 j (inc b s)).val) (f ζ) := by
      have hmem : f ζ ∈ Metric.ball (0:ℂ) 2 := by rw [hfζ]; exact ht
      exact (hPb.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)).mdifferentiableAt
        (by exact_mod_cast le_top)
    have hinj : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) := by
      intro v w e
      apply N0.immersion ζ
      have e1 := heq.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,TotalModel I.g (I.n+A.S.stab.ℓ)))
      have e2 := mfderiv_comp ζ hPd hfd
      rw [e2] at e1
      have ev := DFunLike.congr_fun e1 v
      have ew := DFunLike.congr_fun e1 w
      exact ev.trans ((congrArg _ e).trans ew.symm)
    have hbij : Function.Bijective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) := by
      refine ⟨hinj, ?_⟩
      have key : ∀ F' : ℂ →L[ℝ] ℂ, Function.Injective F' → Function.Surjective F' :=
        fun F' h => LinearMap.surjective_of_injective (f := F'.toLinearMap) h
      exact key (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) hinj
    obtain ⟨k, hk, hkx, hfk, _⟩ := local_inverse (E := ℂ) (F := ℂ) hO hζO hfs hbij
    rw [hfζ] at hk hkx hfk
    have hsmooth : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞
        (fun s => T.log (node j) (u0 (N0.ν (k s)))) t := by
      have h1 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun s => u0 (N0.ν (k s))) t :=
        (hU0.contMDiffAt (x := k t)).comp t hk
      have h2 : ContMDiffAt 𝓘(ℝ,ℂ) (𝓘(ℝ,I.V).prod 𝓘(ℝ,I.V)) ∞
          (fun s => (node j, u0 (N0.ν (k s)))) t := contMDiffAt_const.prod_mk h1
      have hmem : (node j, u0 (N0.ν (k t))) ∈ T.target := by
        rw [hkx, hζ]; exact hLtar j b t ht2
      have h3 := (hTlog.contMDiffAt (hTt.mem_nhds hmem)).comp t h2
      exact (fibre_iff (node j) (fun s => T.log (node j) (u0 (N0.ν (k s)))) t).mp h3
    have hev : L j b =ᶠ[𝓝 t] fun s => T.log (node j) (u0 (N0.ν (k s))) := by
      have hkO : ∀ᶠ s in 𝓝 t, k s ∈ O ∧ cmp (!b) (d.xy j (N0.ν (k s)).val) = 0 := by
        have h1 : Tendsto k (𝓝 t) (𝓝 ζ) := by
          have := hk.continuousAt.tendsto
          rwa [hkx] at this
        exact h1.eventually
          (Filter.Eventually.and (show ∀ᶠ z in 𝓝 ζ, z ∈ O from hO.mem_nhds hζO) haxis)
      filter_upwards [hkO, hfk] with s hs hfs'
      obtain ⟨⟨w, hw', e⟩, hz0⟩ := hs
      have hgw : d.xy j (N0.ν (k s)).val = w := by rw [← e]; exact hgP w hw'
      have hzero : cmp (!b) w = 0 := by
        rw [← hgw]; exact hz0
      have hcs : cmp b w = s := by
        rw [← hgw]; exact hfs'
      have hν : N0.ν (k s) = d.pair 0 j (inc b s) := by
        have hinc : inc b s = w := by rw [← hcs]; exact inc_cmp hzero
        rw [hinc]
        exact e.symm
      change T.log (node j) (u0 (d.pair 0 j (inc b s))) = T.log (node j) (u0 (N0.ν (k s)))
      rw [hν]
    exact ((contMDiffAt_iff_contDiffAt.mp hsmooth).congr_of_eventuallyEq hev).contDiffWithinAt
  -- frames of the compact part
  have hui : ∀ i, ContMDiffOn 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) ∞ (fun z => u0 (d.pos 0 i z)) (disk 2) :=
    fun i => hU0.comp_contMDiffOn ((hc.2 0 h0Ω).2.2.2.1 i).1
  have hframe : ∀ i, ∃ F : PlaneCoord → I.V ≃ₗ[ℝ] I.V,
      ContMDiffOn 𝓘(ℝ,PlaneCoord × I.V) 𝓘(ℝ,I.V).tangent ∞
        (fun t : PlaneCoord × I.V => (⟨u0 (d.pos 0 i t.1), F t.1 t.2⟩ : I.TX))
        (disk 2 ×ˢ univ) :=
    fun i => frame_exists T.pt T.target hTt hTdiag hTpt (fun x v => (hT0 x).2.2.2 v)
      (fun z => u0 (d.pos 0 i z)) (hui i)
  choose F hF using hframe
  refine ⟨u, fun i z => (F i z).symm.trans (modelFrame I), ?_, ?_, ?_⟩
  · intro z q hzq
    change u 0 q = A.S.center.map z
    rw [hu0]
    exact congrArg A.S.center.map (Subtype.ext hzq.symm)
  · intro i
    change ContMDiffOn 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,I.V).tangent ∞
      (fun t : PlaneCoord × I.R =>
        (⟨u 0 (d.pos 0 i t.1), F i t.1 ((modelFrame I).symm t.2)⟩ : I.TX)) (disk 2 ×ˢ univ)
    rw [hu0]
    have h1 : ContMDiff 𝓘(ℝ,PlaneCoord × I.R) 𝓘(ℝ,PlaneCoord × I.V) ∞
        (fun t : PlaneCoord × I.R => (t.1, (modelFrame I).symm t.2)) :=
      (contDiff_fst.prod ((LinearMap.toContinuousLinearMap
        (modelFrame I).symm.toLinearMap).contDiff.comp contDiff_snd)).contMDiff
    exact (hF i).comp h1.contMDiffOn (fun t ht => ⟨ht.1, mem_univ _⟩)
  · intro p hp'
    change p ∈ P.Ω at hp'
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun x => u p (((presentation P).norm p).ν x))
      intro x
      obtain ⟨_,_,_,hpatch,_,_,_,_⟩ := hc.2 p hp'
      let Np := (presentation P).norm p
      rcases hcov p hp' (Np.ν x) with ⟨i, z0, hz0, e⟩ | ⟨j, w, hwm, e⟩
      · have hz2 : z0 ∈ disk 2 := h12 hz0
        have hreg : (d.pos p i z0).val ∈ (presentation P).reg := ((hpatch i).2 z0 hz2).1
        have hx : d.patch p i z0 = x := Np.unique_lift _ _ hreg e
        obtain ⟨k, hk, hkx, hfk, _⟩ := local_inverse (E := PlaneCoord) (F := ℂ)
          (f := d.patch p i) (U := disk 2) Metric.isOpen_ball hz2 (hpatch i).1
          ((hpatch i).2 z0 hz2).2
        rw [hx] at hk hkx hfk
        have h1 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun y => u0 (d.pos 0 i (k y))) x := by
          have h2 : ContMDiffAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) ∞ (fun z => u0 (d.pos 0 i z)) (k x) := by
            rw [hkx]
            exact (hui i).contMDiffAt (Metric.isOpen_ball.mem_nhds hz2)
          exact h2.comp x hk
        refine h1.congr_of_eventuallyEq ?_
        have hmem : ∀ᶠ y in 𝓝 x, k y ∈ disk 2 :=
          hk.continuousAt.preimage_mem_nhds (by rw [hkx]; exact Metric.isOpen_ball.mem_nhds hz2)
        filter_upwards [hmem, hfk] with y hy1 hy2
        change u p (Np.ν y) = u0 (d.pos 0 i (k y))
        rw [← hA p hp' i (k y) hy1]
        change u p (Np.ν y) = u p (Np.ν (d.patch p i (k y)))
        rw [hy2]
      · have hw2 : w ∈ ann (p.1 j) 2 := ann_mono (by norm_num) hwm
        have hQ : IsOpen (d.pair p j '' ann (p.1 j) 2) := ((hNloc p hp').2.2 j).2.1
        have hgP : ∀ w' ∈ ann (p.1 j) 2, d.xy j (d.pair p j w').val = w' :=
          ((hNloc p hp').2.2 j).2.2.1
        set O : Set Np.surface.carrier := Np.ν ⁻¹' (d.pair p j '' ann (p.1 j) 2) with hOdef
        have hO : IsOpen O := hQ.preimage Np.continuous
        have hxO : x ∈ O := ⟨w, hw2, e⟩
        have hgs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ) ∞ (fun z => d.xy j (Np.ν z).val) O :=
          (hNglob j).1.comp Np.smooth.contMDiffOn (by
            rintro z ⟨w', hw', e'⟩; exact ⟨p, hp', w', hw', congrArg Subtype.val e'⟩)
        have hgx : d.xy j (Np.ν x).val = w := by rw [← e]; exact hgP w hw2
        have hgc := hgs.contMDiffAt (hO.mem_nhds hxO)
        have hne : p.1 j ≠ 0 → w.1 ≠ 0 ∧ w.2 ≠ 0 :=
          fun ha => mul_ne_zero_iff.mp (hwm.1.symm ▸ ha)
        have hFs : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞
            (fun y => necked (p.1 j) (L j) (d.xy j (Np.ν y).val)) x := by
          have h1 : ContDiffAt ℝ ∞ (necked (p.1 j) (L j)) (d.xy j (Np.ν x).val) := by
            rw [hgx]
            exact necked_contDiffAt (L j) (hLs j) (p.1 j) w (lt_trans hwm.2.1 (by norm_num))
              (lt_trans hwm.2.2 (by norm_num)) hne
          exact h1.contMDiffAt.comp x hgc
        obtain ⟨b, τ, hτ, hbr⟩ := necked_branch (L j) (hL0 j) (p.1 j) (hlen p hp' j) w hwm.1
        have hsrc : (⟨node j, (necked (p.1 j) (L j) (d.xy j (Np.ν x).val) : I.V)⟩ : I.TX)
            ∈ T.source := by
          rw [hgx, hbr]
          exact hLsrc j b _ (lt_trans (cmp_norm_lt hwm b) (by norm_num)) τ hτ
        have h2 := (fibre_iff (node j)
          (fun y => necked (p.1 j) (L j) (d.xy j (Np.ν y).val)) x).mpr hFs
        have h3 := (hTexp.contMDiffAt (hTs.mem_nhds hsrc)).comp x h2
        refine h3.congr_of_eventuallyEq ?_
        have hcont : ContinuousAt (fun y => d.xy j (Np.ν y).val) x := hgc.continuousAt
        have m1 : ∀ᶠ y in 𝓝 x, ‖(d.xy j (Np.ν y).val).1‖ < 5/4 :=
          hcont.fst.norm.eventually_lt_const
            (by change ‖(d.xy j (Np.ν x).val).1‖ < 5/4; rw [hgx]; exact hwm.2.1)
        have m2 : ∀ᶠ y in 𝓝 x, ‖(d.xy j (Np.ν y).val).2‖ < 5/4 :=
          hcont.snd.norm.eventually_lt_const
            (by change ‖(d.xy j (Np.ν x).val).2‖ < 5/4; rw [hgx]; exact hwm.2.2)
        filter_upwards [hO.mem_nhds hxO, m1, m2] with y hy a1 a2
        obtain ⟨w', hw', e'⟩ := hy
        have hg' : d.xy j (Np.ν y).val = w' := by rw [← e']; exact hgP w' hw'
        have a1' : ‖w'.1‖ < 5/4 := by rw [← hg']; exact a1
        have a2' : ‖w'.2‖ < 5/4 := by rw [← hg']; exact a2
        change u p (Np.ν y) = T.exp (node j) (necked (p.1 j) (L j) (d.xy j (Np.ν y).val))
        rw [hg', ← e']
        exact hB p hp' j w' ⟨hw'.1, a1', a2'⟩
    · intro i z hz
      change u p (d.pos p i z) = u 0 (d.pos 0 i z)
      rw [hu0]
      exact hA p hp' i z hz
    · intro i
      have htip := tips_fixed
        (⟨presentation P, d, T, blend, partitionOf blend, u, fun _ => modelFrame I,
          fun i z => (F i z).symm.trans (modelFrame I), B⟩ : G I) hc
        (fun p' hp'' i' z hz => by
          change u p' (d.pos p' i' z) = u 0 (d.pos 0 i' z)
          rw [hu0]; exact hA p' hp'' i' z hz) p hp' i
      have hx : u p ⟨A.S.P.F.mark (Fin.natAdd I.n i) (P.base p), A.S.P.F.mark_section _ _⟩ =
          A.S.center.map ⟨A.S.P.F.mark (Fin.natAdd I.n i) A.S.s, A.S.P.F.mark_section _ _⟩ := by
        refine Eq.trans htip ?_
        change u 0 ⟨A.S.P.F.mark (Fin.natAdd I.n i) (P.base 0), A.S.P.F.mark_section _ _⟩ = _
        rw [hu0]
        exact congrArg A.S.center.map
          (Subtype.ext (congrArg (A.S.P.F.mark (Fin.natAdd I.n i)) hb0))
      change ∀ᶠ v : I.V in 𝓝 0,
        T.exp (u p ⟨A.S.P.F.mark (Fin.natAdd I.n i) (P.base p), A.S.P.F.mark_section _ _⟩) v ∈
            A.S.stab.D.interior ↔
          v ∈ A.S.stab.D.tangent
            (u p ⟨A.S.P.F.mark (Fin.natAdd I.n i) (P.base p), A.S.P.F.mark_section _ _⟩)
      rw [hx]
      exact had i
    · intro j
      refine ⟨fun h0 => ?_, fun b y hy => ?_⟩
      · change p.1 j = 0 at h0
        change u p (d.pair p j 0) = u 0 (d.pair 0 j 0)
        have h00 : (0 : ℂ × ℂ) ∈ ann (p.1 j) (5/4) :=
          ⟨by rw [h0]; exact mul_zero _, by norm_num, by norm_num⟩
        rw [hB p hp' j 0 h00, necked_origin (L j) (hL0 j), (hT0 _).2.1, hu0]
      · change valid (p.1 j) (y 1) at hy
        have hy4 : -1/4 < y 1 := lt_of_lt_of_le (by norm_num) hy.1
        have hw' : box (p.1 j) b y ∈ ann (p.1 j) (5/4) := box_mem b hy
        have hywide : y ∈ wide (p.1 j) := ⟨hy4, hy.2.imp_right fun h => by linarith⟩
        have hend : d.endPt p j b y = d.pair p j (box (p.1 j) b y) :=
          ((((hNloc p hp').2.2 j).2.2.2 b).2 y hywide).1
        have hx : u p (d.endPt p j b y) =
            T.exp (node j) (necked (p.1 j) (L j) (box (p.1 j) b y)) := by
          rw [hend]; exact hB p hp' j _ hw'
        have hold : ∀ (b' : Bool) (z : PlaneCoord), -1/4 < z 1 →
            T.log (u 0 (d.pair 0 j 0)) (u 0 (d.endPt 0 j b' (plane (z 1) (z 0)))) =
              L j b' (disc z) := by
          intro b' z hz
          have e : d.endPt 0 j b' z = d.pair 0 j (box 0 b' z) :=
            ((((hNloc 0 h0Ω).2.2 j).2.2.2 b').2 z ⟨hz, Or.inl (h01 j)⟩).1
          rw [plane_eta, e, box_zero, hu0]
        let g : G I := ⟨presentation P, d, T, blend, partitionOf blend, u, fun _ => modelFrame I,
          fun i z => (F i z).symm.trans (modelFrame I), B⟩
        have hflat : G.flat g p j b (y 1, y 0) = necked (p.1 j) (L j) (box (p.1 j) b y) := by
          by_cases ha : p.1 j = 0
          · have e : G.flat g p j b (y 1, y 0) = G.old g j b (y 1, y 0) := if_pos ha
            have e' : G.old g j b (y 1, y 0) = L j b (disc y) := hold b y hy4
            rw [e, e', ha, box_zero, necked_zero_inc (L j) (hL0 j)]
          · have e : G.flat g p j b (y 1, y 0) = pregluedBubbleMap blend.χ (length (p.1 j))
                (twist (p.1 j)) (G.old g j b) (G.old g j (!b)) (y 1, y 0) := if_neg ha
            have hS : 0 ≤ length (p.1 j) := by linarith [hlen p hp' j ha]
            have hy6 : y 1 ≤ 6 * length (p.1 j) := hy.2.resolve_left ha
            have hseam : G.old g j (!b)
                (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0)) =
                  L j (!b) (p.1 j / disc y) := by
              have := hold (!b) (seam (p.1 j) y)
                (by change -1/4 < 6 * length (p.1 j) - y 1; linarith)
              rw [disc_seam ha] at this
              exact this
            have hfirst : G.old g j b (y 1, y 0) = L j b (disc y) := hold b y hy4
            rw [e, preglue_eq_sum blend hS, necked_collar (L j) ha, hseam, hfirst]
            rfl
        obtain ⟨b', τ, hτ, hbr⟩ :=
          necked_branch (L j) (hL0 j) (p.1 j) (hlen p hp' j) _ hw'.1
        have hn2 : ‖cmp b' (box (p.1 j) b y)‖ < 2 := lt_trans (cmp_norm_lt hw' b') (by norm_num)
        have hnodeg : g.u 0 (g.c.pair 0 j 0) = node j := by
          change u 0 (d.pair 0 j 0) = u0 (d.pair 0 j 0)
          rw [hu0]
        refine ⟨?_, ?_, ?_⟩
        · change u p (d.endPt p j b y) = T.exp (g.u 0 (g.c.pair 0 j 0)) (G.flat g p j b (y 1, y 0))
          rw [hx, hflat, hnodeg]
        · change (⟨g.u 0 (g.c.pair 0 j 0), G.flat g p j b (y 1, y 0)⟩ : I.TX) ∈ T.source
          rw [hflat, hbr, hnodeg]
          exact hLsrc j b' _ hn2 τ hτ
        · change (u 0 (d.endPt 0 j b y), u p (d.endPt p j b y)) ∈ T.target
          have e0 : d.endPt 0 j b y = d.pair 0 j (inc b (disc y)) := by
            have e : d.endPt 0 j b y = d.pair 0 j (box 0 b y) :=
              ((((hNloc 0 h0Ω).2.2 j).2.2.2 b).2 y ⟨hy4, Or.inl (h01 j)⟩).1
            rw [e, box_zero]
          have hd1 : ‖disc y‖ < 2 := by
            rw [norm_disc]
            have : Real.exp (-(y 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hy.1])
            linarith
          rw [hx, hbr, hu0, e0]
          exact (((hWn j).2.2 _ (hWmem j _ (inc_mem hn2))).2 τ hτ).2 _ (hWmem j _ (inc_mem hd1))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
