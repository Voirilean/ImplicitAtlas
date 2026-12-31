import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresResidual
import ImplicitAtlas.Specs.Full.GW.AtlasPlumbing
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble.Basic

/-!
# Uniform Tube Entry for Small Source Sections

Proves that for a good geometric family `g` and good fibre spaces `S`, there exists a uniform
radius `R > 0` such that for all `p` sufficiently close to `0`, all `x : S.X p` with `‖x‖ < R`,
and all points `q : g.D.C p`, the tangent vector `(g.u p q, S.fld p x q)` lies in `g.tube.source`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Full.GW.AtlasPlumbing
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

section Helpers

theorem plane_one (s t : ℝ) : plane s t 1 = s := by
  change ![t, s] 1 = s; simp

theorem plane_zero (s t : ℝ) : plane s t 0 = t := by
  change ![t, s] 0 = t; simp

theorem bubbleEnd_isConstant_unique {ι : Type*} [Fintype ι]
    {f : PlaneCoord → ι → ℝ} {c₁ c₂ : ι → ℝ}
    (h₁ : PieceKind.bubbleEnd.IsConstant f c₁)
    (h₂ : PieceKind.bubbleEnd.IsConstant f c₂) : c₁ = c₂ := by
  by_contra hne
  have hpos : 0 < ‖c₁ - c₂‖ := norm_sub_pos_iff.mpr hne
  obtain ⟨R₁, hR₁⟩ := h₁ (‖c₁ - c₂‖ / 2) (half_pos hpos)
  obtain ⟨R₂, hR₂⟩ := h₂ (‖c₁ - c₂‖ / 2) (half_pos hpos)
  let s : ℝ := max 1 (max R₁ R₂)
  have hs0 : 0 < plane s 0 1 := by
    rw [plane_one]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs1 : R₁ ≤ plane s 0 1 := by
    rw [plane_one]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hs2 : R₂ ≤ plane s 0 1 := by
    rw [plane_one]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have d1 := hR₁ (plane s 0) hs0 hs1
  have d2 := hR₂ (plane s 0) hs0 hs2
  have htri : ‖c₁ - c₂‖ ≤ ‖f (plane s 0) - c₁‖ + ‖f (plane s 0) - c₂‖ := by
    have heq : c₁ - c₂ = -(f (plane s 0) - c₁) + (f (plane s 0) - c₂) := by abel
    rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

theorem piece_distance_nonneg {a : ℂ} {y : PlaneCoord} (hy : valid a (y 1)) :
    (0 : ℝ) ≤ (if a = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length a)).region.distance y := by
  split_ifs with ha
  · change 0 ≤ y 1 - 0; linarith [hy.1]
  · change 0 ≤ min (y 1 - 0) (6 * length a - y 1)
    rcases hy.2 with rfl | hle
    · exact False.elim (ha rfl)
    · exact le_min (by linarith [hy.1]) (by linarith)

theorem compact_zero_ball_mem_open {α β γ : Type*}
    [TopologicalSpace α] [NormedAddCommGroup β] [TopologicalSpace γ]
    {K : Set α} (hK : IsCompact K) {U : Set γ} (hU : IsOpen U)
    {F : α × β → γ} (hF : ContinuousOn F (K ×ˢ Set.univ))
    (h0 : ∀ k ∈ K, F (k, 0) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ K, ∀ w : β, ‖w‖ < ε → F (k, w) ∈ U := by
  classical
  have hmem : ∀ k : α, ∃ V : Set α, ∃ r : ℝ,
      IsOpen V ∧ (k ∈ K → k ∈ V) ∧ 0 < r ∧
      (k ∈ K → ∀ a ∈ K ∩ V, ∀ w : β, ‖w‖ < r → F (a, w) ∈ U) := by
    intro k
    by_cases hk : k ∈ K
    · have hcont : ContinuousWithinAt F (K ×ˢ Set.univ) (k, (0 : β)) := hF (k, 0) ⟨hk, trivial⟩
      have hnhds : F ⁻¹' U ∈ 𝓝[K ×ˢ Set.univ] (k, (0 : β)) := hcont (hU.mem_nhds (h0 k hk))
      rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.mem_prod_iff] at hnhds
      obtain ⟨S, hS, T, hT, hST⟩ := hnhds
      rw [mem_nhdsWithin] at hS
      obtain ⟨V, hVo, hkV, hVS⟩ := hS
      rw [Metric.mem_nhds_iff] at hT
      obtain ⟨r, hr, hrT⟩ := hT
      refine ⟨V, r, hVo, fun _ => hkV, hr, fun _ a ha w hw => ?_⟩
      exact hST (mk_mem_prod (hVS ⟨ha.2, ha.1⟩) (hrT (by simpa [Metric.mem_ball] using hw)))
    · exact ⟨∅, 1, isOpen_empty, fun h => False.elim (hk h), zero_lt_one, fun h => False.elim (hk h)⟩
  choose V r hVo hkV hr hVr using hmem
  obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image (fun k _ => hVo k)
    (fun k hk => mem_iUnion₂.mpr ⟨k, hk, hkV k hk⟩)
  let tf := htfin.toFinset
  by_cases hte : tf.Nonempty
  · let ε := tf.inf' hte r
    have hε : 0 < ε := (Finset.lt_inf'_iff hte).2 fun k _ => hr k
    refine ⟨ε, hε, fun a ha w hw => ?_⟩
    rcases mem_iUnion₂.1 (htcov ha) with ⟨k, hk, haV⟩
    have hkf : k ∈ tf := htfin.mem_toFinset.mpr hk
    exact hVr k (htK hk) a ⟨ha, haV⟩ w (lt_of_lt_of_le hw (Finset.inf'_le r hkf))
  · rw [Finset.not_nonempty_iff_eq_empty] at hte
    refine ⟨1, zero_lt_one, fun a ha _ _ => ?_⟩
    rcases mem_iUnion₂.1 (htcov ha) with ⟨k, hk, _⟩
    have hkf : k ∈ tf := htfin.mem_toFinset.mpr hk
    simp [hte] at hkf

theorem exists_pos_le_fin {n : ℕ} (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ r i := by
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · exact ⟨Finset.univ.inf' h r, (Finset.lt_inf'_iff h).2 fun i _ => hr i,
      fun i => Finset.inf'_le r (Finset.mem_univ i)⟩
  · exact ⟨1, zero_lt_one, fun i => False.elim (h ⟨i, Finset.mem_univ i⟩)⟩

end Helpers

section TubeEntry

variable {I : Context} {g : G I}

local instance (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

theorem hg_isOpen_Ω (hg : g.Good) : IsOpen g.D.Ω :=
  hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem hg_zero_mem_Ω (hg : g.Good) : (0 : g.D.P) ∈ g.D.Ω :=
  hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem t2Space_total (g : G I) (x₀ : I.X) : T2Space g.D.S.P.T := by
  have ht2_prod : T2Space (g.D.S.P.T × I.X) := by
    let gm := g.D.S.input.graphMetric
    have h : @T2Space _ gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      letI : MetricSpace (g.D.S.P.T × I.X) := gm.metric
      infer_instance
    rwa [gm.compatible] at h
  refine ⟨fun a b hab => ?_⟩
  have hne : (a, x₀) ≠ (b, x₀) := fun h => hab (congrArg Prod.fst h)
  obtain ⟨U, V, hUo, hVo, haU, hbV, hdisj⟩ := t2_separation hne
  have hcont : Continuous (fun c : g.D.S.P.T => (c, x₀)) := continuous_id.prod_mk continuous_const
  exact ⟨(fun c => (c, x₀)) ⁻¹' U, (fun c => (c, x₀)) ⁻¹' V,
    hUo.preimage hcont, hVo.preimage hcont, haU, hbV, hdisj.preimage _⟩

theorem continuousOn_tube_log_right (hg : g.Good) (x : I.X) :
    ContinuousOn (fun y => g.tube.log x y) {y | (x, y) ∈ g.tube.target} := by
  letI := I.J.ac.manifold
  have hlog : ContinuousOn (fun z : I.X × I.X => (⟨z.1, g.tube.log z.1 z.2⟩ : I.TX))
      g.tube.target := hg.2.2.2.1.2.2.2.1.continuousOn
  have hslice : ContinuousOn (fun y : I.X => (⟨x, g.tube.log x y⟩ : I.TX))
      {y | (x, y) ∈ g.tube.target} :=
    hlog.comp (continuousOn_const.prod continuousOn_id) (fun _ hy => hy)
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x
  have htriv : ContinuousOn (fun y : I.X => (e ⟨x, g.tube.log x y⟩).2)
      {y | (x, y) ∈ g.tube.target} :=
    continuous_snd.comp_continuousOn (e.continuousOn_toFun.comp hslice (fun y _ => by
      rw [e.mem_source]; exact hx))
  let L := e.continuousLinearEquivAt ℝ x hx
  have heq : ∀ y, g.tube.log x y = L.symm (e ⟨x, g.tube.log x y⟩).2 := by
    intro y
    change g.tube.log x y = L.symm (L (g.tube.log x y))
    exact (L.symm_apply_apply _).symm
  exact (L.symm.continuous.comp_continuousOn htriv).congr (fun y _ => heq y)

theorem old_periodic_int (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (n : ℤ) :
    g.old j b (s, t + n) = g.old j b (s, t) := by
  have h0 := hg_zero_mem_Ω hg
  have hwide : ∀ τ : ℝ, plane s τ ∈ wide (0 : ℂ) := fun τ =>
    ⟨by rw [plane_one]; linarith, Or.inl rfl⟩
  have h1 := ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b).2 (plane s (t + n)) (hwide (t + n))).1
  have h2 := ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b).2 (plane s t) (hwide t)).1
  have hdisc : disc (plane s (t + n)) = disc (plane s t) := by
    have heq : plane s (t + n) = plane s t + (n : ℝ) • planeDir 0 := by
      ext i; fin_cases i <;> simp [plane, planeDir]
    rw [heq, disc_add_int]
  have hbox : box ((0 : g.D.P).1 j) b (plane s (t + n)) = box ((0 : g.D.P).1 j) b (plane s t) := by
    cases b <;> simp [box, hdisc]
  unfold G.old
  rw [h1, h2, hbox]

theorem old_continuousOn (hg : g.Good) (j : Fin g.D.N) (b : Bool) :
    ContinuousOn (g.old j b) {q : ℝ × ℝ | 0 ≤ q.1} := by
  letI := I.J.ac.manifold
  have h0 := hg_zero_mem_Ω hg
  have hplane : Continuous (fun q : ℝ × ℝ => plane q.1 q.2) := by
    apply continuous_pi; intro i; fin_cases i
    · simpa [plane] using continuous_snd
    · simpa [plane] using continuous_fst
  have hcyl : ContinuousOn (fun q : ℝ × ℝ => g.c.cyl 0 j b (plane q.1 q.2))
      {q : ℝ × ℝ | 0 ≤ q.1} :=
    ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b).1.continuousOn).comp hplane.continuousOn
      (fun q hq => ⟨by rw [plane_one]; linarith [show (0 : ℝ) ≤ q.1 from hq], Or.inl rfl⟩)
  have hu : Continuous (fun z : g.D.Riem 0 => g.u 0 ((g.D.norm 0).ν z)) :=
    (hg.2.2.2.2.1.2.2 0 h0).1.continuous
  have hcomp : ContinuousOn (fun q : ℝ × ℝ => g.u 0 (g.c.endPt 0 j b (plane q.1 q.2)))
      {q : ℝ × ℝ | 0 ≤ q.1} := hu.comp_continuousOn hcyl
  refine (continuousOn_tube_log_right hg (g.node j)).comp hcomp ?_
  intro q hq
  have hval : valid ((0 : g.D.P).1 j) (plane q.1 q.2 1) :=
    ⟨by rw [plane_one]; exact hq, Or.inl rfl⟩
  have ht := tube_target g 0 hg h0 j b (plane q.1 q.2) hval
  exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht).1

theorem old_tendsto_zero_uniform (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, 0 < R ∧ ∀ s t : ℝ, R ≤ s → ‖g.old j b (s, t)‖ ≤ r := by
  letI := I.J.ac.manifold
  haveI : T2Space g.D.S.P.T := t2Space_total g (g.node j)
  have h0 := hg_zero_mem_Ω hg
  by_contra hno
  push_neg at hno
  have hseq : ∀ n : ℕ, ∃ s t : ℝ, (n : ℝ) + 1 ≤ s ∧ r < ‖g.old j b (s, t)‖ := fun n =>
    hno ((n : ℝ) + 1) (by positivity)
  choose s t hs hgt using hseq
  let z : ℕ → g.D.Riem 0 := fun n => g.c.cyl 0 j b (plane (s n) (t n))
  obtain ⟨z₀, _, hz₀_cl⟩ := (isCompact_univ : IsCompact (univ : Set (g.D.Riem 0))).exists_clusterPt
    (f := Filter.map z atTop) (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hν_cl : ClusterPt ((g.D.norm 0).ν z₀).val
      (Filter.map (fun n => ((g.D.norm 0).ν (z n)).val) atTop) := by
    have hc : Continuous (fun w : g.D.Riem 0 => ((g.D.norm 0).ν w).val) :=
      continuous_subtype_val.comp (g.D.norm 0).continuous
    simpa [Filter.map_map] using hz₀_cl.map hc.continuousAt tendsto_map
  have hbox_mem : ∀ n, box (0 : ℂ) b (plane (s n) (t n)) ∈ ann (0 : ℂ) 2 := by
    intro n
    have hnorm : ‖disc (plane (s n) (t n))‖ < 2 := by
      rw [norm_disc, plane_one]
      exact lt_of_le_of_lt (Real.exp_le_one_iff.mpr (by linarith [hs n])) (by norm_num)
    cases b <;> simpa [box, ann] using hnorm
  have hbox_lim : Tendsto (fun n => box (0 : ℂ) b (plane (s n) (t n))) atTop
      (𝓝[ann (0 : ℂ) 2] (0 : ℂ × ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hbox_mem⟩
    have hs_top : Tendsto s atTop atTop :=
      tendsto_atTop_mono hs (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdisc0 : Tendsto (fun n => disc (plane (s n) (t n))) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have heq : (fun n => ‖disc (plane (s n) (t n))‖) = fun n => Real.exp (-(s n)) := by
        funext n; rw [norm_disc, plane_one]
      rw [heq]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs_top)
    cases b
    · simpa [box] using tendsto_const_nhds.prod_mk_nhds hdisc0
    · simpa [box] using hdisc0.prod_mk_nhds tendsto_const_nhds
  have hpair_cont : ContinuousWithinAt (fun w : ℂ × ℂ => (g.c.pair 0 j w).val)
      (ann (0 : ℂ) 2) (0 : ℂ × ℂ) := by
    have hcont := (hg.2.2.1.1 j).2.continuousOn
    have h0mem : ((0 : g.D.P), (0 : ℂ × ℂ)) ∈
        {t : g.D.P × (ℂ × ℂ) | t.1 ∈ g.D.Ω ∧ t.2 ∈ ann (t.1.1 j) 2} := by
      refine ⟨h0, ?_⟩
      change (0 : ℂ) * 0 = 0 ∧ ‖(0 : ℂ)‖ < 2 ∧ ‖(0 : ℂ)‖ < 2; norm_num
    exact (hcont _ h0mem).comp (continuousWithinAt_const.prod continuousWithinAt_id)
      (fun w hw => ⟨h0, hw⟩)
  have hpair_lim : Tendsto (fun n => ((g.D.norm 0).ν (z n)).val) atTop
      (𝓝 (g.c.pair 0 j 0).val) := by
    have heq : ∀ n, ((g.D.norm 0).ν (z n)).val =
        (g.c.pair 0 j (box (0 : ℂ) b (plane (s n) (t n)))).val := by
      intro n
      have hw : plane (s n) (t n) ∈ wide (0 : ℂ) :=
        ⟨by rw [plane_one]; linarith [hs n], Or.inl rfl⟩
      exact congrArg Subtype.val ((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b).2 _ hw).1
    simp_rw [heq]
    exact hpair_cont.tendsto.comp hbox_lim
  have hz₀ : (g.D.norm 0).ν z₀ = g.c.pair 0 j 0 := by
    apply Subtype.ext
    have hne : NeBot (𝓝 ((g.D.norm 0).ν z₀).val ⊓ 𝓝 (g.c.pair 0 j 0).val) :=
      hν_cl.mono hpair_lim
    exact eq_of_nhds_neBot hne
  have hu_cl : ClusterPt (g.node j) (Filter.map (fun n => g.u 0 ((g.D.norm 0).ν (z n))) atTop) := by
    have hu : Continuous (fun w : g.D.Riem 0 => g.u 0 ((g.D.norm 0).ν w)) :=
      (hg.2.2.2.2.1.2.2 0 h0).1.continuous
    simpa [Filter.map_map, G.node, hz₀] using hz₀_cl.map hu.continuousAt tendsto_map
  have hlog_at : ContinuousAt (fun y : I.X => g.tube.log (g.node j) y) (g.node j) := by
    have hsrc := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1
    have hexp := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
    have hdiag : (g.node j, g.node j) ∈ g.tube.target := by
      simpa [hexp] using (hg.2.2.2.1.2.2.2.2.2.2.1 _ hsrc).1
    have hopen : IsOpen {y : I.X | (g.node j, y) ∈ g.tube.target} :=
      hg.2.2.2.1.2.1.preimage (continuous_const.prod_mk continuous_id)
    exact (continuousOn_tube_log_right hg (g.node j)).continuousAt (hopen.mem_nhds hdiag)
  have hlog0 : g.tube.log (g.node j) (g.node j) = 0 := by
    have hsrc := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1
    have hexp := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
    simpa [hexp] using (hg.2.2.2.1.2.2.2.2.2.2.1 _ hsrc).2
  have hnorm_cl : ClusterPt (0 : ℝ)
      (Filter.map (fun n => ‖g.old j b (s n, t n)‖) atTop) := by
    have hc : ContinuousAt (fun y : I.X => ‖g.tube.log (g.node j) y‖) (g.node j) :=
      continuous_norm.continuousAt.comp hlog_at
    simpa [Filter.map_map, G.old, z, hlog0] using hu_cl.map hc tendsto_map
  have hmem1 : Iio r ∈ 𝓝 (0 : ℝ) := isOpen_Iio.mem_nhds hr
  have hmem2 : Ici r ∈ Filter.map (fun n => ‖g.old j b (s n, t n)‖) atTop :=
    Filter.mem_map.mpr (Eventually.of_forall fun n => (hgt n).le)
  have hne := hnorm_cl.neBot.nonempty_of_mem (Filter.inter_mem_inf hmem1 hmem2)
  rcases hne with ⟨x, hx1, hx2⟩
  linarith [show x < r from hx1, show r ≤ x from hx2]

theorem exists_compact_flat_bound (hg : g.Good) (j : Fin g.D.N) :
    ∃ L : Set I.V, IsCompact L ∧
      (∀ v ∈ L, (⟨g.node j, v⟩ : I.TX) ∈ g.tube.source) ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) →
        g.flat p j b (y 1, y 0) ∈ L := by
  letI := I.J.ac.manifold
  have h0 := hg_zero_mem_Ω hg
  have hmk_cont : Continuous (fun v : I.V => (⟨g.node j, v⟩ : I.TX)) :=
    FiberBundle.continuous_totalSpaceMk (F := I.V) (E := TangentSpace 𝓘(ℝ, I.V)) (g.node j)
  have hsrc_open : IsOpen {v : I.V | (⟨g.node j, v⟩ : I.TX) ∈ g.tube.source} :=
    hg.2.2.2.1.1.preimage hmk_cont
  have h0src : (0 : I.V) ∈ {v : I.V | (⟨g.node j, v⟩ : I.TX) ∈ g.tube.source} :=
    (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.isOpen_iff.mp hsrc_open 0 h0src
  let r₀ : ℝ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hball_sub : closedBall (0 : I.V) r₀ ⊆ {v : I.V | (⟨g.node j, v⟩ : I.TX) ∈ g.tube.source} :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁sub
  obtain ⟨Rt, hRt, hRt_bd⟩ := old_tendsto_zero_uniform hg j true hr₀
  obtain ⟨Rf, hRf, hRf_bd⟩ := old_tendsto_zero_uniform hg j false hr₀
  let R₀ : ℝ := max Rt Rf
  have hR₀ : 0 < R₀ := lt_of_lt_of_le hRt (le_max_left _ _)
  have hold_bd : ∀ b s t, R₀ ≤ s → ‖g.old j b (s, t)‖ ≤ r₀ := fun b s t hs => by
    cases b
    · exact hRf_bd s t (le_trans (le_max_right _ _) hs)
    · exact hRt_bd s t (le_trans (le_max_left _ _) hs)
  let K : Set (ℝ × ℝ) := Icc 0 R₀ ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let L : Set I.V := (g.old j true '' K) ∪ (g.old j false '' K) ∪ closedBall 0 r₀
  have hL_comp : IsCompact L :=
    ((hK.image_of_continuousOn ((old_continuousOn hg j true).mono (fun q hq => hq.1.1))).union
      (hK.image_of_continuousOn ((old_continuousOn hg j false).mono (fun q hq => hq.1.1)))).union
      (isCompact_closedBall 0 r₀)
  have hL_src : ∀ v ∈ L, (⟨g.node j, v⟩ : I.TX) ∈ g.tube.source := by
    intro v hv
    rcases hv with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | hv
    · have hval : valid ((0 : g.D.P).1 j) (plane q.1 q.2 1) :=
        ⟨by rw [plane_one]; exact hq.1.1, Or.inl rfl⟩
      simpa [G.flat, plane_one, plane_zero] using
        ((((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 true (plane q.1 q.2) hval)).2.1
    · have hval : valid ((0 : g.D.P).1 j) (plane q.1 q.2 1) :=
        ⟨by rw [plane_one]; exact hq.1.1, Or.inl rfl⟩
      simpa [G.flat, plane_one, plane_zero] using
        ((((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 false (plane q.1 q.2) hval)).2.1
    · exact hball_sub hv
  have hold_mem_L : ∀ b (s t : ℝ), 0 ≤ s → g.old j b (s, t) ∈ L := by
    intro b s t hs
    by_cases hle : s ≤ R₀
    · have hper : g.old j b (s, t) = g.old j b (s, Int.fract t) := by
        have ht : t = Int.fract t + (⌊t⌋ : ℤ) := by rw [Int.fract]; ring
        conv_lhs => rw [ht]
        exact old_periodic_int hg j b hs (Int.fract t) ⌊t⌋
      rw [hper]
      have hqK : (s, Int.fract t) ∈ K :=
        ⟨⟨hs, hle⟩, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩
      cases b
      · exact Or.inl (Or.inr ⟨(s, Int.fract t), hqK, rfl⟩)
      · exact Or.inl (Or.inl ⟨(s, Int.fract t), hqK, rfl⟩)
    · push_neg at hle
      exact Or.inr (mem_closedBall_zero_iff.mpr (hold_bd b s t hle.le))
  refine ⟨L, hL_comp, hL_src, ?_⟩
  let δp : ℝ := Real.exp (-6 * (R₀ + 2))
  have hnhds : {p : g.D.P | p ∈ g.D.Ω ∧ ‖p.1 j‖ < δp} ∈ 𝓝 (0 : g.D.P) := by
    refine Filter.inter_mem ((hg_isOpen_Ω hg).mem_nhds h0) ?_
    have hcont : Continuous (fun p : g.D.P => ‖p.1 j‖) :=
      continuous_norm.comp ((continuous_apply j).comp continuous_fst)
    exact (isOpen_lt hcont continuous_const).mem_nhds (by simpa [δp] using Real.exp_pos (-6 * (R₀ + 2)))
  filter_upwards [hnhds] with p ⟨_, hpj⟩ b y hy
  unfold G.flat
  by_cases ha : p.1 j = 0
  · rw [if_pos ha]; exact hold_mem_L b (y 1) (y 0) hy.1
  · rw [if_neg ha]
    have hS_gt : R₀ + 2 < length (p.1 j) := by
      unfold length
      have hlog := Real.log_lt_log (norm_pos_iff.mpr ha) hpj
      rw [Real.log_exp] at hlog; linarith
    have hS_pos : 0 ≤ length (p.1 j) := by linarith
    have hy_le : y 1 ≤ 6 * length (p.1 j) := hy.2.resolve_left ha
    by_cases h1 : y 1 ≤ R₀
    · rw [pregluedBubbleMap_eq_left (by change y 1 ≤ length (p.1 j) - 1; linarith)]
      exact hold_mem_L b (y 1) (y 0) hy.1
    · push_neg at h1
      by_cases h2 : 6 * length (p.1 j) - R₀ ≤ y 1
      · rw [pregluedBubbleMap_eq_right hS_pos (by change 5 * length (p.1 j) + 1 < y 1; linarith)]
        exact hold_mem_L (!b) (6 * length (p.1 j) - y 1) (twist (p.1 j) - y 0) (by linarith)
      · push_neg at h2
        refine Or.inr (mem_closedBall_zero_iff.mpr ?_)
        rw [preglue_eq_sum g.blend hS_pos]
        have hbd1 : ‖g.old j b (y 1, y 0)‖ ≤ r₀ := hold_bd b (y 1) (y 0) h1.le
        have hbd2 : ‖g.old j (!b) (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0))‖ ≤ r₀ :=
          hold_bd (!b) (6 * length (p.1 j) - y 1) (twist (p.1 j) - y 0) (by linarith)
        by_cases hmid : y 1 ≤ 3 * length (p.1 j)
        · have hzero : g.blend.χ (length (p.1 j) - (bubbleSeamPoint (length (p.1 j)) (twist (p.1 j)) (y 1, y 0)).1) = 0 :=
            g.blend.zero_of_nonpos _ (by change length (p.1 j) - (6 * length (p.1 j) - y 1) ≤ 0; linarith)
          rw [hzero, zero_smul, add_zero, norm_smul, Real.norm_of_nonneg (g.blend.nonneg _)]
          exact (mul_le_mul_of_nonneg_right (g.blend.le_one _) (norm_nonneg _)).trans
            (by simpa using hbd1)
        · push_neg at hmid
          have hzero : g.blend.χ (length (p.1 j) - (y 1, y 0).1) = 0 :=
            g.blend.zero_of_nonpos _ (by change length (p.1 j) - y 1 ≤ 0; linarith)
          rw [hzero, zero_smul, zero_add, norm_smul, Real.norm_of_nonneg (g.blend.nonneg _)]
          exact (mul_le_mul_of_nonneg_right (g.blend.le_one _) (norm_nonneg _)).trans
            (by simpa using hbd2)

theorem uniform_tube_entry (S : FiberSpaces g) (hg : g.Good) (hS : S.Good) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ (x : S.X p), ‖x‖ < R → ∀ (q : g.D.C p),
        (⟨g.u p q, S.fld p x q⟩ : I.TX) ∈ g.tube.source := by
  letI := I.J.ac.manifold
  obtain ⟨C, hC, hSob⟩ := hS.1
  have h0 := hg_zero_mem_Ω hg
  have hΩ_nhds : g.D.Ω ∈ 𝓝 (0 : g.D.P) := (hg_isOpen_Ω hg).mem_nhds h0
  have hk2 : 0 + 2 ≤ g.D.k := by linarith [hg.1.2.2.2.2.2.2.2.2.1]
  have hcore_eps : ∀ i : Fin g.c.m, ∃ ε : ℝ, 0 < ε ∧
      ∀ z ∈ closedBall (0 : PlaneCoord) 1, ∀ w : I.R, ‖w‖ < ε →
        (⟨g.u 0 (g.c.pos 0 i z), (g.frame i z).symm w⟩ : I.TX) ∈ g.tube.source := by
    intro i
    exact compact_zero_ball_mem_open (F := fun t : PlaneCoord × I.R =>
        (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX))
      (isCompact_closedBall 0 1) hg.2.2.2.1.1
      ((hg.2.2.2.2.1.2.1 i).continuousOn.mono
        (Set.prod_mono (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)) Subset.rfl))
      (fun z _ => by simpa using (hg.2.2.2.1.2.2.2.2.2.1 (g.u 0 (g.c.pos 0 i z))).1)
  choose ε_core hε_core_pos hε_core using hcore_eps
  obtain ⟨ε₁, hε₁_pos, hε₁_le⟩ := exists_pos_le_fin ε_core hε_core_pos
  have hnode_eps : ∀ j : Fin g.D.N, ∃ ε : ℝ, 0 < ε ∧
      ∀ w : I.R, ‖w‖ < ε → (⟨g.node j, (g.nodeFrame j).symm w⟩ : I.TX) ∈ g.tube.source := by
    intro j
    have hcont : Continuous (fun w : I.R => (⟨g.node j, (g.nodeFrame j).symm w⟩ : I.TX)) :=
      (FiberBundle.continuous_totalSpaceMk (F := I.V) (E := TangentSpace 𝓘(ℝ, I.V)) (g.node j)).comp
        (g.nodeFrame j).symm.toLinearMap.continuous_of_finiteDimensional
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (hg.2.2.2.1.1.preimage hcont) 0
      (by simpa using (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1)
    exact ⟨ε, hε, fun w hw => hsub (by simpa [Metric.mem_ball] using hw)⟩
  choose ε_node hε_node_pos hε_node using hnode_eps
  obtain ⟨ε₂, hε₂_pos, hε₂_le⟩ := exists_pos_le_fin ε_node hε_node_pos
  have hneck_data : ∀ j : Fin g.D.N, ∃ (L : Set I.V) (ε : ℝ), 0 < ε ∧
      (∀ v ∈ L, ∀ w : I.R, ‖w‖ < ε →
        (⟨g.tube.exp (g.node j) v,
          g.tube.pt (g.node j) (g.tube.exp (g.node j) v) ((g.nodeFrame j).symm w)⟩ : I.TX) ∈
          g.tube.source) ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ b (y : PlaneCoord), valid (p.1 j) (y 1) →
        g.flat p j b (y 1, y 0) ∈ L := by
    intro j
    obtain ⟨L, hL_comp, hL_src, hL_ev⟩ := exists_compact_flat_bound hg j
    let Φ : I.V × I.R → I.TX := fun vw =>
      ⟨g.tube.exp (g.node j) vw.1,
        g.tube.pt (g.node j) (g.tube.exp (g.node j) vw.1) ((g.nodeFrame j).symm vw.2)⟩
    have hΦ_cont : ContinuousOn Φ (L ×ˢ Set.univ) := by
      have hexp : ContinuousOn (fun vw : I.V × I.R => g.tube.exp (g.node j) vw.1) (L ×ˢ Set.univ) :=
        hg.2.2.2.1.2.2.1.continuousOn.comp
          ((FiberBundle.continuous_totalSpaceMk (F := I.V) (E := TangentSpace 𝓘(ℝ, I.V)) (g.node j)).comp
            continuous_fst).continuousOn (fun vw hvw => hL_src vw.1 hvw.1)
      have hv : Continuous (fun vw : I.V × I.R => (⟨g.node j, (g.nodeFrame j).symm vw.2⟩ : I.TX)) :=
        (FiberBundle.continuous_totalSpaceMk (F := I.V) (E := TangentSpace 𝓘(ℝ, I.V)) (g.node j)).comp
          ((g.nodeFrame j).symm.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd)
      refine hg.2.2.2.1.2.2.2.2.1.continuousOn.comp (hv.continuousOn.prod hexp) ?_
      intro vw hvw
      exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ (hL_src vw.1 hvw.1)).1
    obtain ⟨ε, hε, hΦ_mem⟩ := compact_zero_ball_mem_open hL_comp hg.2.2.2.1.1 hΦ_cont (fun v _ => by
      simp only [Φ, map_zero]; exact (hg.2.2.2.1.2.2.2.2.2.1 _).1)
    exact ⟨L, ε, hε, hΦ_mem, hL_ev⟩
  choose L ε_neck hε_neck_pos hε_neck hL_ev using hneck_data
  obtain ⟨ε₃, hε₃_pos, hε₃_le⟩ := exists_pos_le_fin ε_neck hε_neck_pos
  have hL_all : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ j b (y : PlaneCoord), valid (p.1 j) (y 1) →
      g.flat p j b (y 1, y 0) ∈ L j := Filter.eventually_all.mpr hL_ev
  let R : ℝ := min (min ε₁ ε₂) (ε₃ / 2) / C
  have hR : 0 < R := div_pos (lt_min (lt_min hε₁_pos hε₂_pos) (half_pos hε₃_pos)) hC
  refine ⟨R, hR, ?_⟩
  filter_upwards [hΩ_nhds, hSob, hS.2, hL_all] with p hpΩ hpSob hpSp hpL x hx q
  have hCR : C * ‖x‖ < min (min ε₁ ε₂) (ε₃ / 2) := by
    have h1 := mul_lt_mul_of_pos_left hx hC
    rwa [mul_div_cancel₀ _ hC.ne'] at h1
  obtain ⟨idx, slot, hq⟩ := covers g p hg hpΩ q
  subst hq
  cases idx with
  | inl i =>
    change ↥(disk 1) at slot
    have hz1 : slot.val ∈ disk 1 := slot.property
    have hu_eq : g.u p (g.c.pos p i slot.val) = g.u 0 (g.c.pos 0 i slot.val) :=
      (hg.2.2.2.2.1.2.2 p hpΩ).2.1 i slot.val (Metric.ball_subset_ball (by norm_num) hz1)
    have hfld_eq : S.fld p x (g.c.pos p i slot.val) =
        (g.frame i slot.val).symm (g.coreField p (S.fld p x) i slot.val) := by
      unfold G.coreField; exact ((g.frame i slot.val).symm_apply_apply _).symm
    have hbd : ‖g.coreField p (S.fld p x) i slot.val‖ ≤ C * ‖x‖ := by
      simpa [norm_iteratedFDeriv_zero] using (hpSob x).2.1 i slot.val hz1 0 hk2
    change (⟨g.u p (g.c.pos p i slot.val), S.fld p x (g.c.pos p i slot.val)⟩ : I.TX) ∈ g.tube.source
    rw [hu_eq, hfld_eq]
    exact hε_core i slot.val (Metric.ball_subset_closedBall hz1) _
      (lt_of_le_of_lt hbd (lt_of_lt_of_le (lt_of_lt_of_le hCR
        ((min_le_left _ _).trans (min_le_left _ _))) (hε₁_le i)))
  | inr j =>
    change NeckSlot (p.1 j) at slot
    cases slot with
    | inr ha =>
      have ha0 : p.1 j = 0 := ha.property
      change (⟨g.u p (g.c.pair p j 0), S.fld p x (g.c.pair p j 0)⟩ : I.TX) ∈ g.tube.source
      have hu_eq : g.u p (g.c.pair p j 0) = g.node j :=
        ((hg.2.2.2.2.1.2.2 p hpΩ).2.2.2 j).1 ha0
      have hfld_eq : S.fld p x (g.c.pair p j 0) =
          (g.nodeFrame j).symm (g.nodeFrame j (S.fld p x (g.c.pair p j 0))) :=
        ((g.nodeFrame j).symm_apply_apply _).symm
      obtain ⟨c, hc_const, hc_bd, _⟩ := (hpSob x).2.2 j
      obtain ⟨_, _, _, _, hcyl, _⟩ := hpSp.2.2.1 x
      have hcj := hcyl j
      unfold CylSq at hcj
      rw [if_pos ha0] at hcj
      obtain ⟨_, _, hpiece, _, _⟩ := hcj
      have hc_eq : g.nodeFrame j (S.fld p x (g.c.pair p j 0)) = c :=
        bubbleEnd_isConstant_unique (by simpa using hpiece.2.2.1) (by simpa [ha0] using hc_const)
      rw [hu_eq, hfld_eq, hc_eq]
      exact hε_node j c (lt_of_le_of_lt hc_bd (lt_of_lt_of_le (lt_of_lt_of_le hCR
        ((min_le_left _ _).trans (min_le_right _ _))) (hε₂_le j)))
    | inl y =>
      let b := y.val.1
      let pt := y.val.2
      have hval : valid (p.1 j) (pt 1) := ⟨le_of_lt y.property.2.1,
        y.property.2.2.imp_right le_of_lt⟩
      change (⟨g.u p (g.c.endPt p j b pt), S.fld p x (g.c.endPt p j b pt)⟩ : I.TX) ∈ g.tube.source
      have hpr := ((hg.2.2.2.2.1.2.2 p hpΩ).2.2.2 j).2 b pt hval
      have htar : (g.u p (g.c.endPt p j b pt), g.node j) ∈ g.tube.target :=
        tube_target g p hg hpΩ j b pt hval
      have hfld_eq : S.fld p x (g.c.endPt p j b pt) =
          g.tube.pt (g.node j) (g.u p (g.c.endPt p j b pt))
            ((g.nodeFrame j).symm (g.neckField p (S.fld p x) j b pt)) := by
        unfold G.neckField G.anchored
        rw [(g.nodeFrame j).symm_apply_apply]
        exact ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar).2.2.2 _).1.symm
      obtain ⟨c, _, hc_bd, hdiff_bd⟩ := (hpSob x).2.2 j
      have hdiff0 := hdiff_bd b pt hval 0 hk2
      rw [norm_iteratedFDeriv_zero] at hdiff0
      have hexp_le : Real.exp (-g.D.δ *
          (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance pt) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hδ : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
        have hd : (0 : ℝ) ≤ _ := piece_distance_nonneg hval
        nlinarith
      have hneck_bd : ‖g.neckField p (S.fld p x) j b pt‖ ≤ 2 * (C * ‖x‖) := by
        have htri : ‖g.neckField p (S.fld p x) j b pt‖ ≤
            ‖g.neckField p (S.fld p x) j b pt - c‖ + ‖c‖ := by
          simpa using norm_add_le (g.neckField p (S.fld p x) j b pt - c) c
        have hmul : C * Real.exp (-g.D.δ *
            (if p.1 j = 0 then PieceKind.bubbleEnd else PieceKind.bubbleNeck (length (p.1 j))).region.distance pt) * ‖x‖ ≤
            C * ‖x‖ := by
          simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC.le) (norm_nonneg x)
        linarith
      rw [hfld_eq, hpr.1]
      exact hε_neck j (g.flat p j b (pt 1, pt 0)) (hpL j b pt hval) _
        (lt_of_le_of_lt hneck_bd (lt_of_lt_of_le (by linarith [min_le_right (min ε₁ ε₂) (ε₃ / 2)]) (hε₃_le j)))

end TubeEntry

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches
