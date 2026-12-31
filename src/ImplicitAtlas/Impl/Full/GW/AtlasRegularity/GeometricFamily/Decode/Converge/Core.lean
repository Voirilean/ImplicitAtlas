import ImplicitAtlas.Specs.Full.GW.AtlasFamilyDecode

/-! Core-region uniform convergence and bundle-continuity helpers for
`AtlasFamilyDecode.Converge`. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
open AN EL DM

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

section Basics

variable {I : Context} {g : G I}

theorem isOpen_Omega (hg : g.Good) : IsOpen g.D.Ω :=
  hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem zero_mem_Omega (hg : g.Good) : (0 : g.D.P) ∈ g.D.Ω :=
  hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem base_zero_eq (hg : g.Good) : g.D.base 0 = g.D.S.center.base :=
  hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem continuousAt_base_zero (hg : g.Good) : ContinuousAt g.D.base 0 :=
  (hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.continuousOn).continuousAt
    ((isOpen_Omega hg).mem_nhds (zero_mem_Omega hg))

theorem u0_eq_center_map (hg : g.Good) (z : g.D.S.P.F.fibre g.D.S.s) (q : g.D.C 0)
    (h : z.val = q.val) : g.u 0 q = g.D.S.center.map z :=
  hg.2.2.2.2.1.1 z q h

theorem center_graph_eq (hg : g.Good) :
    g.D.S.center.graph = Set.range (fun q : g.D.C 0 => (q.val, g.u 0 q)) := by
  have hb : g.D.base 0 = g.D.S.s := base_zero_eq hg
  ext ⟨c, x⟩
  simp only [GWTuple.graph, Set.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨z, rfl, rfl⟩
    refine ⟨⟨z.val, z.property.trans hb.symm⟩, rfl, ?_⟩
    exact u0_eq_center_map hg z ⟨z.val, z.property.trans hb.symm⟩ rfl
  · rintro ⟨q, rfl, rfl⟩
    refine ⟨⟨q.val, q.property.trans hb⟩, rfl, ?_⟩
    exact (u0_eq_center_map hg ⟨q.val, q.property.trans hb⟩ q rfl).symm

theorem continuous_u0 (hg : g.Good) : Continuous (g.u 0) := by
  letI := g.D.S.P.geom.total_hausdorff
  letI := I.M.hausdorff
  have hsm : (g.D.norm 0).IsSmooth 𝓘(ℝ, I.V) (g.u 0) :=
    (hg.2.2.2.2.1.2.2 0 (zero_mem_Omega hg)).1
  have hcomp : Continuous (g.u 0 ∘ (g.D.norm 0).ν) := hsm.continuous
  have hq : IsQuotientMap (g.D.norm 0).ν :=
    (g.D.norm 0).continuous.isClosedMap.isQuotientMap (g.D.norm 0).continuous (g.D.norm 0).onto
  exact hq.continuous_iff.2 hcomp

theorem isCompact_center_graph (hg : g.Good) : IsCompact g.D.S.center.graph := by
  rw [center_graph_eq hg]
  have hcomp : Set.range (fun q : g.D.C 0 => (q.val, g.u 0 q)) =
      Set.range (fun z : g.D.Riem 0 => (((g.D.norm 0).ν z).val, g.u 0 ((g.D.norm 0).ν z))) := by
    ext p
    simp only [Set.mem_range]
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨z, rfl⟩ := (g.D.norm 0).onto q
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(g.D.norm 0).ν z, rfl⟩
  rw [hcomp]
  have hc : Continuous (fun z : g.D.Riem 0 =>
      (((g.D.norm 0).ν z).val, g.u 0 ((g.D.norm 0).ν z))) :=
    (continuous_subtype_val.comp (g.D.norm 0).continuous).prod_mk
      ((continuous_u0 hg).comp (g.D.norm 0).continuous)
  exact isCompact_range hc

theorem continuous_totalSpaceMk_fiber (x₀ : I.X) :
    letI := I.J.ac.manifold
    Continuous (fun v : I.V => (⟨x₀, v⟩ : I.TX)) := by
  letI := I.J.ac.manifold
  exact FiberBundle.continuous_totalSpaceMk I.V (TangentSpace 𝓘(ℝ, I.V)) x₀

theorem continuousOn_tube_exp_fixed (hg : g.Good) (x₀ : I.X) :
    ContinuousOn (fun v : I.V => g.tube.exp x₀ v)
      {v : I.V | (⟨x₀, v⟩ : I.TX) ∈ g.tube.source} := by
  letI := I.J.ac.manifold
  have hexp : ContinuousOn (fun t : I.TX => g.tube.exp t.1 t.2) g.tube.source :=
    hg.2.2.2.1.2.2.1.continuousOn
  exact hexp.comp (continuous_totalSpaceMk_fiber x₀).continuousOn (fun _ hv => hv)

theorem continuousOn_tube_log_fixed (hg : g.Good) (x₀ : I.X) :
    ContinuousOn (fun x : I.X => g.tube.log x₀ x)
      {x : I.X | (x₀, x) ∈ g.tube.target} := by
  letI := I.J.ac.manifold
  have hlog : ContinuousOn (fun z : I.X × I.X => (⟨z.1, g.tube.log z.1 z.2⟩ : I.TX))
      g.tube.target := hg.2.2.2.1.2.2.2.1.continuousOn
  have hpair : ContinuousOn (fun x : I.X => (⟨x₀, g.tube.log x₀ x⟩ : I.TX))
      {x : I.X | (x₀, x) ∈ g.tube.target} :=
    hlog.comp (continuous_const.prod_mk continuous_id).continuousOn (fun _ hx => hx)
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt I.V _ x₀
  have hcomp : ContinuousOn (fun x : I.X => (e ⟨x₀, g.tube.log x₀ x⟩).2)
      {x : I.X | (x₀, x) ∈ g.tube.target} :=
    continuous_snd.comp_continuousOn
      (e.continuousOn.comp hpair (fun x _ => e.mem_source.2 hx₀))
  have hsymm : Continuous (e.symm x₀) :=
    (e.continuousLinearEquivAt ℝ x₀ hx₀).symm.continuous
  have hfin : ContinuousOn (fun x : I.X => e.symm x₀ (e ⟨x₀, g.tube.log x₀ x⟩).2)
      {x : I.X | (x₀, x) ∈ g.tube.target} :=
    hsymm.comp_continuousOn hcomp
  refine hfin.congr fun x _ => ?_
  exact (e.symm_apply_apply_mk hx₀ (g.tube.log x₀ x)).symm

theorem continuousOn_tube_exp_pt (hg : g.Good) (x₀ : I.X) :
    ContinuousOn (fun t : I.X × I.V => g.tube.exp t.1 (g.tube.pt x₀ t.1 t.2))
      {t : I.X × I.V | (x₀, t.1) ∈ g.tube.target ∧
        (⟨t.1, g.tube.pt x₀ t.1 t.2⟩ : I.TX) ∈ g.tube.source} := by
  letI := I.J.ac.manifold
  have hpt : ContinuousOn (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
      {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
    hg.2.2.2.1.2.2.2.2.1.continuousOn
  have hmk : Continuous (fun t : I.X × I.V => ((⟨x₀, t.2⟩ : I.TX), t.1)) :=
    ((continuous_totalSpaceMk_fiber x₀).comp continuous_snd).prod_mk continuous_fst
  have hsec : ContinuousOn (fun t : I.X × I.V => (⟨t.1, g.tube.pt x₀ t.1 t.2⟩ : I.TX))
      {t : I.X × I.V | (x₀, t.1) ∈ g.tube.target ∧
        (⟨t.1, g.tube.pt x₀ t.1 t.2⟩ : I.TX) ∈ g.tube.source} :=
    hpt.comp hmk.continuousOn (fun _ ht => ht.1)
  have hexp : ContinuousOn (fun t : I.TX => g.tube.exp t.1 t.2) g.tube.source :=
    hg.2.2.2.1.2.2.1.continuousOn
  exact hexp.comp hsec (fun _ ht => ht.2)

/-- Uniform closeness of a function `f` continuous on a subset `S ⊆ α × β` along a compact slice
`{a₀} ×ˢ K ⊆ S`. -/
theorem compact_slice_uniform {α β γ : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]
    {S : Set (α × β)} {f : α × β → γ} (hf : ContinuousOn f S)
    {a₀ : α} {K : Set β} (hK : IsCompact K) (hsub : ∀ b ∈ K, (a₀, b) ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ a b b₀, (a, b) ∈ S → b₀ ∈ K →
      dist a a₀ < ρ → dist b b₀ < ρ → dist (f (a, b)) (f (a₀, b₀)) < ε := by
  have hloc : ∀ b₀ : β, ∃ r : ℝ, 0 < r ∧ (b₀ ∈ K → ∀ a b, (a, b) ∈ S →
      dist a a₀ < r → dist b b₀ < 2 * r → dist (f (a, b)) (f (a₀, b₀)) < ε / 2) := by
    intro b₀
    by_cases hb₀ : b₀ ∈ K
    · have hc := Metric.continuousWithinAt_iff.1 (hf (a₀, b₀) (hsub b₀ hb₀)) (ε / 2) (half_pos hε)
      rcases hc with ⟨δ, hδ, h⟩
      refine ⟨δ / 2, half_pos hδ, fun _ a b hab ha hb => ?_⟩
      apply h hab
      rw [Prod.dist_eq]
      exact max_lt (ha.trans (half_lt_self hδ)) (by linarith)
    · exact ⟨1, zero_lt_one, fun h => (hb₀ h).elim⟩
  choose r hr_pos hr_ball using hloc
  have hcov : K ⊆ ⋃ b₀ ∈ K, Metric.ball b₀ (r b₀) := by
    intro b₀ hb₀
    exact Set.mem_biUnion hb₀ (Metric.mem_ball_self (hr_pos b₀))
  obtain ⟨F, hFK, hFfin, hFcov⟩ := hK.elim_finite_subcover_image
    (fun b₀ _ => Metric.isOpen_ball) hcov
  let Fs := hFfin.toFinset
  by_cases hFe : Fs.Nonempty
  · let ρ := Fs.inf' hFe r
    have hρ : 0 < ρ := (Finset.lt_inf'_iff hFe).2 (fun b₀ _ => hr_pos b₀)
    refine ⟨ρ, hρ, fun a b b₀ hab hb₀ ha hb => ?_⟩
    have hb₀_mem := hFcov hb₀
    simp only [Set.mem_iUnion] at hb₀_mem
    obtain ⟨b₁, hb₁F, hb₀b₁⟩ := hb₀_mem
    have hb₁Fs : b₁ ∈ Fs := hFfin.mem_toFinset.2 hb₁F
    have hρ_le : ρ ≤ r b₁ := Finset.inf'_le _ hb₁Fs
    have h1 : dist (f (a, b)) (f (a₀, b₁)) < ε / 2 := by
      apply hr_ball b₁ (hFK hb₁F) a b hab (ha.trans_le hρ_le)
      calc dist b b₁ ≤ dist b b₀ + dist b₀ b₁ := dist_triangle _ _ _
        _ < ρ + r b₁ := add_lt_add hb hb₀b₁
        _ ≤ 2 * r b₁ := by linarith
    have h2 : dist (f (a₀, b₀)) (f (a₀, b₁)) < ε / 2 := by
      apply hr_ball b₁ (hFK hb₁F) a₀ b₀ (hsub b₀ hb₀) (by simpa using hr_pos b₁)
      calc dist b₀ b₁ < r b₁ := hb₀b₁
        _ < 2 * r b₁ := by linarith [hr_pos b₁]
    calc dist (f (a, b)) (f (a₀, b₀))
        ≤ dist (f (a, b)) (f (a₀, b₁)) + dist (f (a₀, b₁)) (f (a₀, b₀)) := dist_triangle _ _ _
      _ = dist (f (a, b)) (f (a₀, b₁)) + dist (f (a₀, b₀)) (f (a₀, b₁)) := by rw [dist_comm (f (a₀, b₁))]
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · refine ⟨1, zero_lt_one, fun a b b₀ _ hb₀ _ _ => ?_⟩
    have hb₀_mem := hFcov hb₀
    simp only [Set.mem_iUnion] at hb₀_mem
    obtain ⟨b₁, hb₁F, _⟩ := hb₀_mem
    exact (hFe ⟨b₁, hFfin.mem_toFinset.2 hb₁F⟩).elim

end Basics

section CoreClose

variable {I : Context} {g : G I} {w : W g}

/-- Uniform closeness of `(pos p i z, (w.tuple p ξ).map (pos p i z))` to
`(pos 0 i z, g.u 0 (pos 0 i z))` on `disk 1` for all core charts `i`. -/
theorem core_close (hg : g.Good) (hw : w.Good) {δ : ℝ} (hδ : 0 < δ) :
    letI := g.D.S.input.graphMetric.metric
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r →
      ∀ (i : Fin g.c.m) (z : PlaneCoord), z ∈ disk 1 →
        dist ((g.c.pos p i z).val, (w.tuple p ξ).map (g.c.pos p i z))
          ((g.c.pos 0 i z).val, g.u 0 (g.c.pos 0 i z)) < δ := by
  letI := I.J.ac.manifold
  let mTX : MetricSpace (g.D.S.P.T × I.X) := g.D.S.input.graphMetric.metric
  letI : MetricSpace (g.D.S.P.T × I.X) := mTX
  obtain ⟨C, r₀, hC, hr₀, hEmb⟩ := hw.2.2.2.2.1
  have hk : 0 + 2 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
  have hchart : ∀ i : Fin g.c.m, ∃ η : ℝ, 0 < η ∧ ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ z ∈ disk 1, ∀ v : I.R, ‖v‖ ≤ η →
        @dist (g.D.S.P.T × I.X) mTX.toDist
          ((g.c.pos p i z).val, g.tube.exp (g.u 0 (g.c.pos 0 i z)) ((g.frame i z).symm v))
          ((g.c.pos 0 i z).val, g.u 0 (g.c.pos 0 i z)) < δ := by
    intro i
    let Φ : (g.D.P × I.R) × PlaneCoord → g.D.S.P.T × I.X :=
      fun t => ((g.c.pos t.1.1 i t.2).val,
        g.tube.exp (g.u 0 (g.c.pos 0 i t.2)) ((g.frame i t.2).symm t.1.2))
    let S : Set ((g.D.P × I.R) × PlaneCoord) :=
      {t | t.1.1 ∈ g.D.Ω ∧ t.2 ∈ disk 2 ∧
        (⟨g.u 0 (g.c.pos 0 i t.2), (g.frame i t.2).symm t.1.2⟩ : I.TX) ∈ g.tube.source}
    have hΦ_cont : @ContinuousOn ((g.D.P × I.R) × PlaneCoord) (g.D.S.P.T × I.X) _
        mTX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace Φ S := by
      rw [g.D.S.input.graphMetric.compatible]
      have h1 : ContinuousOn (fun t : (g.D.P × I.R) × PlaneCoord => (g.c.pos t.1.1 i t.2).val) S := by
        have hc := (hg.2.1.1 i).2.2.1.continuousOn
        exact hc.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd).continuousOn
          (fun t ht => ⟨ht.1, ht.2.1⟩)
      have h2 : ContinuousOn (fun t : (g.D.P × I.R) × PlaneCoord =>
          g.tube.exp (g.u 0 (g.c.pos 0 i t.2)) ((g.frame i t.2).symm t.1.2)) S := by
        have hsec : ContinuousOn (fun t : PlaneCoord × I.R =>
            (⟨g.u 0 (g.c.pos 0 i t.1), (g.frame i t.1).symm t.2⟩ : I.TX)) (disk 2 ×ˢ univ) :=
          (hg.2.2.2.2.1.2.1 i).continuousOn
        have hsec' : ContinuousOn (fun t : (g.D.P × I.R) × PlaneCoord =>
            (⟨g.u 0 (g.c.pos 0 i t.2), (g.frame i t.2).symm t.1.2⟩ : I.TX)) S :=
          hsec.comp (continuous_snd.prod_mk (continuous_snd.comp continuous_fst)).continuousOn
            (fun t ht => ⟨ht.2.1, trivial⟩)
        exact hg.2.2.2.1.2.2.1.continuousOn.comp hsec' (fun _ ht => ht.2.2)
      exact h1.prod h2
    have hK : IsCompact (Metric.closedBall (0 : PlaneCoord) 1) := isCompact_closedBall 0 1
    have hsub : ∀ z ∈ Metric.closedBall (0 : PlaneCoord) 1, ((0, 0), z) ∈ S := by
      intro z hz
      refine ⟨zero_mem_Omega hg, ?_, ?_⟩
      · show dist z 0 < 2
        have : dist z 0 ≤ 1 := Metric.mem_closedBall.1 hz
        linarith
      · simp only [map_zero]
        exact (hg.2.2.2.1.2.2.2.2.2.1 _).1
    have hopenS : IsOpen S := by
      have h1 : IsOpen {t : (g.D.P × I.R) × PlaneCoord | t.1.1 ∈ g.D.Ω ∧ t.2 ∈ disk 2} :=
        ((isOpen_Omega hg).preimage (continuous_fst.comp continuous_fst)).inter
          (Metric.isOpen_ball.preimage continuous_snd)
      have hsec : ContinuousOn (fun t : (g.D.P × I.R) × PlaneCoord =>
          (⟨g.u 0 (g.c.pos 0 i t.2), (g.frame i t.2).symm t.1.2⟩ : I.TX))
          {t | t.1.1 ∈ g.D.Ω ∧ t.2 ∈ disk 2} :=
        (hg.2.2.2.2.1.2.1 i).continuousOn.comp
          (continuous_snd.prod_mk (continuous_snd.comp continuous_fst)).continuousOn
          (fun _ ht => ⟨ht.2, trivial⟩)
      convert hsec.isOpen_inter_preimage h1 hg.2.2.2.1.1 using 1
      ext t
      simp only [S, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, and_assoc]
    obtain ⟨ρ, hρ, hU⟩ := @compact_slice_uniform (g.D.P × I.R) PlaneCoord (g.D.S.P.T × I.X)
      _ _ mTX.toPseudoMetricSpace S Φ hΦ_cont (0, 0) _ hK hsub δ hδ
    have htube : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ p : g.D.P, ‖p‖ < ρ₁ → ∀ v : I.R, ‖v‖ < ρ₁ →
        ∀ z ∈ Metric.closedBall (0 : PlaneCoord) 1, ((p, v), z) ∈ S := by
      have hprod_sub : ({(0, 0)} : Set (g.D.P × I.R)) ×ˢ Metric.closedBall (0 : PlaneCoord) 1 ⊆ S := by
        rintro ⟨a, z⟩ ⟨ha, hz⟩
        dsimp only at ha hz
        rw [Set.mem_singleton_iff] at ha
        rw [ha]
        exact hsub z hz
      obtain ⟨U, V, hUopen, hVopen, h0U, hKV, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton hK hopenS hprod_sub
      obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.isOpen_iff.1 hUopen (0, 0) (h0U rfl)
      refine ⟨ρ₁, hρ₁, fun p hp v hv z hz => hUV ⟨hball ?_, hKV hz⟩⟩
      rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt hp hv
    obtain ⟨ρ₁, hρ₁, hmemS⟩ := htube
    let ρ₂ := min ρ ρ₁
    have hρ₂ : 0 < ρ₂ := lt_min hρ hρ₁
    refine ⟨ρ₂ / 2, half_pos hρ₂, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : g.D.P) hρ₂] with p hp z hz v hv
    have hp' : ‖p‖ < ρ₂ := by simpa [Metric.mem_ball, dist_zero_right] using hp
    have hz_cl : z ∈ Metric.closedBall (0 : PlaneCoord) 1 := Metric.ball_subset_closedBall hz
    have hv' : ‖v‖ < ρ₂ := lt_of_le_of_lt hv (half_lt_self hρ₂)
    have htS : ((p, v), z) ∈ S := hmemS p (hp'.trans_le (min_le_right _ _))
      v (hv'.trans_le (min_le_right _ _)) z hz_cl
    have hdist := hU (p, v) z z htS hz_cl (by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
      exact max_lt (hp'.trans_le (min_le_left _ _)) (hv'.trans_le (min_le_left _ _)))
      (by simp [hρ])
    have hΦ0 : Φ ((0, 0), z) = ((g.c.pos 0 i z).val, g.u 0 (g.c.pos 0 i z)) := by
      simp only [Φ, map_zero, (hg.2.2.2.1.2.2.2.2.2.1 _).2.1]
    rwa [hΦ0] at hdist
  choose η hη_pos hη_ev using hchart
  by_cases hm : Nonempty (Fin g.c.m)
  · have hFne : (Finset.univ : Finset (Fin g.c.m)).Nonempty := Finset.univ_nonempty
    let ηmin := Finset.univ.inf' hFne η
    have hηmin : 0 < ηmin := (Finset.lt_inf'_iff hFne).2 (fun i _ => hη_pos i)
    refine ⟨ηmin / C, div_pos hηmin hC, ?_⟩
    have hall : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ i : Fin g.c.m,
        ∀ z ∈ disk 1, ∀ v : I.R, ‖v‖ ≤ η i →
          @dist (g.D.S.P.T × I.X) mTX.toDist
            ((g.c.pos p i z).val, g.tube.exp (g.u 0 (g.c.pos 0 i z)) ((g.frame i z).symm v))
            ((g.c.pos 0 i z).val, g.u 0 (g.c.pos 0 i z)) < δ :=
      Filter.eventually_all.2 hη_ev
    filter_upwards [hEmb, hall, (isOpen_Omega hg).mem_nhds (zero_mem_Omega hg)] with
      p hpEmb hpAll hpΩ ξ hξ i z hz
    have hup : g.u p (g.c.pos p i z) = g.u 0 (g.c.pos 0 i z) :=
      (hg.2.2.2.2.1.2.2 p hpΩ).2.1 i z (Metric.ball_subset_ball (by norm_num) hz)
    have hnorm : ‖g.coreField p (w.fld p ξ) i z‖ ≤ η i := by
      have h0 := (hpEmb ξ).2.2.1 i z hz 0 hk
      rw [norm_iteratedFDeriv_zero] at h0
      calc ‖g.coreField p (w.fld p ξ) i z‖ ≤ C * ‖ξ‖ := h0
        _ ≤ C * (ηmin / C) := mul_le_mul_of_nonneg_left hξ hC.le
        _ = ηmin := mul_div_cancel₀ _ hC.ne'
        _ ≤ η i := Finset.inf'_le _ (Finset.mem_univ i)
    have hmap : (w.tuple p ξ).map (g.c.pos p i z) =
        g.tube.exp (g.u 0 (g.c.pos 0 i z)) ((g.frame i z).symm (g.coreField p (w.fld p ξ) i z)) := by
      simp only [W.tuple, hup, G.coreField, LinearEquiv.symm_apply_apply]
    rw [hmap]
    exact hpAll i z hz _ hnorm
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun _ _ _ i => (hm ⟨i⟩).elim⟩

end CoreClose

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge
