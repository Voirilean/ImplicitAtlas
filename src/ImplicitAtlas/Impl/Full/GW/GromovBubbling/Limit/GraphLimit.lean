import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Disc
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice

/-!
# Hausdorff limits of the graphs

A universal chart at the rigid limit curve carries the marked domains of the tail.  Along a
subsequence the graphs of the maps converge in the Hausdorff metric, and equicontinuity makes
the limit the graph of a continuous map on the limit curve.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

open private stableRange_of_rigid from ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice

theorem intoUniversal_iso {g m : ℕ} {A B : StableMarked g m} (e : MarkedCurve.Iso A.val B.val)
    (x : A.val.curve.C) : intoUniversal B (e.hom x) = intoUniversal A x :=
  (Quotient.sound (s := UniversalCurve.setoid (markedRelation g m))
    (a := ⟨A, x⟩) (b := ⟨B, e.hom x⟩) ⟨e.hom, ⟨e, rfl⟩, e.hom_mark, rfl⟩).symm

theorem neBot_nhdsNE_surface {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] (x : N) :
    (𝓝[≠] x).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
  intro U hU
  set c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have h1 : c '' (c.source ∩ U) ∈ 𝓝 (c x) := by
    rw [← c.map_nhds_eq hx]
    exact Filter.image_mem_map (Filter.inter_mem (c.open_source.mem_nhds hx) hU)
  obtain ⟨z, hz, hz'⟩ := Filter.nonempty_of_mem (f := 𝓝[≠] (c x))
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h1) self_mem_nhdsWithin)
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨y, hy.2, fun h => hz' (by rw [mem_singleton_iff.1 h]; rfl)⟩

/-- Away from the branches of the nodes is dense in the curve. -/
theorem dense_nonBranch (A : NodalCurve) : Dense (A.ν '' A.branchPointsᶜ) := by
  haveI : ∀ x : A.N, (𝓝[≠] x).NeBot := neBot_nhdsNE_surface
  have h : Dense (A.branchPointsᶜ) := by
    rw [compl_eq_univ_diff]
    exact dense_univ.diff_finite A.branchPoints_finite
  exact A.ν_surjective.denseRange.dense_image A.isQuotientMap.continuous h

/-- Points of a holomorphic disc family converge in the universal curve. -/
theorem tendsto_disc {g m : ℕ} [TopologicalSpace (PointedClasses g m)] (P : CurvePatch g m)
    (htot : Continuous P.total) {b0 : P.B} (Dc : DiscChart P b0) {b : ℕ → P.B}
    (hb : Tendsto b atTop (𝓝 b0)) {z : ℕ → ℂ} {z0 : ℂ} (hz : Tendsto z atTop (𝓝 z0))
    (hz0 : z0 ∈ Metric.ball (0 : ℂ) Dc.r) :
    Tendsto (fun k => intoUniversal (P.obj (b k)) ((P.obj (b k)).val.curve.ν (Dc.lam (b k) (z k))))
      atTop (𝓝 (intoUniversal (P.obj b0) ((P.obj b0).val.curve.ν (Dc.lam b0 z0)))) := by
  have hc : ContinuousAt (fun q : ℂ × P.B => P.total (Dc.ψ q.1 q.2)) (z0, b0) :=
    htot.continuousAt.comp (Dc.cont.continuousAt
      ((Metric.isOpen_ball.prod Dc.isOpen_V).mem_nhds ⟨hz0, Dc.mem_V⟩))
  have h := hc.tendsto.comp (hz.prod_mk_nhds hb)
  have h0 : P.total (Dc.ψ z0 b0)
      = intoUniversal (P.obj b0) ((P.obj b0).val.curve.ν (Dc.lam b0 z0)) := by
    rw [← total_pt, Dc.pt_lam b0 Dc.mem_V z0 hz0]
  refine h0 ▸ h.congr' ?_
  filter_upwards [hb.eventually (Dc.isOpen_V.mem_nhds Dc.mem_V),
    hz.eventually (Metric.isOpen_ball.mem_nhds hz0)] with k hk hzk
  show P.total (Dc.ψ (z k) (b k)) = _
  rw [← total_pt, Dc.pt_lam _ hk _ hzk]

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}
  {D : GraphMetrics X} {a : ℕ → StableMap J β g n}

open Classical in
/-- A universal chart at the limit curve containing the marked domains of the tail. -/
theorem exists_centre (hD : D.DMCompatible) (S : Bubbling.Marked D a) (hr : S.Rigid) :
    letI := D.curves.points g (n+S.ℓ)
    ∃ P : CurvePatch g (n+S.ℓ), CurvePatchHolomorphic P ∧ Continuous P.total ∧
      ∃ b0 : P.B, Nonempty (MarkedCurve.Iso (P.obj b0).val S.C.val) ∧
        ∃ b : ℕ → P.B, Tendsto b atTop (𝓝 b0) ∧
          ∀ᶠ k in atTop, Nonempty (MarkedCurve.Iso (P.obj (b k)).val (S.L k).curve.val) := by
  obtain ⟨⟨A, hA⟩, _⟩ := hD
  have hsr : stableRange g (n+S.ℓ) := stableRange_of_rigid S.C.val hr
  obtain ⟨hhol, hatlas, -, -⟩ := hA g (n+S.ℓ) hsr
  letI := D.curves.curves g (n+S.ℓ)
  letI := D.curves.points g (n+S.ℓ)
  obtain ⟨-, -, -, -, -, hx, -, -⟩ := hatlas
  have hx' := hx (DMcoarsePoint (markedRelation g (n+S.ℓ)) S.C)
  have hhol' := hhol (DMcoarsePoint (markedRelation g (n+S.ℓ)) S.C)
  generalize A g (n+S.ℓ) hsr (DMcoarsePoint (markedRelation g (n+S.ℓ)) S.C) = P at hx' hhol'
  obtain ⟨⟨b0, hb0⟩, -, hbo, htc, -⟩ := hx'
  have he0 : Nonempty (MarkedCurve.Iso (P.obj b0).val S.C.val) := by
    obtain ⟨f, hf, -⟩ := (DMcoarsePoint_eq _ (P.obj b0) S.C).1
      (show DMcoarsePoint (markedRelation g (n+S.ℓ)) (P.obj b0) = _ from hb0)
    obtain ⟨e, -⟩ := (iso_mem_iff).1 hf
    exact ⟨e⟩
  haveI : (𝓝 b0).IsCountablyGenerated := by
    rw [← (chartAt (BaseModel g (n+S.ℓ)) b0).symm_map_nhds_eq (mem_chart_source _ b0)]
    infer_instance
  obtain ⟨V, hV⟩ := (𝓝 b0).exists_antitone_basis
  let y : ℕ → StableClasses g (n+S.ℓ) :=
    fun k => DMcoarsePoint (markedRelation g (n+S.ℓ)) (S.L k).curve
  have hy : ∀ m, ∀ᶠ k in atTop, y k ∈ P.base '' V m := by
    intro m
    refine S.conv.eventually (p := fun t => t ∈ P.base '' V m) ?_
    show P.base '' V m ∈ 𝓝 (DMcoarsePoint (markedRelation g (n+S.ℓ)) S.C)
    rw [← hb0]
    exact hbo.image_mem_nhds (hV.toHasBasis.mem_of_mem trivial)
  let μ : ℕ → ℕ := fun k => Nat.findGreatest (fun m => y k ∈ P.base '' V m) k
  let b : ℕ → P.B := fun k => if h : y k ∈ P.base '' V (μ k) then h.choose else b0
  have hb : ∀ m, ∀ᶠ k in atTop, b k ∈ V m ∧ P.base (b k) = y k := by
    intro m
    filter_upwards [hy m, eventually_ge_atTop m] with k hk hmk
    have h1 : m ≤ μ k := Nat.le_findGreatest hmk hk
    have h2 : y k ∈ P.base '' V (μ k) :=
      Nat.findGreatest_spec (P := fun m => y k ∈ P.base '' V m) hmk hk
    have h3 : b k = h2.choose := dif_pos h2
    rw [h3]
    exact ⟨hV.antitone h1 h2.choose_spec.1, h2.choose_spec.2⟩
  refine ⟨P, hhol', htc, b0, he0, b, ?_, ?_⟩
  · exact hV.toHasBasis.tendsto_right_iff.2 fun m _ => (hb m).mono fun _ h => h.1
  · refine (hb 0).mono fun k h => ?_
    obtain ⟨f, hf, -⟩ := (DMcoarsePoint_eq _ (P.obj (b k)) (S.L k).curve).1 h.2
    obtain ⟨e, -⟩ := (iso_mem_iff).1 hf
    exact ⟨e⟩

/-- A subsequence along which the graphs converge to the graph of a continuous map of the
limit curve, together with a universal chart carrying the marked domains. -/
structure GraphLimit (D : GraphMetrics X) (S : Bubbling.Marked D a) where
  ψ : ℕ → ℕ
  ψmono : StrictMono ψ
  u : S.C.val.curve.C → X
  cont : Continuous u
  graph_tendsto : letI := D.product g (n+S.ℓ)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      graphClose (S.L (ψ k)).image (graph u (intoUniversal S.C)) ε
  value_tendsto : letI := D.curves.points g (n+S.ℓ)
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∀ (w : ∀ k, (a (S.idx (ψ (φ k)))).domain.curve.C) (x : S.C.val.curve.C),
      Tendsto (fun k => intoUniversal (S.L (ψ (φ k))).curve (w k)) atTop
        (𝓝 (intoUniversal S.C x)) →
      Tendsto (fun k => (a (S.idx (ψ (φ k)))).u (w k)) atTop (𝓝 (u x))
  P : CurvePatch g (n+S.ℓ)
  hol : CurvePatchHolomorphic P
  total_cont : letI := D.curves.points g (n+S.ℓ); Continuous P.total
  b0 : P.B
  e0 : MarkedCurve.Iso (P.obj b0).val S.C.val
  b : ℕ → P.B
  b_tendsto : Tendsto b atTop (𝓝 b0)
  e : ∀ k, MarkedCurve.Iso (P.obj (b k)).val (S.L (ψ k)).curve.val

theorem exists_graphLimit (hD : D.DMCompatible) (S : Bubbling.Marked D a) (hr : S.Rigid)
    (heq : S.Equicontinuous) : Nonempty (GraphLimit D S) := by
  classical
  obtain ⟨P, hP, htot, b0, ⟨e0⟩, b, hb, he⟩ := exists_centre hD S hr
  have hcf : ContinuousFibres D.curves := hD.2
  have hsr : stableRange g (n+S.ℓ) := stableRange_of_rigid S.C.val hr
  obtain ⟨A, hA⟩ := hD.1
  obtain ⟨-, hatlas, -, -⟩ := hA g (n+S.ℓ) hsr
  letI := D.curves.curves g (n+S.ℓ)
  letI := D.curves.points g (n+S.ℓ)
  obtain ⟨-, hSt2, hPc, hPt2, hcp, -, -, hfib⟩ := hatlas
  haveI := hSt2
  haveI := hPc
  haveI := hPt2
  haveI := M.compact
  haveI := M.hausdorff
  letI m' : MetricSpace (X × PointedClasses g (n+S.ℓ)) :=
    (D.product g (n+S.ℓ)).replaceTopology (D.compatible g (n+S.ℓ)).symm
  have hc : ∀ k, IsCompact (S.L k).image := by
    intro k
    letI := (a (S.idx k)).domain.curve.compactSpace_C
    exact isCompact_range ((a (S.idx k)).continuous.prod_mk (hcf _ _ (S.L k).curve))
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  let K : ℕ → NonemptyCompacts (X × PointedClasses g (n+S.ℓ)) := fun k =>
    ⟨⟨(S.L (k+N)).image, hc (k+N)⟩, (S.L (k+N)).image_nonempty⟩
  obtain ⟨Γ, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := K) (fun _ => mem_univ _)
  let ψ : ℕ → ℕ := fun k => φ k + N
  have hψ : StrictMono ψ := fun i j h => Nat.add_lt_add_right (hφ h) N
  have hΓc : IsCompact (Γ : Set (X × PointedClasses g (n+S.ℓ))) := Γ.isCompact
  have hΓn : (Γ : Set (X × PointedClasses g (n+S.ℓ))).Nonempty := Γ.nonempty
  have hd : Tendsto (fun k => Metric.hausdorffDist (S.L (ψ k)).image
      (Γ : Set (X × PointedClasses g (n+S.ℓ)))) atTop (𝓝 0) := by
    exact tendsto_iff_dist_tendsto_zero.1 hlim
  have hfin : ∀ k, EMetric.hausdorffEdist (S.L (ψ k)).image
      (Γ : Set (X × PointedClasses g (n+S.ℓ))) ≠ ⊤ := fun k =>
    Metric.hausdorffEdist_ne_top_of_nonempty_of_bounded (S.L (ψ k)).image_nonempty hΓn
      (hc _).isBounded hΓc.isBounded
  -- every point of the limit is a limit of points of the graphs
  have hreach : ∀ p ∈ (Γ : Set (X × PointedClasses g (n+S.ℓ))),
      ∃ q : ℕ → X × PointedClasses g (n+S.ℓ), (∀ k, q k ∈ (S.L (ψ k)).image) ∧
        Tendsto q atTop (𝓝 p) := by
    intro p hp
    have h := fun k => (hc (ψ k)).exists_infDist_eq_dist (S.L (ψ k)).image_nonempty p
    choose q hq hqd using h
    refine ⟨q, hq, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hd
    rw [dist_comm, ← hqd k, Metric.hausdorffDist_comm]
    refine Metric.infDist_le_hausdorffDist_of_mem hp ?_
    rw [EMetric.hausdorffEdist_comm]
    exact hfin k
  -- every limit of points of the graphs lies in the limit
  have hclosed : ∀ φ' : ℕ → ℕ, Tendsto φ' atTop atTop →
      ∀ q : ℕ → X × PointedClasses g (n+S.ℓ), (∀ k, q k ∈ (S.L (ψ (φ' k))).image) →
      ∀ p, Tendsto q atTop (𝓝 p) → p ∈ (Γ : Set (X × PointedClasses g (n+S.ℓ))) := by
    intro φ' hφ' q hq p hqp
    have h1 : Tendsto (fun k => Metric.infDist (q k) (Γ : Set (X × PointedClasses g (n+S.ℓ))))
        atTop (𝓝 (Metric.infDist p (Γ : Set (X × PointedClasses g (n+S.ℓ))))) :=
      ((Metric.continuous_infDist_pt _).tendsto p).comp hqp
    have h2 : Tendsto (fun k => Metric.infDist (q k) (Γ : Set (X × PointedClasses g (n+S.ℓ))))
        atTop (𝓝 0) :=
      squeeze_zero (fun _ => Metric.infDist_nonneg)
        (fun k => Metric.infDist_le_hausdorffDist_of_mem (hq k) (hfin _)) (hd.comp hφ')
    exact (hΓc.isClosed.mem_iff_infDist_zero hΓn).2 (tendsto_nhds_unique h1 h2)
  have hsnd : ∀ p ∈ (Γ : Set (X × PointedClasses g (n+S.ℓ))),
      ∃ x, intoUniversal S.C x = p.2 := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := hreach p hp
    have h1 : Tendsto (fun k => UniversalCurve.coarseProjQuot (markedRelation g (n+S.ℓ)) (q k).2)
        atTop (𝓝 (UniversalCurve.coarseProjQuot (markedRelation g (n+S.ℓ)) p.2)) :=
      (hcp.tendsto _).comp ((continuous_snd.tendsto p).comp hqp)
    have h2 : Tendsto (fun k => UniversalCurve.coarseProjQuot (markedRelation g (n+S.ℓ)) (q k).2)
        atTop (𝓝 (DMcoarsePoint (markedRelation g (n+S.ℓ)) S.C)) := by
      refine (S.conv.comp hψ.tendsto_atTop).congr fun k => ?_
      obtain ⟨z, hz⟩ := hq k
      rw [← hz]
      rfl
    obtain ⟨x, hx⟩ := (hfib S.C).2.1 ⟨p.2, tendsto_nhds_unique h1 h2⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  have hsingle : ∀ p ∈ (Γ : Set (X × PointedClasses g (n+S.ℓ))),
      ∀ p' ∈ (Γ : Set (X × PointedClasses g (n+S.ℓ))), p.2 = p'.2 → p.1 = p'.1 := by
    intro p hp p' hp' h2
    by_contra hne
    obtain ⟨q, hq, hqp⟩ := hreach p hp
    obtain ⟨q', hq', hqp'⟩ := hreach p' hp'
    obtain ⟨U, W, hU, hW, hdU, hwW, hUW⟩ : SeparatedNhds (Set.diagonal X) {(p.1, p'.1)} :=
      SeparatedNhds.of_isCompact_isCompact isClosed_diagonal.isCompact isCompact_singleton
        (Set.disjoint_singleton_right.2 fun h => hne h)
    obtain ⟨δ, hδ, hev⟩ := heq U hU hdU
    choose z hz using hq
    choose z' hz' using hq'
    have hdist : Tendsto (fun k => dist (q k).2 (q' k).2) atTop (𝓝 0) := by
      have h := Filter.Tendsto.dist ((continuous_snd.tendsto p).comp hqp)
        ((continuous_snd.tendsto p').comp hqp')
      rwa [h2, dist_self] at h
    have h1 : Tendsto (fun k => ((q k).1, (q' k).1)) atTop (𝓝 (p.1, p'.1)) :=
      ((continuous_fst.tendsto p).comp hqp).prod_mk_nhds ((continuous_fst.tendsto p').comp hqp')
    have hW' : ∀ᶠ k in atTop, ((q k).1, (q' k).1) ∈ W :=
      h1.eventually (hW.mem_nhds (hwW rfl))
    obtain ⟨k, hkW, hkU, hkd⟩ := (hW'.and ((hψ.tendsto_atTop.eventually hev).and
      (hdist.eventually (gt_mem_nhds hδ)))).exists
    have h3 := hkU (z k) (z' k) (by
      have e1 : (q k).2 = intoUniversal (S.L (ψ k)).curve (z k) := by rw [← hz k]
      have e2 : (q' k).2 = intoUniversal (S.L (ψ k)).curve (z' k) := by rw [← hz' k]
      rw [← e1, ← e2]
      exact hkd)
    have h4 : ((a (S.idx (ψ k))).u (z k), (a (S.idx (ψ k))).u (z' k)) = ((q k).1, (q' k).1) := by
      rw [← hz k, ← hz' k]
    rw [h4] at h3
    exact Set.disjoint_left.1 hUW h3 hkW
  have hinj : Function.Injective (intoUniversal S.C) := by
    intro x y h
    obtain ⟨σ, hσ⟩ := ((hfib S.C).2.2 x y).1 (Subtype.ext h)
    have h1 : σ = 1 := hr.elim _ _
    rw [h1] at hσ
    exact hσ
  have hιc : Continuous (intoUniversal S.C) := hcf _ _ S.C
  -- the points of the limit curve away from the nodes are reached through discs
  have hsurj : ∀ x : S.C.val.curve.C,
      ∃ p ∈ (Γ : Set (X × PointedClasses g (n+S.ℓ))), p.2 = intoUniversal S.C x := by
    have hcl : IsClosed (intoUniversal S.C ⁻¹' (Prod.snd ''
        (Γ : Set (X × PointedClasses g (n+S.ℓ))))) :=
      ((hΓc.image continuous_snd).isClosed).preimage hιc
    have hdense : Dense (e0.hom '' ((P.obj b0).val.curve.ν ''
        (P.obj b0).val.curve.branchPointsᶜ)) :=
      e0.hom.surjective.denseRange.dense_image e0.continuous_hom (dense_nonBranch _)
    have hsub : e0.hom '' ((P.obj b0).val.curve.ν '' (P.obj b0).val.curve.branchPointsᶜ) ⊆
        intoUniversal S.C ⁻¹' (Prod.snd '' (Γ : Set (X × PointedClasses g (n+S.ℓ)))) := by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨Dc, -, hlam⟩ := exists_discChart P hP b0 p hp univ isOpen_univ (mem_univ _)
      let w : ∀ k, (a (S.idx (ψ k))).domain.curve.C := fun k =>
        (Classical.choice (hN (ψ k) (Nat.le_add_left _ _))).hom
          ((P.obj (b (ψ k))).val.curve.ν (Dc.lam (b (ψ k)) 0))
      have hw : Tendsto (fun k => intoUniversal (S.L (ψ k)).curve (w k)) atTop
          (𝓝 (intoUniversal S.C (e0.hom ((P.obj b0).val.curve.ν p)))) := by
        have h := tendsto_disc P htot Dc (hb.comp hψ.tendsto_atTop) (z := fun _ => 0) (z0 := 0)
          tendsto_const_nhds (Metric.mem_ball_self Dc.pos)
        rw [hlam, ← intoUniversal_iso e0] at h
        exact h.congr fun k => (intoUniversal_iso _ _).symm
      obtain ⟨p0, -, σ, hσ, hp0⟩ := isCompact_univ.tendsto_subseq
        (x := fun k => ((a (S.idx (ψ k))).u (w k), intoUniversal (S.L (ψ k)).curve (w k)))
        (fun _ => mem_univ _)
      refine ⟨p0, hclosed σ hσ.tendsto_atTop _ (fun k => ⟨w (σ k), rfl⟩) p0 hp0, ?_⟩
      exact tendsto_nhds_unique ((continuous_snd.tendsto p0).comp hp0) (hw.comp hσ.tendsto_atTop)
    intro x
    have h := hcl.closure_subset_iff.2 hsub
    rw [hdense.closure_eq] at h
    exact h (mem_univ x)
  choose p hp hp2 using hsurj
  let u : S.C.val.curve.C → X := fun x => (p x).1
  have hgraph : (Γ : Set (X × PointedClasses g (n+S.ℓ))) = graph u (intoUniversal S.C) := by
    ext q
    constructor
    · intro hq
      obtain ⟨x, hx⟩ := hsnd q hq
      exact ⟨x, Prod.ext (hsingle (p x) (hp x) q hq (by rw [hp2, hx])) hx⟩
    · rintro ⟨x, rfl⟩
      have h : (u x, intoUniversal S.C x) = p x := Prod.ext rfl (hp2 x).symm
      show (u x, intoUniversal S.C x) ∈ (Γ : Set (X × PointedClasses g (n+S.ℓ)))
      rw [h]
      exact hp x
  have hu : Continuous u := by
    refine continuous_iff_isClosed.2 fun F hF => ?_
    have h : u ⁻¹' F = intoUniversal S.C ⁻¹' (Prod.snd ''
        ((Γ : Set (X × PointedClasses g (n+S.ℓ))) ∩ Prod.fst ⁻¹' F)) := by
      ext x
      constructor
      · intro hx
        exact ⟨p x, ⟨hp x, hx⟩, hp2 x⟩
      · rintro ⟨q, ⟨hq, hqF⟩, hq2⟩
        have h1 : q.1 = u x := hsingle q hq (p x) (hp x) (by rw [hq2, hp2])
        show u x ∈ F
        rw [← h1]
        exact hqF
    rw [h]
    exact (((hΓc.inter_right (hF.preimage continuous_fst)).image continuous_snd).isClosed).preimage
      hιc
  refine ⟨{
    ψ := ψ
    ψmono := hψ
    u := u
    cont := hu
    graph_tendsto := ?_
    value_tendsto := ?_
    P := P
    hol := hP
    total_cont := htot
    b0 := b0
    e0 := e0
    b := fun k => b (ψ k)
    b_tendsto := hb.comp hψ.tendsto_atTop
    e := fun k => Classical.choice (hN (ψ k) (Nat.le_add_left _ _)) }⟩
  · intro ε hε
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with k hk
    rw [← hgraph]
    exact (graphClose_iff (hc _) hΓc (S.L (ψ k)).image_nonempty hΓn).2 hk
  · intro φ' hφ' w x hw
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨p0, -, σ, hσ, hp0⟩ := isCompact_univ.tendsto_subseq
      (x := fun k => ((a (S.idx (ψ (φ' (ns k))))).u (w (ns k)),
        intoUniversal (S.L (ψ (φ' (ns k)))).curve (w (ns k)))) (fun _ => mem_univ _)
    have hmem : p0 ∈ (Γ : Set (X × PointedClasses g (n+S.ℓ))) :=
      hclosed (fun k => φ' (ns (σ k))) (hφ'.comp (hns.comp hσ.tendsto_atTop)) _
        (fun k => ⟨w (ns (σ k)), rfl⟩) p0 hp0
    have h2 : p0.2 = intoUniversal S.C x :=
      tendsto_nhds_unique ((continuous_snd.tendsto p0).comp hp0)
        (hw.comp (hns.comp hσ.tendsto_atTop))
    have h1 : p0.1 = u x := hsingle p0 hmem (p x) (hp x) (by rw [h2, hp2])
    exact ⟨σ, h1 ▸ (continuous_fst.tendsto p0).comp hp0⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end
