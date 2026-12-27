import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.VisibleLocal

/-!
# Finitely many discs cover the nearby fibres away from the nodes

A nonconstant component carries a definite amount of energy, and by non-concentration only a
small part of it lies near the nodes.  The rest is carried by finitely many holomorphic discs,
on which energies converge.  So some component of the limit is nonconstant and is reached by
the given components through discs; connectedness propagates this to the whole component.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

set_option maxHeartbeats 400000

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}
  {D : GraphMetrics X} {a : ℕ → StableMap J β g n} {S : Bubbling.Marked D a} (G : GraphLimit D S)

/-- Away from fixed balls around the nodes, the nearby fibres are covered by finitely many
discs on which the maps converge with their energies. -/
theorem exists_disc_cover (hD : D.DMCompatible) (hJ : LocalFacts J) (hNC : S.NoConcentration)
    {δ : ℝ} (hδ : 0 < δ) :
    letI := D.curves.points g (n+S.ℓ)
    ∃ (t : Finset (G.P.obj G.b0).val.curve.N)
      (Dc : (G.P.obj G.b0).val.curve.N → DiscChart G.P G.b0)
      (σ : (G.P.obj G.b0).val.curve.N → ℝ),
      (∀ y ∈ t, 0 < σ y ∧ Metric.ball (0 : ℂ) (σ y) ⊆ Metric.ball (0 : ℂ) (Dc y).r ∧
        ∀ Q : Set ℂ, IsCompact Q → Q ⊆ Metric.ball (0 : ℂ) (σ y) →
          Tendsto (fun k => localEnergy J (discSeq G (Dc y) k) Q) atTop
            (𝓝 (localEnergy J (discLim G (Dc y)) Q))) ∧
      ∀ᶠ k in atTop, ∀ z : (G.P.obj (G.b k)).val.curve.N,
        (∀ x ∈ (G.P.obj G.b0).val.curve.nodes,
          δ ≤ dist (intoUniversal (G.P.obj (G.b k)) ((G.P.obj (G.b k)).val.curve.ν z))
            (intoUniversal (G.P.obj G.b0) x)) →
        ∃ y ∈ t, z ∈ (Dc y).lam (G.b k) '' Metric.closedBall (0 : ℂ) (σ y / 2) := by
  classical
  letI := D.curves.points g (n+S.ℓ)
  set C0 := (G.P.obj G.b0).val.curve with hC0
  have hcf : ContinuousFibres D.curves := hD.2
  have hι : Continuous (fun w : C0.N => intoUniversal (G.P.obj G.b0) (C0.ν w)) :=
    (hcf _ _ (G.P.obj G.b0)).comp C0.isQuotientMap.continuous
  let K : Set C0.N := {w | ∀ x ∈ C0.nodes,
    δ / 2 ≤ dist (intoUniversal (G.P.obj G.b0) (C0.ν w)) (intoUniversal (G.P.obj G.b0) x)}
  have hK : IsCompact K := by
    have h : K = ⋂ x ∈ C0.nodes,
        {w | δ / 2 ≤ dist (intoUniversal (G.P.obj G.b0) (C0.ν w))
          (intoUniversal (G.P.obj G.b0) x)} := by
      ext w
      simp [K]
    rw [h]
    exact (isClosed_biInter fun x _ =>
      isClosed_le continuous_const (hι.dist continuous_const)).isCompact
  have hKb : ∀ w ∈ K, w ∉ C0.branchPoints := by
    rintro w hw ⟨w', hne, he⟩
    have h := hw (C0.ν w) ⟨w, w', hne, rfl, he.symm⟩
    rw [dist_self] at h
    linarith
  have h0 : ∀ Dc : DiscChart G.P G.b0, (0 : ℂ) ∈ Metric.ball (0 : ℂ) Dc.r :=
    fun Dc => Metric.mem_ball_self Dc.pos
  have hex : ∀ y ∈ K, ∃ (Dc : DiscChart G.P G.b0) (σ : ℝ), 0 < σ ∧
      Metric.ball (0 : ℂ) σ ⊆ Metric.ball (0 : ℂ) Dc.r ∧
      (∀ Q : Set ℂ, IsCompact Q → Q ⊆ Metric.ball (0 : ℂ) σ →
        Tendsto (fun k => localEnergy J (discSeq G Dc k) Q) atTop
          (𝓝 (localEnergy J (discLim G Dc) Q))) ∧
      Dc.lam G.b0 0 = y := by
    intro y hy
    obtain ⟨Dc, hlam⟩ := exists_discAt G (hKb y hy)
    obtain ⟨σ, hσ, hsub, -, hen⟩ := disc_holomorphic G hJ hNC Dc (h0 Dc)
    exact ⟨Dc, σ, hσ, hsub, hen, hlam⟩
  haveI := nonempty_discChart G
  choose! Dc σ hσ hsub hen hlam using hex
  let Ω : C0.N → Set C0.N := fun y =>
    pt G.P G.b0 ⁻¹' (Dc y).W ∩ (fun w => (Dc y).φ (pt G.P G.b0 w)) ⁻¹'
      Metric.ball (0 : ℂ) (σ y / 2)
  have hΩo : ∀ y, IsOpen (Ω y) := fun y =>
    ((Dc y).hol_inv G.b0 (Dc y).mem_V).continuousOn.isOpen_inter_preimage
      ((Dc y).isOpen_W.preimage (continuous_pt G.P G.b0)) Metric.isOpen_ball
  have hself : ∀ y ∈ K, y ∈ Ω y := by
    intro y hy
    have hpt : pt G.P G.b0 y = (Dc y).ψ 0 G.b0 := by
      rw [← (Dc y).pt_lam G.b0 (Dc y).mem_V 0 (h0 _), hlam y hy]
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, hpt]
      exact (Dc y).mem_W G.b0 (Dc y).mem_V 0 (h0 _)
    · show (Dc y).φ (pt G.P G.b0 y) ∈ Metric.ball (0 : ℂ) (σ y / 2)
      rw [hpt, (Dc y).φ_ψ G.b0 (Dc y).mem_V 0 (h0 _)]
      exact Metric.mem_ball_self (by linarith [hσ y hy])
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover Ω (fun y hy => (hΩo y).mem_nhds (hself y hy))
  refine ⟨t, Dc, σ, fun y hy => ⟨hσ y (htK y hy), hsub y (htK y hy), hen y (htK y hy)⟩, ?_⟩
  by_contra hcon
  obtain ⟨ks, hks, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push_neg at hbad
  choose z hzt hz using hbad
  have hb : Tendsto (fun k => G.b (ks k)) atTop (𝓝 G.b0) := G.b_tendsto.comp hks.tendsto_atTop
  haveI := G.P.geom.base_hausdorff
  haveI := G.P.geom.total_hausdorff
  haveI : FirstCountableTopology G.P.T := ⟨fun y => by
    rw [← (chartAt (TotalModel g (n+S.ℓ)) y).symm_map_nhds_eq (mem_chart_source _ y)]
    infer_instance⟩
  have hcomp := G.P.proper _ hb.isCompact_insert_range
  obtain ⟨y0, -, ρ, hρ, hy0⟩ := hcomp.tendsto_subseq
    (x := fun k => pt G.P (G.b (ks k)) (z k)) (fun k => by
      rw [mem_preimage, proj_pt]
      exact Or.inr ⟨k, rfl⟩)
  have hproj : G.P.F.proj y0 = G.b0 := by
    have h1 := (G.P.F.proj_continuous.tendsto y0).comp hy0
    have h2 : Tendsto (fun k => G.b (ks (ρ k))) atTop (𝓝 G.b0) := hb.comp hρ.tendsto_atTop
    refine tendsto_nhds_unique (h1.congr fun k => ?_) h2
    exact proj_pt G.P _ _
  obtain ⟨p0, hp0⟩ := exists_pt_eq G.P G.b0 y0 hproj
  have hlim : Tendsto (fun k => intoUniversal (G.P.obj (G.b (ks (ρ k))))
      ((G.P.obj (G.b (ks (ρ k)))).val.curve.ν (z (ρ k)))) atTop
      (𝓝 (intoUniversal (G.P.obj G.b0) (C0.ν p0))) := by
    have h1 := (G.total_cont.tendsto y0).comp hy0
    rw [← hp0, total_pt] at h1
    exact h1.congr fun k => total_pt G.P _ _
  have hp0K : p0 ∈ K := by
    intro x hx
    have h1 := Filter.Tendsto.dist hlim
      (tendsto_const_nhds (x := intoUniversal (G.P.obj G.b0) x))
    have h2 := ge_of_tendsto' h1 fun k => hzt (ρ k) x hx
    linarith
  obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (ht hp0K)
  have hyW : y0 ∈ (Dc y).W := hp0 ▸ hpy.1
  have hyφ : (Dc y).φ y0 ∈ Metric.ball (0 : ℂ) (σ y / 2) := hp0 ▸ hpy.2
  have hφt : Tendsto (fun k => (Dc y).φ (pt G.P (G.b (ks (ρ k))) (z (ρ k)))) atTop
      (𝓝 ((Dc y).φ y0)) :=
    ((Dc y).cont_φ.continuousAt ((Dc y).isOpen_W.mem_nhds hyW)).tendsto.comp hy0
  have hfin : ∀ᶠ k in atTop,
      pt G.P (G.b (ks (ρ k))) (z (ρ k)) ∈ (Dc y).W ∧
      (Dc y).φ (pt G.P (G.b (ks (ρ k))) (z (ρ k))) ∈ Metric.ball (0 : ℂ) (σ y / 2) ∧
      G.b (ks (ρ k)) ∈ (Dc y).V :=
    (hy0.eventually ((Dc y).isOpen_W.mem_nhds hyW)).and
      ((hφt.eventually (Metric.isOpen_ball.mem_nhds hyφ)).and
        ((hb.comp hρ.tendsto_atTop).eventually ((Dc y).isOpen_V.mem_nhds (Dc y).mem_V)))
  obtain ⟨k, hkW, hkφ, hkV⟩ := hfin.exists
  have h := (Dc y).eq_lam _ hkV (z (ρ k)) hkW
  exact hz (ρ k) y hy ⟨_, Metric.ball_subset_closedBall hkφ, h.2⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end
