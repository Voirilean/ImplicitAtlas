import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison.Local

noncomputable section
open scoped Manifold ContDiff Topology Classical Matrix
open MeasureTheory Filter Set ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison

variable {Γ : NodalCurve} {n : ℕ} {d : Divisors Γ n} {K : ConnectedComponents Γ.N}
  {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {τ : FrameFamily Γ A ι n}

theorem raw_diff (hB : HolomorphicCharts Γ B) (hs : SplitFrames Γ B d τ)
    (hk : Kills B d τ) {r : SectionFamily A ι} (hr : Solution B r)
    {g : Raw Γ n} (hg : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K),
      Regular d p → ∀ a, p.val ∈ (B.S.chart a).source →
        r a (B.S.chart a p.val) = τ a p.val (g K p))
    (p : Piece ℂ K) {z : ℂ} (hz : z ∈ (chartAt ℂ p).target)
    (hq : Regular d ((chartAt ℂ p).symm z)) :
    DifferentiableAt ℂ (fun w => g K ((chartAt ℂ p).symm w)) z := by
  let q := (chartAt ℂ p).symm z
  obtain ⟨a,ha,hcr⟩ := local_cr hB hs hk q hq
  obtain ⟨ht,he⟩ := inPiece_limit hB q a ha
  let y := B.S.chart a q.val
  have h₁ : DifferentiableAt ℂ ((g K ∘ inPiece B q a) ∘ xy) (zz y) := by
    apply (hcr (r a) (g K ∘ inPiece B q a) ?_
      ((hr.1 a).contDiffAt ((B.S.isOpen_target a).mem_nhds ((B.S.chart a).map_source ha)))).mp
      (hr.2.2 a _ ((B.S.chart a).map_source ha))
    filter_upwards [he, ht.eventually (regular_nhds hs q hq),
      (B.S.isOpen_target a).eventually_mem ((B.S.chart a).map_source ha)] with x hx hreg hx'
    have hax : (inPiece B q a x).val ∈ (B.S.chart a).source :=
      hx.symm ▸ (B.S.chart a).map_target hx'
    have h := hg K _ hreg a hax
    rw [hx, (B.S.chart a).right_inv hx'] at h
    exact h
  let φ := fun w => zz (B.S.chart a (atPiece p w))
  have h₂ : DifferentiableAt ℂ φ z := by
    have hφ := ((hB a).2.1.contMDiffAt ((hB a).1.mem_nhds ha))
    have hψ := (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (H := ℂ)
      (x := p)).contMDiffAt ((chartAt ℂ p).open_target.mem_nhds hz)
    have hι : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun u : Piece ℂ K => u.val) q :=
      contMDiff_subtype_val.contMDiffAt
    have hic := hι.comp z hψ
    have H := (hφ.comp z hic).contDiffAt.differentiableAt le_top
    simpa only [φ, zz_eq, atPiece, Function.comp_def] using H
  have h₃ := h₁.comp z h₂
  apply h₃.congr_of_eventuallyEq
  have hq' : Tendsto (chartAt ℂ p).symm (𝓝 z) (𝓝 q) :=
    ((chartAt ℂ p).continuousAt_symm hz).tendsto
  filter_upwards [hq'.eventually ((chartAt ℂ q).open_source.eventually_mem (mem_chart_source ℂ q)),
    (continuous_subtype_val.continuousAt.tendsto.comp hq').eventually
      ((hB a).1.eventually_mem ha)] with w hw hw'
  simp only [Function.comp_def, φ, xy_zz, inPiece, atPiece]
  change ((chartAt ℂ p).symm w).val ∈ (B.S.chart a).source at hw'
  rw [(B.S.chart a).left_inv hw']
  exact congrArg (g K) ((chartAt ℂ q).left_inv hw).symm

theorem analytic_fill {f : ℂ → ℂ} {x : ℂ} (hf : ContinuousAt f x)
    (h : ∀ᶠ z in 𝓝[≠] x, DifferentiableAt ℂ f z) : AnalyticAt ℂ f x := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨s,hsub,hs,hx⟩ := mem_nhds_iff.mp h
  have hn := hs.mem_nhds hx
  apply DifferentiableOn.analyticAt _ hn
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hn).mp
  exact ⟨fun z hz => (show DifferentiableAt ℂ f z from hsub hz.1 hz.2).differentiableWithinAt, hf⟩

theorem forward (hB : HolomorphicCharts Γ B) (hs : SplitFrames Γ B d τ)
    (hk : Kills B d τ) (r : SectionFamily A ι) (hr : Solution B r) :
    ∃ f : Functions d, Matches B τ r f := by
  obtain ⟨g, hg⟩ := raw_exists hs hr
  suffices ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K) (j : Fin n),
      ∃ h, HasGerm d g p j h by
    obtain ⟨f, hf⟩ := of_germs g this
    refine ⟨f, fun K p hp a ha => ?_⟩
    rw [hf K p hp, hg K p hp a ha]
  intro K p j
  let c := chartAt ℂ p
  let x := c p
  obtain ⟨a,U,e,hU,hu,-,hc,he,-,hd,ht⟩ := hs K p
  let u := fun z => r a (B.S.chart a (atPiece p z))
  let H := fun z => (e (c.symm z)).symm (u z)
  have hsm : ContDiffAt ℝ 1 H x := by
    apply smooth_inv (f := fun z => e (c.symm z)) (smooth_e hU hu he)
    have hrc := (hr.1 a).contDiffAt ((B.S.isOpen_target a).mem_nhds
      ((B.S.chart a).map_source (hc p hu)))
    apply ContDiffAt.comp (g := r a) (f := fun z => B.S.chart a (atPiece p z)) _ _ (chart_in hB p a (hc p hu))
    simp only [atPiece_center]
    exact hrc
  have near : ∀ᶠ z in 𝓝 x, z ∈ c.target ∧ c.symm z ∈ U :=
    (c.open_target.eventually_mem (mem_chart_target ℂ p)).and
      ((piece_limit p).eventually (hU.eventually_mem hu))
  have formula (z : ℂ) (hz : z ∈ c.target) (hz' : c.symm z ∈ U)
      (hreg : Regular d (c.symm z)) :
      H z j = (z - x) ^ (d K j p) * g K (c.symm z) j := by
    have alt : c.symm z ≠ p ∨ ∀ i, d K i p = 0 := by
      by_cases h : c.symm z = p
      · right; rw [h] at hreg; exact hreg
      · exact .inl h
    have h := hg K _ hreg a (hc _ hz')
    rw [ht _ hz' alt a (hc _ hz'), B.T.trans_self a _ (hc _ hz'),
      Matrix.one_mulVec, c.right_inv hz] at h
    change (e (c.symm z)).symm (r a (B.S.chart a (c.symm z).val)) j = _
    rw [h, LinearEquiv.symm_apply_apply]
  have reg (z : ℂ) (hz : z ∈ c.target) (hz' : c.symm z ∈ U) (hn : z ≠ x) :
      Regular d (c.symm z) := hd _ hz' (fun h => hn ((c.right_inv hz).symm.trans (congrArg c h)))
  refine ⟨fun z => H z j, analytic_fill (contDiffAt_pi.mp hsm j).continuousAt ?_, ?_⟩
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hn
    have hu' : z ≠ x := hn
    have hdiff := raw_diff hB hs hk hr hg p hz.1 (reg z hz.1 hz.2 hu')
    have hpow : DifferentiableAt ℂ (fun w => (w - x) ^ (d K j p)) z :=
      (differentiableAt_id.sub_const x).zpow (.inl (sub_ne_zero.mpr hu'))
    apply (hpow.mul (differentiableAt_pi.mp hdiff j)).congr_of_eventuallyEq
    filter_upwards [((c.open_target.eventually_mem hz.1).and
      ((c.continuousAt_symm hz.1).tendsto.eventually (hU.eventually_mem hz.2))),
      isOpen_compl_singleton.eventually_mem hu'] with w hw hn'
    exact formula w hw.1 hw.2 (reg w hw.1 hw.2 hn')
  · filter_upwards [near] with z hz
    by_cases hn : z = x
    · by_cases hp : Regular d p
      · left
        have hreg : Regular d (c.symm z) := by
          rw [hn, show c.symm x = p from c.left_inv (mem_chart_source ℂ p)]
          exact hp
        refine ⟨hreg, ?_⟩
        rw [formula z hz.1 hz.2 hreg, hp j, neg_zero, zpow_zero, one_mul, one_mul]
      · exact .inr ⟨hn,hp⟩
    · have hreg := reg z hz.1 hz.2 hn
      refine .inl ⟨hreg, ?_⟩
      rw [formula z hz.1 hz.2 hreg, ← mul_assoc, ← zpow_add₀ (sub_ne_zero.mpr hn),
        neg_add_cancel, zpow_zero, one_mul]

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison
