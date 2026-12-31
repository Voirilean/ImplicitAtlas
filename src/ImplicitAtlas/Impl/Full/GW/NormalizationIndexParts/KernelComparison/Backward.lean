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

def admissible (B : CompactNormalizedBundle Γ.N A ι) (τ : FrameFamily Γ A ι n)
    (f : Functions d) (x : Γ.N) (v : A → ι → ℝ) : Prop :=
  (∀ a b, x ∈ (B.S.chart a).source → x ∈ (B.S.chart b).source →
    v b = B.T.trans a b x *ᵥ v a) ∧
  (∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K), p.val = x → Regular d p →
    ∀ a, x ∈ (B.S.chart a).source → v a = τ a x (column f p)) ∧
  ∀ b, x ∈ (B.S.chart b).source →
    ∃ u : PlaneCoord → ι → ℝ, ContDiffAt ℝ 1 u (B.S.chart b x) ∧
      u (B.S.chart b x) = v b ∧
      ∀ᶠ y in 𝓝 (B.S.chart b x), y = B.S.chart b x ∨
        ∃ (K : ConnectedComponents Γ.N) (q : Piece ℂ K), q.val = (B.S.chart b).symm y ∧
          Regular d q ∧ u y = τ b q.val (column f q)

theorem admissible_exists (hB : HolomorphicCharts Γ B) (hs : SplitFrames Γ B d τ)
    (f : Functions d) (p : Piece ℂ K) : ∃ v, admissible B τ f p.val v := by
  obtain ⟨a,U,e,hU,hu,hsub,hc,he,-,hd,ht⟩ := hs K p
  let c := chartAt ℂ p
  let x := c p
  choose h hh hφ using fun j => column_germ f p j
  let H := fun z => fun j => h j z
  let v := fun b => B.T.trans a b p.val *ᵥ e p (H x)
  have ha := hc p hu
  have ht' (b : A) (q : Piece ℂ K) (hq : q ∈ U) (hb : q.val ∈ (B.S.chart b).source)
      (hr : Regular d q)
      (hval : ∀ j, column f q j = (c q - x) ^ (-d K j p) * h j (c q)) :
      τ b q.val (column f q) = B.T.trans a b q.val *ᵥ e q (H (c q)) := by
    have alt : q ≠ p ∨ ∀ i, d K i p = 0 := by
      by_cases hu' : q = p
      · subst q; exact .inr hr
      · exact .inl hu'
    rw [ht q hq alt b hb]
    apply congrArg (B.T.trans a b q.val).mulVec
    apply congrArg (e q)
    funext j
    rw [hval j]
    rcases alt with hne | hzero
    · have hne' : c q - x ≠ 0 := sub_ne_zero.mpr fun eq =>
        hne (c.injOn (hsub hq) (hsub hu) eq)
      rw [← mul_assoc, ← zpow_add₀ hne', add_neg_cancel, zpow_zero, one_mul]
    · rw [hzero j, neg_zero, zpow_zero, one_mul, one_mul]
  have hnear : ∀ᶠ q in 𝓝 p, ∀ j, column f q j = (c q - x) ^ (-d K j p) * h j (c q) := by
    apply eventually_all.mpr
    intro j
    filter_upwards [((c.continuousAt (mem_chart_source ℂ p)).tendsto.eventually (hφ j)),
      hU.eventually_mem hu] with q hq hq'
    rw [c.left_inv (hsub hq')] at hq
    exact hq
  refine ⟨v, ?_, ?_, ?_⟩
  · intro b l hb hl
    unfold v
    rw [Matrix.mulVec_mulVec, B.T.trans_comp a b l _ ha hb hl]
  · intro K' p' hval hreg b hb
    have heq : K' = K := by
      have hi : (p'.val : ConnectedComponents Γ.N) = K' := p'.property
      rw [hval] at hi
      exact hi.symm.trans p.property
    subst K'
    have heq' : p' = p := Subtype.ext hval
    subst p'
    exact (ht' b p hu hb hreg hnear.self_of_nhds).symm
  · intro b hb
    let y := B.S.chart b p.val
    let t := fun w => chartAt ℂ p.val ((B.S.chart b).symm w)
    have hty : t y = x := by unfold t y; rw [(B.S.chart b).left_inv hb]; rfl
    let u := fun w => B.T.trans a b ((B.S.chart b).symm w) *ᵥ
      e (inPiece B p b w) (H (t w))
    have htc : ContDiffAt ℝ 1 t y := chart_out hB p.val b hb
    have htr : ContDiffAt ℝ 1
        (fun w => fun i j => B.T.trans a b ((B.S.chart b).symm w) i j) y := by
      have hy : y ∈ B.S.overlap b a := ⟨(B.S.chart b).map_source hb, by
        change (B.S.chart b).symm (B.S.chart b p.val) ∈ (B.S.chart a).source
        rw [(B.S.chart b).left_inv hb]; exact ha⟩
      have h₁ := (B.smoothAtlas 1 b a).contDiffAt ((B.hasOpenOverlaps b a).mem_nhds hy)
      have h₂ := (B.smoothT 1 a b).contDiffAt ((B.hasOpenOverlaps a b).mem_nhds
        (extChange_back B b a hy).2.1)
      apply (h₂.comp _ h₁).congr_of_eventuallyEq
      filter_upwards [(B.hasOpenOverlaps b a).eventually_mem hy] with w hw
      have hwa : (B.S.chart b).symm w ∈ (B.S.chart a).source := hw.2
      simp only [Function.comp_def, ChartSystem.change, (B.S.chart a).left_inv hwa]
    have hE : ContDiffAt ℝ 1 (fun w => ((e (inPiece B p b w)).toContinuousLinearEquiv :
        (Fin n → ℂ) →L[ℝ] (ι → ℝ))) y := by
      apply smooth_family
      intro v
      exact (show ContDiffAt ℝ 1 (fun z => e (c.symm z) v) (t y) by
        rw [hty]; exact smooth_e hU hu he v).comp _ htc
    have hH : ContDiffAt ℝ 1 H (t y) := by
      rw [hty]
      exact contDiffAt_pi.mpr fun j => ((hh j).contDiffAt).restrict_scalars ℝ
    have hsm := hE.clm_apply (hH.comp _ htc)
    refine ⟨u, ?_, ?_, ?_⟩
    · apply contDiffAt_pi.mpr
      intro i
      change ContDiffAt ℝ 1 (fun w => ∑ j, B.T.trans a b ((B.S.chart b).symm w) i j *
        e (inPiece B p b w) (H (t w)) j) y
      exact ContDiffAt.sum fun j _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp htr i) j).mul (contDiffAt_pi.mp hsm j)
    · have hf : inPiece B p b y = p := by
        change c.symm (t y) = p
        rw [hty]; exact c.left_inv (mem_chart_source ℂ p)
      change u y = v b
      unfold u v
      rw [hf, hty, show (B.S.chart b).symm y = p.val from (B.S.chart b).left_inv hb]
    · obtain ⟨hl,hv⟩ := inPiece_limit hB p b hb
      have hct : t y ∈ c.target := by rw [hty]; exact mem_chart_target ℂ p
      filter_upwards [hl.eventually hnear, hl.eventually (hU.eventually_mem hu), hv,
        (B.S.isOpen_target b).eventually_mem ((B.S.chart b).map_source hb),
        htc.continuousAt.tendsto.eventually (c.open_target.eventually_mem hct)]
        with w hw hu' hw' hb' hwc
      let q := inPiece B p b w
      by_cases hqp : q = p
      · exact .inl (((B.S.chart b).right_inv hb').symm.trans
          (congrArg (B.S.chart b) (hw'.symm.trans (congrArg Subtype.val hqp))))
      · have hr : Regular d q := hd q hu' hqp
        have hqb : q.val ∈ (B.S.chart b).source := hw'.symm ▸ (B.S.chart b).map_target hb'
        refine .inr ⟨K, q, hw', hr, ?_⟩
        rw [ht' b q hu' hqb hr hw]
        change B.T.trans a b ((B.S.chart b).symm w) *ᵥ e q (H (t w)) = _
        rw [show q.val = _ from hw', show c q = t w from c.right_inv hwc]

theorem assemble (hB : HolomorphicCharts Γ B) (hs : SplitFrames Γ B d τ)
    (f : Functions d) :
    ∃ r : SectionFamily A ι, (∀ a, ContDiffOn ℝ 1 (r a) (B.S.chart a).target) ∧
      IsCompatibleFamily B.S B.T r ∧ Matches B τ r f := by
  choose v hv using fun x : Γ.N =>
    admissible_exists hB hs f (K := (x : ConnectedComponents Γ.N)) ⟨x,rfl⟩
  let r : SectionFamily A ι := fun a y => v ((B.S.chart a).symm y) a
  refine ⟨r, ?_, ?_, ?_⟩
  · intro b y hy
    let x := (B.S.chart b).symm y
    have hx : x ∈ (B.S.chart b).source := (B.S.chart b).map_target hy
    obtain ⟨u,hu,hu',he⟩ := (hv x).2.2 b hx
    have heq : B.S.chart b x = y := (B.S.chart b).right_inv hy
    rw [heq] at hu hu' he
    apply ContDiffAt.contDiffWithinAt
    apply hu.congr_of_eventuallyEq
    filter_upwards [he, (B.S.isOpen_target b).eventually_mem hy] with w hw hwb
    rcases hw with rfl | ⟨K,q,hq,hr,hw'⟩
    · exact hu'.symm
    · rw [hw', hq]
      exact (hv _).2.1 K q hq hr b ((B.S.chart b).map_target hwb)
  · intro a b
    filter_upwards [ae_restrict_mem (B.hasOpenOverlaps a b).measurableSet] with y hy
    have hb : (B.S.chart a).symm y ∈ (B.S.chart b).source := hy.2
    change v ((B.S.chart b).symm (B.S.chart b ((B.S.chart a).symm y))) b =
      B.T.trans a b ((B.S.chart a).symm y) *ᵥ v ((B.S.chart a).symm y) a
    rw [(B.S.chart b).left_inv hb]
    exact (hv _).1 a b ((B.S.chart a).map_target hy.1) hb
  · intro K p hp a ha
    unfold r
    rw [(B.S.chart a).left_inv ha]
    exact (hv p.val).2.1 K p rfl hp a ha

theorem backward (hB : HolomorphicCharts Γ B) (hs : SplitFrames Γ B d τ)
    (hk : Kills B d τ) (f : Functions d) :
    ∃ r, Solution B r ∧ Matches B τ r f := by
  obtain ⟨r,hr,hc,hm⟩ := assemble hB hs f
  refine ⟨r, ⟨hr,hc,?_⟩,hm⟩
  intro b
  apply regular_dense hB hs b (continuous_image (B := B) b (hr b)) continuousOn_const
  intro K p hp hb
  obtain ⟨a,ha,hcr⟩ := local_cr hB hs hk p hp
  let g := fun y => column f (inPiece B p a y)
  have hz : (B.localOperator a).applySmooth (r a) (B.S.chart a p.val) = 0 := by
    apply (hcr (r a) g ?_ ((hr a).contDiffAt ((B.S.isOpen_target a).mem_nhds
      ((B.S.chart a).map_source ha)))).mpr
    · apply differentiableAt_pi.mpr
      intro j
      obtain ⟨h, hh, he⟩ := column_germ f p j
      simp only [hp j, neg_zero, zpow_zero, one_mul] at he
      let y := zz (B.S.chart a p.val)
      let ψ := fun z => chartAt ℂ p.val ((B.S.chart a).symm (xy z))
      have hψ : DifferentiableAt ℂ ψ y := (hol_out hB p.val a ha).differentiableAt le_top
      have heq : ψ y = chartAt ℂ p p := by
        unfold ψ y
        rw [xy_zz, (B.S.chart a).left_inv ha]
        rfl
      have ht : Tendsto ψ (𝓝 y) (𝓝 (chartAt ℂ p p)) := by
        rw [← heq]; exact hψ.continuousAt.tendsto
      apply ((show DifferentiableAt ℂ h (ψ y) by rw [heq]; exact hh.differentiableAt).comp
        y hψ).congr_of_eventuallyEq
      exact ht.eventually he
    · obtain ⟨ht,he⟩ := inPiece_limit hB p a ha
      filter_upwards [ht.eventually (regular_nhds hs p hp), he,
        (B.S.isOpen_target a).eventually_mem ((B.S.chart a).map_source ha)] with y hy hy' hy''
      have ha' : (inPiece B p a y).val ∈ (B.S.chart a).source := by
        rw [hy']; exact (B.S.chart a).map_target hy''
      have h := hm K _ hy a ha'
      rw [hy', (B.S.chart a).right_inv hy''] at h
      exact h
  have ho : B.S.chart a p.val ∈ B.S.overlap a b := ⟨(B.S.chart a).map_source ha, by
    change (B.S.chart a).symm (B.S.chart a p.val) ∈ (B.S.chart b).source
    rw [(B.S.chart a).left_inv ha]; exact hb⟩
  have he := localOperator_transform_of_compatible B r hc hr a b ho
  rw [hz, Matrix.mulVec_zero, ChartSystem.change, (B.S.chart a).left_inv ha] at he
  exact he

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison
