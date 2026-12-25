import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.ProductCharts.Basic

/-!
# Product charts at smooth points of a nodal fibre, adapted to the marked sections

Deligne–Mumford 1969 §1, Lemmas 1.3 and 1.4; Kodaira–Spencer, *A theorem of completeness for
complex analytic fibre spaces*, Acta Math. 100 (1958).

At any point `x` of the smooth locus of a fibre (that is, `x ∉ nodes`), the projection is a
holomorphic submersion.  The holomorphic inverse function theorem applied to
`w ↦ (ℓ w - c (g w), g w)`, where `g` is the projection read in charts, `ℓ` a linear form which
is nonzero on the vertical line and `c` either constant or `ℓ` of the marked section through `x`,
gives a holomorphic product chart adapted to the marked sections.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

variable {g n : ℕ}

/-- For a complex differentiable map the real derivative and the complex derivative agree. -/
theorem mfderiv_real_apply' {E E' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace M'] [ChartedSpace E' M'] {f : M → M'} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) (v : E) :
    (show E' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x v := by
  have h1 := h.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x
      ((show E →L[ℂ] E' from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x).restrictScalars ℝ) := by
    refine ⟨h1.1, ?_⟩
    have h3 := h1.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h3 ⊢
    exact h3.restrictScalars ℝ
  rw [h2.mfderiv]
  rfl

/-- A point of the fibre over `b` is in the smooth locus iff the corresponding point of the
central curve is not a node. -/
theorem mem_smoothLocus_iff_not_mem_nodes (F : CurveFamilyData g n) (b : F.B)
    (x : (F.obj b).val.curve.C) :
    (F.realise b x).val ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
      x ∉ (F.obj b).val.curve.nodes := by
  constructor
  · intro hs hnode
    obtain ⟨a, a', hne, ha, ha'⟩ := hnode
    have hs' : ((F.geom.norm b).ν (F.norm b a)).val ∈
        F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
      have d1 := congrArg Subtype.val (F.descent b a)
      rw [← d1, ha]
      exact hs
    have h1 : (F.geom.norm b).ν (F.norm b a) = (F.geom.norm b).ν (F.norm b a') := by
      apply Subtype.ext
      have d1 := congrArg Subtype.val (F.descent b a)
      have d2 := congrArg Subtype.val (F.descent b a')
      rw [← d1, ← d2, ha, ha']
    exact hne ((F.norm b).injective
      ((F.geom.norm b).unique_lift _ _ hs' h1))
  · intro hx
    by_contra hns
    obtain ⟨z, w, hzw, hiff⟩ := (F.geom.norm b).two_lifts ⟨(F.realise b x).val,
      (F.realise b x).2⟩ hns
    have hz : (F.geom.norm b).ν z = ⟨(F.realise b x).val, (F.realise b x).2⟩ :=
      (hiff z).2 (Or.inl rfl)
    have hw : (F.geom.norm b).ν w = ⟨(F.realise b x).val, (F.realise b x).2⟩ :=
      (hiff w).2 (Or.inr rfl)
    let a := (F.norm b).symm z
    let a' := (F.norm b).symm w
    have hane : a ≠ a' := fun h => hzw ((F.norm b).symm.injective h)
    have ha : (F.obj b).val.curve.ν a = x := by
      apply (F.realise b).injective
      apply Subtype.ext
      rw [F.descent b a]
      have h1 : F.norm b a = z := (F.norm b).apply_symm_apply z
      rw [h1, hz]
    have ha' : (F.obj b).val.curve.ν a' = x := by
      apply (F.realise b).injective
      apply Subtype.ext
      rw [F.descent b a']
      have h1 : F.norm b a' = w := (F.norm b).apply_symm_apply w
      rw [h1, hw]
    exact hx ⟨a, a', hane, ha, ha'⟩

/-- Product chart of a curve family at a smooth point of a fibre, adapted to the marked
sections. -/
theorem exists_product_chart_at_smooth :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    ∀ x : F.T, F.F.proj x = b →
    x ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
    ∃ (r : ℝ) (V : Set F.B) (W : Set F.T) (φ : F.T → ℂ) (ψ : ℂ → F.B → F.T),
      0 < r ∧ IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) r ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V,
        ψ z s ∈ W ∧ F.F.proj (ψ z s) = s ∧ φ (ψ z s) = z) ∧
      (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) r ∧ ψ (φ y) (F.F.proj y) = y) ∧
      φ x = 0 ∧
      (∀ i, F.F.mark i b = x → ∀ s ∈ V, ψ 0 s = F.F.mark i s) ∧
      (∀ i, F.F.mark i b ≠ x → ∀ s ∈ V, F.F.mark i s ∉ W) := by
  intro g n _ F b x hx hs
  classical
  letI := F.geom.total_hausdorff
  let ct := chartAt (TotalModel g n) x
  let cb := chartAt (BaseModel g n) b
  have hxct : x ∈ ct.source := mem_chart_source _ x
  have hbcb : b ∈ cb.source := mem_chart_source _ b
  let w₀ := ct x
  let s₀ := cb b
  have hw₀ : w₀ ∈ ct.target := ct.map_source hxct
  have hctw₀ : ct.symm w₀ = x := ct.left_inv hxct
  have hcbs₀ : cb.symm s₀ = b := cb.left_inv hbcb
  let gm : TotalModel g n → BaseModel g n := fun w => cb (F.F.proj (ct.symm w))
  have hgm₀ : gm w₀ = s₀ := by
    show cb (F.F.proj (ct.symm w₀)) = cb b
    rw [hctw₀, hx]
  have hproj : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω F.F.proj x := F.hol x
  have hgm : ContDiffAt ℂ ω gm w₀ := by
    have h := (contMDiffAt_iff.mp hproj).2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, hx] at h
    exact h.contDiffAt univ_mem
  have hsurj : Function.Surjective (fderiv ℂ gm w₀) := by
    have hd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj x :=
      hproj.mdifferentiableAt le_top
    have h := hd.mfderiv
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ, hx] at h
    have hsc : Function.Surjective
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj x) := by
      intro u
      obtain ⟨v, hv⟩ := hs u
      exact ⟨v, by rw [← mfderiv_real_apply' hd v]; exact hv⟩
    rw [h] at hsc
    exact hsc
  obtain ⟨ℓ, hℓ⟩ := exists_equiv_of_surjective (m := 3*g + n - 3) (fderiv ℂ gm w₀) hsurj
  -- the correction: `ℓ` of the marked section through `x`, if there is one
  obtain ⟨c, hcd, hc₀, hcmark⟩ : ∃ c : BaseModel g n → ℂ, ContDiffAt ℂ ω c s₀ ∧ c s₀ = ℓ w₀ ∧
      ∀ i, F.F.mark i b = x → ∀ s, c s = ℓ (ct (F.F.mark i (cb.symm s))) := by
    by_cases h : ∃ i, F.F.mark i b = x
    · obtain ⟨i, hi⟩ := h
      let σ : BaseModel g n → TotalModel g n := fun s => ct (F.F.mark i (cb.symm s))
      have hmark : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω (F.F.mark i) b :=
        F.sections i b
      have hσ : ContDiffAt ℂ ω σ s₀ := by
        have h' := (contMDiffAt_iff.mp hmark).2
        simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
          PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, hi] at h'
        exact h'.contDiffAt univ_mem
      refine ⟨fun s => ℓ (σ s), ℓ.contDiff.contDiffAt.comp s₀ hσ, ?_, ?_⟩
      · show ℓ (ct (F.F.mark i (cb.symm s₀))) = ℓ w₀
        rw [hcbs₀, hi]
      · intro j hj s
        have : j = i := F.F.distinct b (hj.trans hi.symm)
        subst this
        rfl
    · exact ⟨fun _ => ℓ w₀, contDiffAt_const, rfl, fun i hi => (h ⟨i, hi⟩).elim⟩
  let G : TotalModel g n → ℂ × BaseModel g n := fun w => (ℓ w - c (gm w), gm w)
  have hcg : ContDiffAt ℂ ω (fun w => c (gm w)) w₀ := (hgm₀ ▸ hcd).comp w₀ hgm
  have hG : ContDiffAt ℂ ω G w₀ := (ℓ.contDiff.contDiffAt.sub hcg).prod hgm
  obtain ⟨e, he⟩ := hℓ (fderiv ℂ c s₀)
  have h1 : (1 : WithTop ℕ∞) ≤ ω := le_top
  have hGd : HasFDerivAt G (e : TotalModel g n →L[ℂ] ℂ × BaseModel g n) w₀ := by
    rw [he]
    have hgd : HasFDerivAt gm (fderiv ℂ gm w₀) w₀ := (hgm.differentiableAt h1).hasFDerivAt
    have hcd' : HasFDerivAt c (fderiv ℂ c s₀) (gm w₀) := by
      rw [hgm₀]
      exact (hcd.differentiableAt h1).hasFDerivAt
    exact (ℓ.hasFDerivAt.sub (hcd'.comp w₀ hgd)).prod hgd
  obtain ⟨Φ, hwΦ, hΦ, hΦG, hΦsymm⟩ := exists_analytic_chart G w₀ hG e hGd
  -- the chart on the total space
  let Θ : PartialHomeomorph F.T (ℂ × BaseModel g n) := ct.trans Φ
  have hΘ : ∀ y, Θ y = G (ct y) := fun y => hΦ (ct y)
  have hxΘ : x ∈ Θ.source := ⟨hxct, hwΦ⟩
  have hΘx : Θ x = (0, s₀) := by
    rw [hΘ]
    show (ℓ w₀ - c (gm w₀), gm w₀) = (0, s₀)
    rw [hgm₀, hc₀, sub_self]
  -- separate `x` from the other marked points of the central fibre
  have hsep : ∀ i, ∃ A B : Set F.T, IsOpen A ∧ IsOpen B ∧ x ∈ A ∧
      (F.F.mark i b ≠ x → F.F.mark i b ∈ B ∧ Disjoint A B) := by
    intro i
    by_cases h : F.F.mark i b = x
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, mem_univ _, fun h' => (h' h).elim⟩
    · obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation (Ne.symm h)
      exact ⟨A, B, hA, hB, hxA, fun _ => ⟨hyB, hAB⟩⟩
  choose A B hA hB hxA hAB using hsep
  let A₀ : Set F.T := ⋂ i, A i
  have hA₀ : IsOpen A₀ := isOpen_iInter_of_finite hA
  have hxA₀ : x ∈ A₀ := mem_iInter.mpr hxA
  -- the coordinate box
  let ψ : ℂ → F.B → F.T := fun z s => Θ.symm (z, cb s)
  let Ω : Set (ℂ × F.B) := {p | p.2 ∈ cb.source ∧ (p.1, cb p.2) ∈ Θ.target ∧
    ψ p.1 p.2 ∈ A₀ ∧ F.F.proj (ψ p.1 p.2) ∈ cb.source}
  have hpair : ContinuousOn (fun p : ℂ × F.B => (p.1, cb p.2)) (univ ×ˢ cb.source) :=
    continuous_fst.continuousOn.prod
      (cb.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2)
  have hΩ : IsOpen Ω := by
    have h₁ : IsOpen ((univ ×ˢ cb.source : Set (ℂ × F.B)) ∩
        (fun p => (p.1, cb p.2)) ⁻¹' Θ.target) :=
      hpair.isOpen_inter_preimage (isOpen_univ.prod cb.open_source) Θ.open_target
    have hψc : ContinuousOn (fun p : ℂ × F.B => ψ p.1 p.2) ((univ ×ˢ cb.source) ∩
        (fun p => (p.1, cb p.2)) ⁻¹' Θ.target) :=
      Θ.continuousOn_symm.comp (hpair.mono inter_subset_left) fun p hp => hp.2
    have h₂ := hψc.isOpen_inter_preimage h₁ (hA₀.inter
      (cb.open_source.preimage F.F.proj_continuous))
    have : Ω = ((univ ×ˢ cb.source) ∩ (fun p => (p.1, cb p.2)) ⁻¹' Θ.target) ∩
        (fun p : ℂ × F.B => ψ p.1 p.2) ⁻¹' (A₀ ∩ F.F.proj ⁻¹' cb.source) := by
      ext p
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨⟨mem_univ _, h1⟩, h2⟩, h3, h4⟩
      · rintro ⟨⟨⟨_, h1⟩, h2⟩, h3, h4⟩
        exact ⟨h1, h2, h3, h4⟩
    rw [this]
    exact h₂
  have hψx : ψ 0 b = x := by
    show Θ.symm (0, s₀) = x
    rw [← hΘx]
    exact Θ.left_inv hxΘ
  have h0Ω : ((0 : ℂ), b) ∈ Ω := by
    refine ⟨hbcb, ?_, ?_, ?_⟩
    · show (0, s₀) ∈ Θ.target
      rw [← hΘx]
      exact Θ.map_source hxΘ
    · show ψ 0 b ∈ A₀
      rw [hψx]
      exact hxA₀
    · show F.F.proj (ψ 0 b) ∈ cb.source
      rw [hψx, hx]
      exact hbcb
  obtain ⟨U₁, V₁, hU₁, hV₁, h0U, hbV, hUV⟩ := isOpen_prod_iff.mp hΩ 0 b h0Ω
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU₁ 0 h0U
  -- shrink the base so that the marked sections stay where they should
  have hmarkev : ∀ i, ∀ᶠ s in 𝓝 b, (F.F.mark i b = x → F.F.mark i s ∈ Θ.source) ∧
      (F.F.mark i b ≠ x → F.F.mark i s ∈ B i) := by
    intro i
    have hc := (F.F.mark_continuous i).continuousAt (x := b)
    by_cases h : F.F.mark i b = x
    · have := hc.preimage_mem_nhds (Θ.open_source.mem_nhds (by rw [h]; exact hxΘ))
      exact Filter.mem_of_superset this fun s hs => ⟨fun _ => hs, fun h' => (h' h).elim⟩
    · have := hc.preimage_mem_nhds ((hB i).mem_nhds (hAB i h).1)
      exact Filter.mem_of_superset this fun s hs => ⟨fun h' => (h h').elim, fun _ => hs⟩
  obtain ⟨V₂, hV₂, hV₂o, hbV₂⟩ := eventually_nhds_iff.mp (eventually_all.mpr hmarkev)
  let V := V₁ ∩ V₂
  have hVo : IsOpen V := hV₁.inter hV₂o
  have hbV' : b ∈ V := ⟨hbV, hbV₂⟩
  have hbox : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V, (z, s) ∈ Ω :=
    fun z hz s hs => hUV ⟨hrU hz, hs.1⟩
  have hVcb : V ⊆ cb.source := fun s hs => (hbox 0 (Metric.mem_ball_self hr) s hs).1
  let φ : F.T → ℂ := fun y => (Θ y).1
  let W : Set F.T := (Θ.source ∩ A₀ ∩ F.F.proj ⁻¹' (V ∩ cb.source)) ∩
    Θ ⁻¹' (Metric.ball (0 : ℂ) r ×ˢ univ)
  have hWo : IsOpen W := by
    have h₁ : IsOpen (Θ.source ∩ A₀ ∩ F.F.proj ⁻¹' (V ∩ cb.source)) :=
      (Θ.open_source.inter hA₀).inter ((hVo.inter cb.open_source).preimage F.F.proj_continuous)
    exact (Θ.continuousOn.mono fun y hy => hy.1.1).isOpen_inter_preimage h₁
      (Metric.isOpen_ball.prod isOpen_univ)
  -- the second coordinate of the chart is the projection
  have hsnd : ∀ y ∈ Θ.source, F.F.proj y ∈ cb.source → (Θ y).2 = cb (F.F.proj y) := by
    intro y hy _
    rw [hΘ]
    show cb (F.F.proj (ct.symm (ct y))) = cb (F.F.proj y)
    rw [ct.left_inv hy.1]
  have hinbox : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V,
      ψ z s ∈ W ∧ F.F.proj (ψ z s) = s ∧ φ (ψ z s) = z := by
    intro z hz s hs
    obtain ⟨hs1, ht, hA0, hp⟩ := hbox z hz s hs
    have hsrc : ψ z s ∈ Θ.source := Θ.map_target ht
    have hval : Θ (ψ z s) = (z, cb s) := Θ.right_inv ht
    have hps : F.F.proj (ψ z s) = s := by
      refine cb.injOn hp hs1 ?_
      rw [← hsnd _ hsrc hp, hval]
    refine ⟨⟨⟨⟨hsrc, hA0⟩, ?_⟩, ?_⟩, hps, ?_⟩
    · show F.F.proj (ψ z s) ∈ V ∩ cb.source
      rw [hps]
      exact ⟨hs, hs1⟩
    · show Θ (ψ z s) ∈ Metric.ball (0 : ℂ) r ×ˢ univ
      rw [hval]
      exact ⟨hz, mem_univ _⟩
    · show (Θ (ψ z s)).1 = z
      rw [hval]
  have hxW : x ∈ W := by
    have h := (hinbox 0 (Metric.mem_ball_self hr) b hbV').1
    rwa [hψx] at h
  refine ⟨r, V, W, φ, ψ, hr, hVo, hbV', hWo, hxW, fun y hy => hy.1.2.1, ?_, ?_, hinbox, ?_, ?_,
    ?_, ?_⟩
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hyΘ : y ∈ Θ.source := hy.1.1.1
    have hct : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω ct y :=
      contMDiffOn_chart.contMDiffAt (ct.open_source.mem_nhds hyΘ.1)
    have hfst : ContDiffAt ℂ ω (fun w => (G w).1) (ct y) :=
      (hΦG _ hyΘ.2).fst
    refine (hfst.contMDiffAt.comp y hct).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y' => ?_)
    show (Θ y').1 = (G (ct y')).1
    rw [hΘ]
  · intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨z, s⟩ := p
    obtain ⟨hz, hs⟩ := hp
    obtain ⟨hs1, ht, _, _⟩ := hbox z hz s hs
    have hpairm : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n))
        𝓘(ℂ, ℂ × BaseModel g n) ω (fun q : ℂ × F.B => (q.1, cb q.2)) (z, s) := by
      have hcb : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb s :=
        contMDiffOn_chart.contMDiffAt (cb.open_source.mem_nhds hs1)
      exact contMDiffAt_fst.prod_mk_space (hcb.comp (z, s) contMDiffAt_snd)
    have hΦs : ContDiffAt ℂ ω Φ.symm (z, cb s) := hΦsymm _ ht.1
    have hct : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω ct.symm
        (Φ.symm (z, cb s)) :=
      contMDiffOn_chart_symm.contMDiffAt (ct.open_target.mem_nhds ht.2)
    have hΦm : ContMDiffAt 𝓘(ℂ, ℂ × BaseModel g n) 𝓘(ℂ, TotalModel g n) ω Φ.symm (z, cb s) :=
      hΦs.contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun q : ℂ × F.B => Φ.symm (q.1, cb q.2)) (z, s) :=
      ContMDiffAt.comp (I' := 𝓘(ℂ, ℂ × BaseModel g n)) (g := Φ.symm)
        (f := fun q : ℂ × F.B => (q.1, cb q.2)) (z, s) hΦm hpairm
    exact ContMDiffAt.comp (I' := 𝓘(ℂ, TotalModel g n)) (g := ct.symm)
      (f := fun q : ℂ × F.B => Φ.symm (q.1, cb q.2)) (z, s) hct h2
  · intro y hy
    have hyΘ : y ∈ Θ.source := hy.1.1.1
    refine ⟨hy.2.1, ?_⟩
    show Θ.symm ((Θ y).1, cb (F.F.proj y)) = y
    rw [← hsnd y hyΘ hy.1.2.2]
    exact Θ.left_inv hyΘ
  · show (Θ x).1 = 0
    rw [hΘx]
  · intro i hi s hs
    have hsrc : F.F.mark i s ∈ Θ.source := (hV₂ s hs.2 i).1 hi
    have hps : F.F.proj (F.F.mark i s) = s := F.F.mark_section i s
    have hval : Θ (F.F.mark i s) = (0, cb s) := by
      rw [hΘ]
      have hg : gm (ct (F.F.mark i s)) = cb s := by
        show cb (F.F.proj (ct.symm (ct (F.F.mark i s)))) = cb s
        rw [ct.left_inv hsrc.1, hps]
      show (ℓ (ct (F.F.mark i s)) - c (gm (ct (F.F.mark i s))), gm (ct (F.F.mark i s))) = (0, cb s)
      rw [hg, hcmark i hi, cb.left_inv (hVcb hs), sub_self]
    show Θ.symm (0, cb s) = F.F.mark i s
    rw [← hval]
    exact Θ.left_inv hsrc
  · intro i hi s hs hW
    have h1 : F.F.mark i s ∈ A i := mem_iInter.mp hW.1.1.2 i
    have h2 : F.F.mark i s ∈ B i := (hV₂ s hs.2 i).2 hi
    exact (hAB i hi).2.le_bot ⟨h1, h2⟩


end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

end
