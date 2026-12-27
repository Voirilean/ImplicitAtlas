import Batteries.Tactic.OpenPrivate
import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.ProductCharts.Basic

/-!
# Local holomorphic discs in a universal curve patch

Near a curve without automorphisms, a curve patch is an actual universal family.  At a
point of the normalization away from the branches of the nodes the family has a holomorphic
product chart, hence a family of holomorphic discs depending continuously on the base.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
  (exists_equiv_of_surjective exists_analytic_chart)

variable {g m : ℕ} (P : CurvePatch g m)

/-- The point of the total space lying under a point of the normalization of a fibre. -/
def pt (b : P.B) (w : (P.obj b).val.curve.N) : P.T :=
  (P.realise b ((P.obj b).val.curve.ν w)).val

theorem proj_pt (b : P.B) (w : (P.obj b).val.curve.N) : P.F.proj (pt P b w) = b :=
  (P.realise b _).2

theorem pt_eq_norm (b : P.B) (w : (P.obj b).val.curve.N) :
    pt P b w = ((P.geom.norm b).ν (P.norm b w)).val := by
  unfold pt
  rw [P.descent]

theorem total_realise (b : P.B) (x : (P.obj b).val.curve.C) :
    P.total (P.realise b x).val = intoUniversal (P.obj b) x := by
  have key : ∀ (c : P.B) (h : P.F.proj (P.realise b x).val = c),
      P.total (P.realise b x).val =
        intoUniversal (P.obj c) ((P.realise c).symm ⟨(P.realise b x).val, h⟩) := by
    intro c h
    subst h
    rfl
  have h : P.F.proj (P.realise b x).val = b := (P.realise b x).2
  rw [key b h]
  congr 1
  rw [show (⟨(P.realise b x).val, h⟩ : P.F.fibre b) = P.realise b x from Subtype.ext rfl,
    Homeomorph.symm_apply_apply]

theorem total_pt (b : P.B) (w : (P.obj b).val.curve.N) :
    P.total (pt P b w) = intoUniversal (P.obj b) ((P.obj b).val.curve.ν w) :=
  total_realise P b _

/-- The automorphism given by a marked isomorphism of a curve with itself. -/
def autOfIso {A : MarkedCurve g m} (τ : MarkedCurve.Iso A A) :
    automorphismGroup (markedRelation g m) A :=
  ⟨τ.hom, (iso_mem_iff).2 ⟨τ, rfl⟩, τ.hom_mark⟩

/-- Near a base point whose curve has no automorphisms the finite group acts freely. -/
theorem exists_rigid_nhds (b0 : P.B)
    (hr : Subsingleton (automorphismGroup (markedRelation g m) (P.obj b0).val)) :
    ∃ V0 : Set P.B, IsOpen V0 ∧ b0 ∈ V0 ∧ ∀ b ∈ V0, ∀ γ : P.G, γ • b ∈ V0 → γ = 1 := by
  classical
  letI := P.geom.base_hausdorff
  have fix : ∀ c, c = b0 → ∀ τ : MarkedCurve.Iso (P.obj b0).val (P.obj c).val, ∀ x,
      (P.realise c (τ.hom x)).val = (P.realise b0 x).val := by
    intro c hc
    subst hc
    intro τ x
    have hσ : autOfIso τ = 1 := hr.elim _ _
    have : τ.hom x = x := congrArg
      (fun σ : automorphismGroup (markedRelation g m) (P.obj c).val => σ.1 x) hσ
    rw [this]
  have stab : ∀ γ : P.G, γ • b0 = b0 → γ = 1 := by
    intro γ hγ
    obtain ⟨γ₀, -, huniq⟩ := P.full b0 b0 (MarkedCurve.Iso.refl _)
    have h1 : γ = γ₀ := by
      refine huniq γ ⟨hγ, fun x => ?_⟩
      rw [P.transport γ b0 x, fix _ hγ (P.lift γ b0) x]
      rfl
    have h2 : (1 : P.G) = γ₀ := by
      refine huniq 1 ⟨one_smul _ _, fun x => ?_⟩
      rw [one_smul]
      rfl
    rw [h1, h2]
  have sep : ∀ γ : P.G, ∃ V : Set P.B, IsOpen V ∧ b0 ∈ V ∧
      (γ ≠ 1 → ∀ b ∈ V, γ • b ∉ V) := by
    intro γ
    by_cases h : γ = 1
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h' => (h' h).elim⟩
    obtain ⟨U, W, hU, hW, hbU, hγW, hUW⟩ := t2_separation (show b0 ≠ γ • b0 from
      fun e => h (stab γ e.symm))
    refine ⟨U ∩ (fun b => γ • b) ⁻¹' W, hU.inter (hW.preimage (P.actB γ).continuous),
      ⟨hbU, hγW⟩, fun _ b hb hγb => ?_⟩
    exact hUW.le_bot ⟨hγb.1, hb.2⟩
  choose V hVo hVb hV using sep
  letI := Fintype.ofFinite P.G
  refine ⟨⋂ γ, V γ, isOpen_iInter_of_finite hVo, mem_iInter.2 hVb, fun b hb γ hγb => ?_⟩
  by_contra h
  exact hV γ h b (mem_iInter.1 hb γ) (mem_iInter.1 hγb γ)

/-- Surjectivity of the real derivative of the projection implies that of the complex one. -/
theorem surjective_complex_mfderiv (x : P.T)
    (hx : x ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m)) :
    Function.Surjective (mfderiv 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, BaseModel g m) P.F.proj x) := by
  have hd : MDifferentiableAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, BaseModel g m) P.F.proj x :=
    (P.hol x).mdifferentiableAt le_top
  have h1 := hd.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj x
      ((show TotalModel g m →L[ℂ] BaseModel g m from
        mfderiv 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, BaseModel g m) P.F.proj x).restrictScalars ℝ) := by
    refine ⟨h1.1, ?_⟩
    have h := h1.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h ⊢
    exact h.restrictScalars ℝ
  have hr : Function.Surjective
      (mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj x) := hx
  rw [h2.mfderiv] at hr
  exact hr

/-- A product chart at a point of the total space where the projection is submersive. -/
theorem exists_total_chart (x : P.T)
    (hx : x ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m))
    (V0 : Set P.B) (hV0 : IsOpen V0) (hxV0 : P.F.proj x ∈ V0) :
    ∃ (r : ℝ) (V : Set P.B) (W : Set P.T) (φ : P.T → ℂ) (ψ : ℂ → P.B → P.T),
      0 < r ∧ IsOpen V ∧ V ⊆ V0 ∧ P.F.proj x ∈ V ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ P.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, ℂ) ω φ W ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g m)) 𝓘(ℂ, TotalModel g m) ω
        (fun p : ℂ × P.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) r ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V,
        ψ z s ∈ W ∧ P.F.proj (ψ z s) = s ∧ φ (ψ z s) = z) ∧
      (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) r ∧ ψ (φ y) (P.F.proj y) = y) ∧
      φ x = 0 := by
  classical
  letI := P.geom.total_hausdorff
  set b := P.F.proj x with hb
  let ct := chartAt (TotalModel g m) x
  let cb := chartAt (BaseModel g m) b
  have hxct : x ∈ ct.source := mem_chart_source _ x
  have hbcb : b ∈ cb.source := mem_chart_source _ b
  let w₀ := ct x
  let s₀ := cb b
  have hw₀ : w₀ ∈ ct.target := ct.map_source hxct
  have hctw₀ : ct.symm w₀ = x := ct.left_inv hxct
  let gm : TotalModel g m → BaseModel g m := fun w => cb (P.F.proj (ct.symm w))
  have hgm₀ : gm w₀ = s₀ := by
    show cb (P.F.proj (ct.symm w₀)) = cb b
    rw [hctw₀]
  have hproj : ContMDiffAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, BaseModel g m) ω P.F.proj x := P.hol x
  have hgm : ContDiffAt ℂ ω gm w₀ := by
    have h := (contMDiffAt_iff.mp hproj).2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id] at h
    exact h.contDiffAt univ_mem
  have hsurj : Function.Surjective (fderiv ℂ gm w₀) := by
    have hd : MDifferentiableAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, BaseModel g m) P.F.proj x :=
      hproj.mdifferentiableAt le_top
    have h := hd.mfderiv
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ] at h
    have hs := surjective_complex_mfderiv P x hx
    rw [h] at hs
    exact hs
  obtain ⟨ℓ, hℓ⟩ := exists_equiv_of_surjective (m := 3*g + m - 3) (fderiv ℂ gm w₀) hsurj
  let G : TotalModel g m → ℂ × BaseModel g m := fun w => (ℓ w - ℓ w₀, gm w)
  have hG : ContDiffAt ℂ ω G w₀ := (ℓ.contDiff.contDiffAt.sub contDiffAt_const).prod hgm
  obtain ⟨e, he⟩ := hℓ 0
  have h1 : (1 : WithTop ℕ∞) ≤ ω := le_top
  have hGd : HasFDerivAt G (e : TotalModel g m →L[ℂ] ℂ × BaseModel g m) w₀ := by
    rw [he]
    have hgd : HasFDerivAt gm (fderiv ℂ gm w₀) w₀ := (hgm.differentiableAt h1).hasFDerivAt
    have := (ℓ.hasFDerivAt.sub_const (ℓ w₀) (x := w₀)).prod hgd
    simpa only [ContinuousLinearMap.zero_comp, sub_zero] using this
  obtain ⟨Φ, hwΦ, hΦ, hΦG, hΦsymm⟩ := exists_analytic_chart G w₀ hG e hGd
  let Θ : PartialHomeomorph P.T (ℂ × BaseModel g m) := ct.trans Φ
  have hΘ : ∀ y, Θ y = G (ct y) := fun y => hΦ (ct y)
  have hxΘ : x ∈ Θ.source := ⟨hxct, hwΦ⟩
  have hΘx : Θ x = (0, s₀) := by
    rw [hΘ]
    show (ℓ w₀ - ℓ w₀, gm w₀) = (0, s₀)
    rw [hgm₀, sub_self]
  let ψ : ℂ → P.B → P.T := fun z s => Θ.symm (z, cb s)
  let Ω : Set (ℂ × P.B) := {p | p.2 ∈ cb.source ∩ V0 ∧ (p.1, cb p.2) ∈ Θ.target ∧
    P.F.proj (ψ p.1 p.2) ∈ cb.source}
  have hpair : ContinuousOn (fun p : ℂ × P.B => (p.1, cb p.2)) (univ ×ˢ cb.source) :=
    continuous_fst.continuousOn.prod
      (cb.continuousOn.comp continuous_snd.continuousOn fun p hp => hp.2)
  have hΩ : IsOpen Ω := by
    have h₁ : IsOpen ((univ ×ˢ cb.source : Set (ℂ × P.B)) ∩
        (fun p => (p.1, cb p.2)) ⁻¹' Θ.target) :=
      hpair.isOpen_inter_preimage (isOpen_univ.prod cb.open_source) Θ.open_target
    have hψc : ContinuousOn (fun p : ℂ × P.B => ψ p.1 p.2) ((univ ×ˢ cb.source) ∩
        (fun p => (p.1, cb p.2)) ⁻¹' Θ.target) :=
      Θ.continuousOn_symm.comp (hpair.mono inter_subset_left) fun p hp => hp.2
    have h₂ := hψc.isOpen_inter_preimage h₁ (cb.open_source.preimage P.F.proj_continuous)
    have : Ω = (((univ ×ˢ cb.source) ∩ (fun p => (p.1, cb p.2)) ⁻¹' Θ.target) ∩
        (fun p : ℂ × P.B => ψ p.1 p.2) ⁻¹' (P.F.proj ⁻¹' cb.source)) ∩ (univ ×ˢ V0) := by
      ext p
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨⟨⟨mem_univ _, h1.1⟩, h2⟩, h3⟩, mem_univ _, h1.2⟩
      · rintro ⟨⟨⟨⟨_, h1⟩, h2⟩, h3⟩, _, h4⟩
        exact ⟨⟨h1, h4⟩, h2, h3⟩
    rw [this]
    exact h₂.inter (isOpen_univ.prod hV0)
  have hψx : ψ 0 b = x := by
    show Θ.symm (0, s₀) = x
    rw [← hΘx]
    exact Θ.left_inv hxΘ
  have h0Ω : ((0 : ℂ), b) ∈ Ω := by
    refine ⟨⟨hbcb, hxV0⟩, ?_, ?_⟩
    · show (0, s₀) ∈ Θ.target
      rw [← hΘx]
      exact Θ.map_source hxΘ
    · show P.F.proj (ψ 0 b) ∈ cb.source
      rw [hψx]
      exact hbcb
  obtain ⟨U₁, V, hU₁, hVo, h0U, hbV, hUV⟩ := isOpen_prod_iff.mp hΩ 0 b h0Ω
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU₁ 0 h0U
  have hbox : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V, (z, s) ∈ Ω :=
    fun z hz s hs => hUV ⟨hrU hz, hs⟩
  have hVcb : V ⊆ cb.source := fun s hs => (hbox 0 (Metric.mem_ball_self hr) s hs).1.1
  have hVV0 : V ⊆ V0 := fun s hs => (hbox 0 (Metric.mem_ball_self hr) s hs).1.2
  let φ : P.T → ℂ := fun y => (Θ y).1
  let W : Set P.T := (Θ.source ∩ P.F.proj ⁻¹' (V ∩ cb.source)) ∩
    Θ ⁻¹' (Metric.ball (0 : ℂ) r ×ˢ univ)
  have hWo : IsOpen W := by
    have h₁ : IsOpen (Θ.source ∩ P.F.proj ⁻¹' (V ∩ cb.source)) :=
      Θ.open_source.inter ((hVo.inter cb.open_source).preimage P.F.proj_continuous)
    exact (Θ.continuousOn.mono fun y hy => hy.1).isOpen_inter_preimage h₁
      (Metric.isOpen_ball.prod isOpen_univ)
  have hsnd : ∀ y ∈ Θ.source, (Θ y).2 = cb (P.F.proj y) := by
    intro y hy
    rw [hΘ]
    show cb (P.F.proj (ct.symm (ct y))) = cb (P.F.proj y)
    rw [ct.left_inv hy.1]
  have hinbox : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V,
      ψ z s ∈ W ∧ P.F.proj (ψ z s) = s ∧ φ (ψ z s) = z := by
    intro z hz s hs
    obtain ⟨⟨hs1, _⟩, ht, hp⟩ := hbox z hz s hs
    have hsrc : ψ z s ∈ Θ.source := Θ.map_target ht
    have hval : Θ (ψ z s) = (z, cb s) := Θ.right_inv ht
    have hps : P.F.proj (ψ z s) = s := by
      refine cb.injOn hp hs1 ?_
      rw [← hsnd _ hsrc, hval]
    refine ⟨⟨⟨hsrc, ?_⟩, ?_⟩, hps, ?_⟩
    · show P.F.proj (ψ z s) ∈ V ∩ cb.source
      rw [hps]
      exact ⟨hs, hs1⟩
    · show Θ (ψ z s) ∈ Metric.ball (0 : ℂ) r ×ˢ univ
      rw [hval]
      exact ⟨hz, mem_univ _⟩
    · show (Θ (ψ z s)).1 = z
      rw [hval]
  have hxW : x ∈ W := by
    have h := (hinbox 0 (Metric.mem_ball_self hr) b hbV).1
    rwa [hψx] at h
  refine ⟨r, V, W, φ, ψ, hr, hVo, hVV0, hbV, hWo, hxW, fun y hy => hy.1.2.1, ?_, ?_, hinbox,
    ?_, ?_⟩
  · intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hyΘ : y ∈ Θ.source := hy.1.1
    have hct : ContMDiffAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, TotalModel g m) ω ct y :=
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
    obtain ⟨⟨hs1, _⟩, ht, _⟩ := hbox z hz s hs
    have hpairm : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g m))
        𝓘(ℂ, ℂ × BaseModel g m) ω (fun q : ℂ × P.B => (q.1, cb q.2)) (z, s) := by
      have hcb : ContMDiffAt 𝓘(ℂ, BaseModel g m) 𝓘(ℂ, BaseModel g m) ω cb s :=
        contMDiffOn_chart.contMDiffAt (cb.open_source.mem_nhds hs1)
      exact contMDiffAt_fst.prod_mk_space (hcb.comp (z, s) contMDiffAt_snd)
    have hΦs : ContDiffAt ℂ ω Φ.symm (z, cb s) := hΦsymm _ ht.1
    have hct : ContMDiffAt 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, TotalModel g m) ω ct.symm
        (Φ.symm (z, cb s)) :=
      contMDiffOn_chart_symm.contMDiffAt (ct.open_target.mem_nhds ht.2)
    have hΦm : ContMDiffAt 𝓘(ℂ, ℂ × BaseModel g m) 𝓘(ℂ, TotalModel g m) ω Φ.symm (z, cb s) :=
      hΦs.contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g m)) 𝓘(ℂ, TotalModel g m) ω
        (fun q : ℂ × P.B => Φ.symm (q.1, cb q.2)) (z, s) :=
      ContMDiffAt.comp (I' := 𝓘(ℂ, ℂ × BaseModel g m)) (g := Φ.symm)
        (f := fun q : ℂ × P.B => (q.1, cb q.2)) (z, s) hΦm hpairm
    exact ContMDiffAt.comp (I' := 𝓘(ℂ, TotalModel g m)) (g := ct.symm)
      (f := fun q : ℂ × P.B => Φ.symm (q.1, cb q.2)) (z, s) hct h2
  · intro y hy
    have hyΘ : y ∈ Θ.source := hy.1.1
    refine ⟨hy.2.1, ?_⟩
    show Θ.symm ((Θ y).1, cb (P.F.proj y)) = y
    rw [← hsnd y hyΘ]
    exact Θ.left_inv hyΘ
  · show (Θ x).1 = 0
    rw [hΘx]

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end
