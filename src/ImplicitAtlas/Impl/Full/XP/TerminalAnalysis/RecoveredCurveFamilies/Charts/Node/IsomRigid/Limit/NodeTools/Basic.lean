import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.DM.Deformation.NodeNormalForm.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.NeckQuotient.Basic

/-!
# Node charts `x y = τ` and near-identity isomorphisms on the neck

Deligne–Mumford 1969, §1; Gupta, arXiv:1311.4933 §2 (plumbing `x y = t`).  An isomorphism of two
nearby fibres which is close to the identity is holomorphic where the fibre is smooth, maps nodes
to nodes, and satisfies multiplicative estimates on the neck `x y = τ` controlled by its size on
the outer part.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit

variable {g n : ℕ}

/-! ## Holomorphy of isomorphisms in a product chart -/

/-- In a product chart at a smooth point, an isomorphism of fibres followed by a holomorphic
function depends holomorphically on the fibre coordinate. -/
theorem differentiableAt_iso (F : CurveFamilyData g n) (a c : F.B)
    (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val)
    (Φ : PartialHomeomorph F.T (BaseModel g n × ℂ))
    (hΦ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω Φ Φ.source)
    (hΦs : ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target)
    (f : F.T → F.T) (hf : ∀ x, f (F.realise a x).val = (F.realise c (e.hom x)).val)
    (s : BaseModel g n) (hfst : ∀ x ∈ Φ.source, F.F.proj x = a → (Φ x).1 = s)
    (w0 : ℂ) (htgt : (s, w0) ∈ Φ.target) (hproj : F.F.proj (Φ.symm (s, w0)) = a)
    (Gf : F.T → ℂ)
    (hG : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Gf (f (Φ.symm (s, w0)))) :
    DifferentiableAt ℂ (fun w => Gf (f (Φ.symm (s, w)))) w0 := by
  haveI := F.geom.total_hausdorff
  set Na : (F.geom.norm a).surface.carrier → F.T := fun z => ((F.geom.norm a).ν z).val with hNa
  set Nc : (F.geom.norm c).surface.carrier → F.T := fun z => ((F.geom.norm c).ν z).val with hNc
  have hNaω : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω Na := F.holNorm a
  have hNcω : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω Nc := F.holNorm c
  set p0 : F.T := Φ.symm (s, w0) with hp0
  have hp0s : p0 ∈ Φ.source := Φ.map_target htgt
  obtain ⟨z0, hz0⟩ := (F.geom.norm a).onto ⟨p0, hproj⟩
  have hNz0 : Na z0 = p0 := congrArg Subtype.val hz0
  have hNprojz : ∀ z, F.F.proj (Na z) = a := fun z => ((F.geom.norm a).ν z).2
  set χ := chartAt ℂ z0 with hχ
  set ψ := chartAt (TotalModel g n) p0 with hψ
  set ζ0 : ℂ := χ z0 with hζ0
  have hχz : χ.symm ζ0 = z0 := χ.left_inv (mem_chart_source _ z0)
  -- the normalization in coordinates
  set κ : ℂ → TotalModel g n := fun ζ => ψ (Na (χ.symm ζ)) with hκ
  have hκω : ContDiffAt ℂ ω κ ζ0 := by
    have h := (contMDiffAt_iff.mp (hNaω z0)).2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, hNz0] at h
    exact h.contDiffAt univ_mem
  have hκR : Function.Injective (fderiv ℝ κ ζ0) := by
    have h := (F.geom.norm a).immersion z0
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) Na z0 :=
      ((F.geom.norm a).smooth z0).mdifferentiableAt (by simp)
    change Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) Na z0) at h
    rw [hd.mfderiv] at h
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ, hNz0] at h
    exact h
  have hκd : DifferentiableAt ℂ κ ζ0 := hκω.differentiableAt le_top
  have hκC : Function.Injective (fderiv ℂ κ ζ0) := by
    rw [hκd.fderiv_restrictScalars ℝ] at hκR
    exact hκR
  -- the chart `Φ` in coordinates
  have hψp : p0 ∈ ψ.source := mem_chart_source _ p0
  have hκ0 : κ ζ0 = ψ p0 := by simp only [hκ, hχz, hNz0]
  set T : TotalModel g n → BaseModel g n × ℂ := fun y => Φ (ψ.symm y) with hT
  set R : BaseModel g n × ℂ → TotalModel g n := fun q => ψ (Φ.symm q) with hR
  have hψψ : ψ.symm (ψ p0) = p0 := ψ.left_inv hψp
  have hTω : ContDiffAt ℂ ω T (ψ p0) := by
    have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω ψ.symm (ψ p0) :=
      contMDiffOn_chart_symm.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hψp))
    have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω Φ
        (ψ.symm (ψ p0)) := by
      rw [hψψ]
      exact hΦ.contMDiffAt (Φ.open_source.mem_nhds hp0s)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (ψ p0) h1)
  have hTT : T (ψ p0) = (s, w0) := by
    simp only [hT, hψψ]
    exact Φ.right_inv htgt
  have hRω : ContDiffAt ℂ ω R (s, w0) := by
    have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm (s, w0) :=
      hΦs.contMDiffAt (Φ.open_target.mem_nhds htgt)
    have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω ψ (Φ.symm (s, w0)) :=
      contMDiffOn_chart.contMDiffAt (ψ.open_source.mem_nhds hψp)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (s, w0) h1)
  have hRT : (R ∘ T) =ᶠ[𝓝 (ψ p0)] id := by
    have h1 : ∀ᶠ y in 𝓝 (ψ p0), y ∈ ψ.target := ψ.open_target.mem_nhds (ψ.map_source hψp)
    have h2 : ∀ᶠ y in 𝓝 (ψ p0), ψ.symm y ∈ Φ.source := by
      refine (ψ.continuousAt_symm (ψ.map_source hψp)).preimage_mem_nhds
        (Φ.open_source.mem_nhds ?_)
      rwa [hψψ]
    filter_upwards [h1, h2] with y hy1 hy2
    show ψ (Φ.symm (Φ (ψ.symm y))) = y
    rw [Φ.left_inv hy2, ψ.right_inv hy1]
  have hTd : DifferentiableAt ℂ T (ψ p0) := hTω.differentiableAt le_top
  have hTinj : Function.Injective (fderiv ℂ T (ψ p0)) := by
    have hRd : DifferentiableAt ℂ R (T (ψ p0)) := by
      rw [hTT]
      exact hRω.differentiableAt le_top
    have h := fderiv_comp (ψ p0) hRd hTd
    rw [hRT.fderiv_eq, fderiv_id] at h
    intro u1 u2 hu
    have h1 := congrArg (fun L : TotalModel g n →L[ℂ] TotalModel g n => L u1) h
    have h2 := congrArg (fun L : TotalModel g n →L[ℂ] TotalModel g n => L u2) h
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, h2, hu]
  -- the composite is `(s, g ζ)`
  set K : ℂ → BaseModel g n × ℂ := fun ζ => Φ (Na (χ.symm ζ)) with hK
  set G : ℂ → ℂ := fun ζ => (K ζ).2 with hGdef
  have hnear : ∀ᶠ ζ in 𝓝 ζ0, Na (χ.symm ζ) ∈ Φ.source ∧ Na (χ.symm ζ) ∈ ψ.source := by
    have hc : ContinuousAt (fun ζ => Na (χ.symm ζ)) ζ0 :=
      hNaω.continuous.continuousAt.comp (χ.continuousAt_symm (χ.map_source (mem_chart_source _ z0)))
    have h0 : Na (χ.symm ζ0) = p0 := by rw [hχz, hNz0]
    refine Filter.Eventually.and (hc.preimage_mem_nhds (Φ.open_source.mem_nhds ?_))
      (hc.preimage_mem_nhds (ψ.open_source.mem_nhds ?_))
    · rw [h0]; exact hp0s
    · rw [h0]; exact hψp
  have hKT : K =ᶠ[𝓝 ζ0] T ∘ κ := by
    filter_upwards [hnear] with ζ hζ
    show Φ (Na (χ.symm ζ)) = Φ (ψ.symm (ψ (Na (χ.symm ζ))))
    rw [ψ.left_inv hζ.2]
  have hKs : K =ᶠ[𝓝 ζ0] fun ζ => (s, G ζ) := by
    filter_upwards [hnear] with ζ hζ
    exact Prod.ext (hfst _ hζ.1 (hNprojz _)) rfl
  have hKω : ContDiffAt ℂ ω K ζ0 := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hKT
    refine ContDiffAt.comp ζ0 ?_ hκω
    rw [hκ0]
    exact hTω
  have hGω : ContDiffAt ℂ ω G ζ0 := hKω.snd
  have hGd : DifferentiableAt ℂ G ζ0 := hGω.differentiableAt le_top
  have hKinj : Function.Injective (fderiv ℂ K ζ0) := by
    have hTd' : DifferentiableAt ℂ T (κ ζ0) := by rw [hκ0]; exact hTd
    rw [hKT.fderiv_eq, fderiv_comp ζ0 hTd' hκd, hκ0]
    exact hTinj.comp hκC
  have hG' : deriv G ζ0 ≠ 0 := by
    intro h0
    have hfG : HasFDerivAt G (0 : ℂ →L[ℂ] ℂ) ζ0 := by
      have h := hGd.hasDerivAt.hasFDerivAt
      rw [h0] at h
      have hz : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (0 : ℂ)) = 0 := by
        ext
        simp
      rwa [hz] at h
    have hfK : HasFDerivAt K (0 : ℂ →L[ℂ] BaseModel g n × ℂ) ζ0 := by
      have h := (hasFDerivAt_const s ζ0 : HasFDerivAt (fun _ : ℂ => s)
        (0 : ℂ →L[ℂ] BaseModel g n) ζ0).prod hfG
      have hz : ContinuousLinearMap.prod (0 : ℂ →L[ℂ] BaseModel g n) (0 : ℂ →L[ℂ] ℂ) = 0 := by
        ext <;> rfl
      rw [hz] at h
      exact h.congr_of_eventuallyEq hKs
    rw [hfK.fderiv] at hKinj
    exact one_ne_zero (hKinj (show (0 : ℂ →L[ℂ] BaseModel g n × ℂ) 1 =
      (0 : ℂ →L[ℂ] BaseModel g n × ℂ) 0 from rfl))
  -- local inverse
  have hstrict : HasStrictDerivAt G (deriv G ζ0) ζ0 := hGω.hasStrictDerivAt le_top
  have hfe := hstrict.hasStrictFDerivAt_equiv hG'
  have hGζ0 : G ζ0 = w0 := by
    show (Φ (Na (χ.symm ζ0))).2 = w0
    rw [hχz, hNz0, Φ.right_inv htgt]
  set zinv := hfe.localInverse G _ ζ0 with hzinv
  have hz1 : zinv w0 = ζ0 := by rw [← hGζ0]; exact hfe.localInverse_apply_image
  have hz2 : DifferentiableAt ℂ zinv w0 := by
    rw [← hGζ0]
    exact hfe.to_localInverse.hasFDerivAt.differentiableAt
  have hz3 : ∀ᶠ w in 𝓝 w0, G (zinv w) = w := by
    rw [← hGζ0]; exact hfe.eventually_right_inverse
  have hz4 : Tendsto zinv (𝓝 w0) (𝓝 ζ0) := by
    have := hz2.continuousAt.tendsto
    rwa [hz1] at this
  -- the isomorphism on the normalizations
  set σ : (F.geom.norm a).surface.carrier → (F.geom.norm c).surface.carrier :=
    fun z => F.norm c (e.lift ((F.norm a).symm z)) with hσ
  have hσω : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ :=
    (F.norm c).contMDiff.comp (e.lift.contMDiff.comp (F.norm a).symm.contMDiff)
  have hfN : ∀ z, f (Na z) = Nc (σ z) := by
    intro z
    have h1 : Na z = (F.realise a ((F.obj a).val.curve.ν ((F.norm a).symm z))).val := by
      rw [F.descent a, Diffeomorph.apply_symm_apply]
    rw [h1, hf, e.hom_ν, F.descent c]
  set H : ℂ → ℂ := fun ζ => Gf (Nc (σ (χ.symm ζ))) with hH
  have hHd : DifferentiableAt ℂ H ζ0 := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm ζ0 :=
      contMDiffOn_chart_symm.contMDiffAt
        (χ.open_target.mem_nhds (χ.map_source (mem_chart_source _ z0)))
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun ζ => Nc (σ (χ.symm ζ))) ζ0 :=
      ((hNcω.comp hσω) (χ.symm ζ0)).comp ζ0 h1
    have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Gf (Nc (σ (χ.symm ζ0))) := by
      rw [hχz, ← hfN, hNz0]
      exact hG
    have h4 := contMDiffAt_iff_contDiffAt.mp (h3.comp ζ0 h2)
    exact h4.differentiableAt le_top
  have hev : (fun w => Gf (f (Φ.symm (s, w)))) =ᶠ[𝓝 w0] H ∘ zinv := by
    filter_upwards [hz3, hz4.eventually hnear] with w hw hw'
    have h1 : Φ (Na (χ.symm (zinv w))) = (s, w) :=
      Prod.ext (hfst _ hw'.1 (hNprojz _)) hw
    have h2 : Na (χ.symm (zinv w)) = Φ.symm (s, w) := by
      rw [← h1, Φ.left_inv hw'.1]
    show Gf (f (Φ.symm (s, w))) = Gf (Nc (σ (χ.symm (zinv w))))
    rw [← h2, hfN]
  have hHz : DifferentiableAt ℂ H (zinv w0) := by rw [hz1]; exact hHd
  exact (hHz.comp w0 hz2).congr_of_eventuallyEq hev

/-! ## Node charts -/

/-- A holomorphic node chart `x y = τ` of the family. -/
structure NodeChart (F : CurveFamilyData g n) where
  m : ℕ
  a : PartialHomeomorph F.T (ℂ × ℂ × (Fin m → ℂ))
  β : PartialHomeomorph F.B (ℂ × (Fin m → ℂ))
  maps : MapsTo F.F.proj a.source β.source
  holo : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) ω a a.source
  holo_symm : ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin m → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target
  holoβ : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin m → ℂ)) ω β β.source
  holoβ_symm : ContMDiffOn 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target
  eq : ∀ y ∈ a.source, β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)

theorem exists_nodeChart (hg : stableRange g n) (F : CurveFamilyData g n) (p : F.T)
    (hp : p ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ∃ N : NodeChart F, p ∈ N.a.source ∧ N.a p = 0 := by
  obtain ⟨m, a, b, hpa, hap, hmaps, ha, has, hb, hbs, hid⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.nodeNormalForm g n hg F p hp
  exact ⟨⟨m, a, b, hmaps, ha, has, hb, hbs, hid⟩, hpa, hap⟩

namespace NodeChart

variable {F : CurveFamilyData g n} (N : NodeChart F)

theorem proj_symm {v : ℂ × ℂ × (Fin N.m → ℂ)} (hv : v ∈ N.a.target) :
    F.F.proj (N.a.symm v) ∈ N.β.source ∧
      N.β (F.F.proj (N.a.symm v)) = (v.1 * v.2.1, v.2.2) := by
  have h := N.a.map_target hv
  refine ⟨N.maps h, ?_⟩
  rw [N.eq _ h, N.a.right_inv hv]

theorem proj_symm_eq {v : ℂ × ℂ × (Fin N.m → ℂ)} (hv : v ∈ N.a.target) {s : F.B}
    (hs : s ∈ N.β.source) (h : N.β s = (v.1 * v.2.1, v.2.2)) : F.F.proj (N.a.symm v) = s := by
  obtain ⟨h1, h2⟩ := N.proj_symm hv
  exact N.β.injOn h1 hs (h2.trans h.symm)

/-- For a complex differentiable map the real derivative is surjective exactly when the complex
one is. -/
private lemma surjective_real_iff {E E' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace M'] [ChartedSpace E' M'] (f : M → M') (x : M)
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) ↔
      Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x) := by
  have hc := h.hasMFDerivAt
  set L : E →L[ℂ] E' := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x with hL
  have hr : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x (L.restrictScalars ℝ) := by
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      Set.range_id] at h2 ⊢
    exact h2.restrictScalars ℝ
  rw [hr.mfderiv]
  rfl

/-- In a node chart the non-smooth points are those with `x = y = 0`. -/
theorem smooth_iff {z : F.T} (hz : z ∈ N.a.source) :
    z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
      ¬((N.a z).1 = 0 ∧ (N.a z).2.1 = 0) := by
  have hza : z ∈ N.a.source := hz
  have hzb : F.F.proj z ∈ N.β.source := N.maps hza
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  letI : IsManifold 𝓘(ℂ, BaseModel g n) ω F.B := F.analyticB
  have hω : (1 : WithTop ℕ∞) ≤ ω := le_top
  have hae : N.a.MDifferentiable 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.m → ℂ)) :=
    ⟨N.holo.mdifferentiableOn hω, N.holo_symm.mdifferentiableOn hω⟩
  have hbe : N.β.MDifferentiable 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin N.m → ℂ)) :=
    ⟨N.holoβ.mdifferentiableOn hω, N.holoβ_symm.mdifferentiableOn hω⟩
  set M : ℂ × ℂ × (Fin N.m → ℂ) → ℂ × (Fin N.m → ℂ) := fun w => (w.1 * w.2.1, w.2.2) with hM
  set DM : (ℂ × ℂ × (Fin N.m → ℂ)) →L[ℂ] (ℂ × (Fin N.m → ℂ)) :=
    (((N.a z).1 • ((ContinuousLinearMap.fst ℂ ℂ (Fin N.m → ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.m → ℂ)))) +
      (N.a z).2.1 • ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin N.m → ℂ))).prod
      ((ContinuousLinearMap.snd ℂ ℂ (Fin N.m → ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.m → ℂ))))) with hDM
  have hMd : HasFDerivAt M DM (N.a z) := by
    have h1 : HasFDerivAt (fun w : ℂ × ℂ × (Fin N.m → ℂ) => w.1)
        (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin N.m → ℂ))) (N.a z) :=
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin N.m → ℂ))).hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ × ℂ × (Fin N.m → ℂ) => w.2.1)
        ((ContinuousLinearMap.fst ℂ ℂ (Fin N.m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.m → ℂ)))) (N.a z) :=
      ((ContinuousLinearMap.fst ℂ ℂ (Fin N.m → ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.m → ℂ)))).hasFDerivAt
    have h3 : HasFDerivAt (fun w : ℂ × ℂ × (Fin N.m → ℂ) => w.2.2)
        ((ContinuousLinearMap.snd ℂ ℂ (Fin N.m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.m → ℂ)))) (N.a z) :=
      ((ContinuousLinearMap.snd ℂ ℂ (Fin N.m → ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.m → ℂ)))).hasFDerivAt
    exact (h1.mul h2).prod h3
  have hMm : MDifferentiableAt 𝓘(ℂ, ℂ × ℂ × (Fin N.m → ℂ)) 𝓘(ℂ, ℂ × (Fin N.m → ℂ)) M (N.a z) :=
    hMd.differentiableAt.mdifferentiableAt
  have haz : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.m → ℂ)) N.a z :=
    hae.mdifferentiableAt hza
  have hMt : M (N.a z) ∈ N.β.target := by
    have h1 := N.β.map_source hzb
    rwa [N.eq z hza] at h1
  have hbs' : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin N.m → ℂ)) 𝓘(ℂ, BaseModel g n) N.β.symm
      (M (N.a z)) :=
    hbe.mdifferentiableAt_symm hMt
  have heq : F.F.proj =ᶠ[𝓝 z] (N.β.symm ∘ M) ∘ N.a := by
    filter_upwards [N.a.open_source.mem_nhds hza] with y hy
    have h1 : N.β (F.F.proj y) = M (N.a y) := N.eq y hy
    change F.F.proj y = N.β.symm (M (N.a y))
    rw [← h1, N.β.left_inv (N.maps hy)]
  have hder : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj z =
      (mfderiv 𝓘(ℂ, ℂ × (Fin N.m → ℂ)) 𝓘(ℂ, BaseModel g n) N.β.symm (M (N.a z))).comp
        ((mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin N.m → ℂ)) 𝓘(ℂ, ℂ × (Fin N.m → ℂ)) M (N.a z)).comp
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.m → ℂ)) N.a z)) := by
    rw [heq.mfderiv_eq, mfderiv_comp z (hbs'.comp _ hMm) haz, mfderiv_comp (N.a z) hbs' hMm]
    rfl
  have hMfd : mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin N.m → ℂ)) 𝓘(ℂ, ℂ × (Fin N.m → ℂ)) M (N.a z) = DM := by
    rw [mfderiv_eq_fderiv]
    exact hMd.fderiv
  have hsurj : Function.Surjective
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj z) ↔
      Function.Surjective DM := by
    rw [hder, ← hMfd]
    have h1 := hbe.symm.mfderiv_bijective (x := M (N.a z)) hMt
    have h2 := hae.mfderiv_bijective hza
    constructor
    · intro h w
      obtain ⟨v, hv⟩ := h (mfderiv 𝓘(ℂ, ℂ × (Fin N.m → ℂ)) 𝓘(ℂ, BaseModel g n) N.β.symm
        (M (N.a z)) w)
      exact ⟨_, h1.1 hv⟩
    · intro h
      exact h1.2.comp (h.comp h2.2)
  have hreal := surjective_real_iff (E := TotalModel g n) (E' := BaseModel g n) F.F.proj z
    (F.hol.mdifferentiableAt hω)
  have hmodel : Function.Surjective DM ↔ ¬ ((N.a z).1 = 0 ∧ (N.a z).2.1 = 0) := by
    have hDMa : ∀ w : ℂ × ℂ × (Fin N.m → ℂ),
        DM w = ((N.a z).1 * w.2.1 + (N.a z).2.1 * w.1, w.2.2) := fun w => rfl
    constructor
    · rintro h ⟨hx, hy⟩
      obtain ⟨w, hw⟩ := h (1, 0)
      rw [hDMa, hx, hy] at hw
      have h1 := congrArg Prod.fst hw
      simp at h1
    · intro h w
      by_cases hx : (N.a z).1 = 0
      · have hy : (N.a z).2.1 ≠ 0 := fun hy => h ⟨hx, hy⟩
        refine ⟨(w.1 / (N.a z).2.1, 0, w.2), ?_⟩
        rw [hDMa]
        refine Prod.ext ?_ rfl
        dsimp only
        rw [mul_zero, zero_add, mul_div_cancel₀ _ hy]
      · refine ⟨(0, w.1 / (N.a z).1, w.2), ?_⟩
        rw [hDMa]
        refine Prod.ext ?_ rfl
        dsimp only
        rw [mul_zero, add_zero, mul_div_cancel₀ _ hx]
  change Function.Surjective
    (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj z) ↔ _
  rw [hreal, hsurj, hmodel]

/-- Exchange of the two branch coordinates. -/
def swapE (m : ℕ) : (ℂ × ℂ × (Fin m → ℂ)) ≃L[ℂ] (ℂ × ℂ × (Fin m → ℂ)) :=
  let L : (ℂ × ℂ × (Fin m → ℂ)) →L[ℂ] (ℂ × ℂ × (Fin m → ℂ)) :=
    ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).prod
      ((ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))).prod
        ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))))
  ContinuousLinearEquiv.equivOfInverse L L (fun _ => rfl) (fun _ => rfl)

theorem swapE_apply {m : ℕ} (v : ℂ × ℂ × (Fin m → ℂ)) : swapE m v = (v.2.1, v.1, v.2.2) := rfl

theorem swapE_symm_apply {m : ℕ} (v : ℂ × ℂ × (Fin m → ℂ)) :
    (swapE m).symm v = (v.2.1, v.1, v.2.2) := rfl

theorem norm_swap {m : ℕ} (v : ℂ × ℂ × (Fin m → ℂ)) :
    ‖((v.2.1, v.1, v.2.2) : ℂ × ℂ × (Fin m → ℂ))‖ = ‖v‖ := by
  simp only [Prod.norm_def]
  rw [← max_assoc, max_comm ‖v.2.1‖, max_assoc]

/-- The node chart with the two branches exchanged. -/
def swap : NodeChart F where
  m := N.m
  a := N.a.transHomeomorph (swapE N.m).toHomeomorph
  β := N.β
  maps := N.maps
  holo := (swapE N.m).toContinuousLinearMap.contMDiff.comp_contMDiffOn N.holo
  holo_symm := by
    refine N.holo_symm.comp (swapE N.m).symm.toContinuousLinearMap.contMDiff.contMDiffOn ?_
    exact fun v hv => hv
  holoβ := N.holoβ
  holoβ_symm := N.holoβ_symm
  eq y hy := by
    rw [N.eq y hy]
    exact Prod.ext (mul_comm _ _) rfl

theorem swap_source : N.swap.a.source = N.a.source := rfl

theorem swap_apply (z : F.T) : N.swap.a z = ((N.a z).2.1, (N.a z).1, (N.a z).2.2) := rfl

theorem swap_symm_apply (v : ℂ × ℂ × (Fin N.m → ℂ)) :
    N.swap.a.symm v = N.a.symm (v.2.1, v.1, v.2.2) := rfl

theorem swap_target (v : ℂ × ℂ × (Fin N.m → ℂ)) :
    v ∈ N.swap.a.target ↔ (v.2.1, v.1, v.2.2) ∈ N.a.target := Iff.rfl

/-! ### The product chart on the branch `x ≠ 0` -/

variable (cb : PartialHomeomorph F.B (BaseModel g n))

/-- Parameter domain of the product chart on the branch `x ≠ 0`. -/
def dom : Set (BaseModel g n × ℂ) :=
  {q | q.1 ∈ cb.target ∧ cb.symm q.1 ∈ N.β.source ∧ q.2 ≠ 0}

/-- The point of the node chart with coordinate `q = (s, x)`. -/
def vec (q : BaseModel g n × ℂ) : ℂ × ℂ × (Fin N.m → ℂ) :=
  (q.2, (N.β (cb.symm q.1)).1 / q.2, (N.β (cb.symm q.1)).2)

theorem isOpen_dom : IsOpen (N.dom cb) := by
  have h1 : IsOpen (cb.target ∩ cb.symm ⁻¹' N.β.source) :=
    cb.symm.isOpen_inter_preimage N.β.open_source
  have h2 : N.dom cb = (cb.target ∩ cb.symm ⁻¹' N.β.source) ×ˢ ({0}ᶜ : Set ℂ) := by
    ext q
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [h2]
  exact h1.prod isOpen_compl_singleton

variable (hcb : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb cb.source)
  (hcbs : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb.symm cb.target)

include hcbs in
theorem contDiffOn_vec : ContDiffOn ℂ ω (N.vec cb) (N.dom cb) := by
  have h1 : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin N.m → ℂ)) ω
      (fun s => N.β (cb.symm s)) (cb.target ∩ cb.symm ⁻¹' N.β.source) :=
    N.holoβ.comp (hcbs.mono inter_subset_left) (fun s hs => hs.2)
  have h2 : ContDiffOn ℂ ω (fun q : BaseModel g n × ℂ => N.β (cb.symm q.1)) (N.dom cb) :=
    (contMDiffOn_iff_contDiffOn.1 h1).comp contDiff_fst.contDiffOn
      (fun q hq => ⟨hq.1, hq.2.1⟩)
  have hx : ContDiffOn ℂ ω (fun q : BaseModel g n × ℂ => q.2) (N.dom cb) :=
    contDiff_snd.contDiffOn
  exact hx.prod ((h2.fst.div hx fun q hq => hq.2.2).prod h2.snd)

/-- The product chart `z ↦ (proj z, x z)` on the branch `x ≠ 0` of a node chart. -/
def prodChart : PartialHomeomorph F.T (BaseModel g n × ℂ) where
  toFun z := (cb (F.F.proj z), (N.a z).1)
  invFun q := N.a.symm (N.vec cb q)
  source := N.a.source ∩ (fun z => (N.a z).1) ⁻¹' {0}ᶜ ∩ F.F.proj ⁻¹' cb.source
  target := N.dom cb ∩ N.vec cb ⁻¹' N.a.target
  map_source' := by
    rintro z ⟨⟨hz, hx⟩, hp⟩
    have h1 : cb.symm (cb (F.F.proj z)) = F.F.proj z := cb.left_inv hp
    have h3 : N.vec cb (cb (F.F.proj z), (N.a z).1) = N.a z := by
      unfold vec
      dsimp only
      rw [h1, N.eq z hz]
      exact Prod.ext rfl (Prod.ext (mul_div_cancel_left₀ _ hx) rfl)
    refine ⟨⟨cb.map_source hp, ?_, hx⟩, ?_⟩
    · show cb.symm (cb (F.F.proj z)) ∈ N.β.source
      rw [h1]
      exact N.maps hz
    · show N.vec cb (cb (F.F.proj z), (N.a z).1) ∈ N.a.target
      rw [h3]
      exact N.a.map_source hz
  map_target' := by
    rintro ⟨s, x⟩ ⟨⟨hs, hb, hx⟩, ht⟩
    have hz := N.a.map_target ht
    have hpr : F.F.proj (N.a.symm (N.vec cb (s, x))) = cb.symm s :=
      N.proj_symm_eq ht hb (Prod.ext (mul_div_cancel₀ _ hx).symm rfl)
    refine ⟨⟨hz, ?_⟩, ?_⟩
    · show (N.a (N.a.symm (N.vec cb (s, x)))).1 ∈ ({0}ᶜ : Set ℂ)
      rw [N.a.right_inv ht]
      exact hx
    · show F.F.proj (N.a.symm (N.vec cb (s, x))) ∈ cb.source
      rw [hpr]
      exact cb.map_target hs
  left_inv' := by
    rintro z ⟨⟨hz, hx⟩, hp⟩
    have h1 : cb.symm (cb (F.F.proj z)) = F.F.proj z := cb.left_inv hp
    have h3 : N.vec cb (cb (F.F.proj z), (N.a z).1) = N.a z := by
      unfold vec
      dsimp only
      rw [h1, N.eq z hz]
      exact Prod.ext rfl (Prod.ext (mul_div_cancel_left₀ _ hx) rfl)
    show N.a.symm (N.vec cb (cb (F.F.proj z), (N.a z).1)) = z
    rw [h3]
    exact N.a.left_inv hz
  right_inv' := by
    rintro ⟨s, x⟩ ⟨⟨hs, hb, hx⟩, ht⟩
    have hpr : F.F.proj (N.a.symm (N.vec cb (s, x))) = cb.symm s :=
      N.proj_symm_eq ht hb (Prod.ext (mul_div_cancel₀ _ hx).symm rfl)
    show (cb (F.F.proj (N.a.symm (N.vec cb (s, x)))), (N.a (N.a.symm (N.vec cb (s, x)))).1) = (s, x)
    rw [hpr, N.a.right_inv ht, cb.right_inv hs]
    rfl
  open_source := by
    refine IsOpen.inter ?_ (cb.open_source.preimage F.F.proj_continuous)
    exact (continuous_fst.comp_continuousOn N.a.continuousOn).isOpen_inter_preimage N.a.open_source
      isOpen_compl_singleton
  open_target := by
    have hc : ContinuousOn (N.vec cb) (N.dom cb) := by
      have h1 : ContinuousOn (fun q : BaseModel g n × ℂ => N.β (cb.symm q.1)) (N.dom cb) :=
        N.β.continuousOn.comp (cb.continuousOn_symm.comp continuousOn_fst fun q hq => hq.1)
          (fun q hq => hq.2.1)
      exact continuousOn_snd.prod ((h1.fst.div continuousOn_snd fun q hq => hq.2.2).prod h1.snd)
    exact hc.isOpen_inter_preimage (N.isOpen_dom cb) N.a.open_target
  continuousOn_toFun := by
    refine ContinuousOn.prod (cb.continuousOn.comp F.F.proj_continuous.continuousOn
      fun z hz => hz.2) ?_
    exact continuous_fst.comp_continuousOn (N.a.continuousOn.mono fun z hz => hz.1.1)
  continuousOn_invFun := by
    have hc : ContinuousOn (N.vec cb) (N.dom cb) := by
      have h1 : ContinuousOn (fun q : BaseModel g n × ℂ => N.β (cb.symm q.1)) (N.dom cb) :=
        N.β.continuousOn.comp (cb.continuousOn_symm.comp continuousOn_fst fun q hq => hq.1)
          (fun q hq => hq.2.1)
      exact continuousOn_snd.prod ((h1.fst.div continuousOn_snd fun q hq => hq.2.2).prod h1.snd)
    exact N.a.continuousOn_symm.comp (hc.mono inter_subset_left) (fun q hq => hq.2)

include hcb in
theorem prodChart_holo : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω
    (N.prodChart cb) (N.prodChart cb).source := by
  have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) ω (fun z => cb (F.F.proj z))
      (N.prodChart cb).source :=
    hcb.comp F.hol.contMDiffOn (fun z hz => hz.2)
  have h2 : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun z => (N.a z).1)
      (N.prodChart cb).source :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin N.m → ℂ))).contMDiff.comp_contMDiffOn
      (N.holo.mono fun z hz => hz.1.1)
  exact h1.prod_mk_space h2

include hcbs in
theorem prodChart_holo_symm : ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω
    (N.prodChart cb).symm (N.prodChart cb).target := by
  refine N.holo_symm.comp ?_ (fun q hq => hq.2)
  exact contMDiffOn_iff_contDiffOn.2 ((N.contDiffOn_vec cb hcbs).mono inter_subset_left)

theorem prodChart_symm_apply {a : F.B} (ha : a ∈ cb.source) (x : ℂ) :
    (N.prodChart cb).symm (cb a, x) =
      N.a.symm (x, (N.β a).1 / x, (N.β a).2) := by
  show N.a.symm (N.vec cb (cb a, x)) = _
  unfold vec
  rw [cb.left_inv ha]

end NodeChart

/-! ## Isomorphisms preserve nodes and are continuous on the fibre -/

variable {F : CurveFamilyData g n}

theorem proj_iso {a c : F.B} (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val)
    (f : F.T → F.T) (hf : ∀ x, f (F.realise a x).val = (F.realise c (e.hom x)).val)
    {z : F.T} (hz : F.F.proj z = a) : F.F.proj (f z) = c := by
  have h : (F.realise a ((F.realise a).symm ⟨z, hz⟩)).val = z := by
    rw [Homeomorph.apply_symm_apply]
  rw [← h, hf]
  exact (F.realise c _).2

theorem continuousOn_iso {a c : F.B} (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val)
    (f : F.T → F.T) (hf : ∀ x, f (F.realise a x).val = (F.realise c (e.hom x)).val) :
    ContinuousOn f (F.F.proj ⁻¹' {a}) := by
  rw [continuousOn_iff_continuous_restrict]
  have h : (F.F.proj ⁻¹' {a}).restrict f = fun p : F.F.fibre a =>
      (F.realise c (e.hom ((F.realise a).symm p))).val := by
    funext p
    show f p.1 = _
    rw [← hf, Homeomorph.apply_symm_apply]
  rw [h]
  exact continuous_subtype_val.comp ((F.realise c).continuous.comp
    (e.continuous_hom.comp (F.realise a).symm.continuous))

theorem not_smooth_iso {a c : F.B} (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val)
    (f : F.T → F.T) (hf : ∀ x, f (F.realise a x).val = (F.realise c (e.hom x)).val)
    {z : F.T} (hz : F.F.proj z = a)
    (h : z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    f z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
  intro hs
  obtain ⟨u, w, huw, hq⟩ := (F.geom.norm a).two_lifts ⟨z, hz⟩ h
  have hu := (hq u).2 (Or.inl rfl)
  have hw := (hq w).2 (Or.inr rfl)
  set u1 := (F.norm a).symm u with hu1
  set w1 := (F.norm a).symm w with hw1
  have key : ∀ (y : (F.geom.norm a).surface.carrier), (F.geom.norm a).ν y = ⟨z, hz⟩ →
      (F.realise a ((F.obj a).val.curve.ν ((F.norm a).symm y))).val = z := by
    intro y hy
    rw [F.descent a, Diffeomorph.apply_symm_apply, hy]
  have hc : (F.obj a).val.curve.ν u1 = (F.obj a).val.curve.ν w1 :=
    (F.realise a).injective (Subtype.ext ((key u hu).trans (key w hw).symm))
  have hfz : ∀ y : (F.obj a).val.curve.N, (F.realise a ((F.obj a).val.curve.ν y)).val = z →
      ((F.geom.norm c).ν (F.norm c (e.lift y))).val = f z := by
    intro y hy
    rw [← F.descent c, ← e.hom_ν, ← hf, hy]
  have h1 := hfz u1 (key u hu)
  have h2 := hfz w1 (key w hw)
  have h3 : F.norm c (e.lift u1) = F.norm c (e.lift w1) := by
    refine (F.geom.norm c).unique_lift _ _ ?_ (Subtype.ext (h1.trans h2.symm))
    rw [h1]
    exact hs
  have h4 : u1 = w1 := e.lift.toEquiv.injective ((F.norm c).toEquiv.injective h3)
  exact huw ((F.norm a).symm.toEquiv.injective h4)

/-! ## Estimates on the neck -/

/-- The norm on the model of a node chart. -/
theorem norm_triple {m : ℕ} (x y : ℂ) (w : Fin m → ℂ) :
    ‖((x, y, w) : ℂ × ℂ × (Fin m → ℂ))‖ = max ‖x‖ (max ‖y‖ ‖w‖) := by
  simp only [Prod.norm_def]

/-- Points of the fibre over `a` given by coordinates in a node chart. -/
theorem NodeChart.fibre_point (N : NodeChart F) {a : F.B} (haβ : a ∈ N.β.source) {r : ℝ}
    (htgt : closedBall 0 (4 * r) ⊆ N.a.target) (hr : 0 < r) (hw : ‖(N.β a).2‖ < r)
    {x y : ℂ} (hxy : x * y = (N.β a).1) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    N.a.symm (x, y, (N.β a).2) ∈ N.a.source ∧
      F.F.proj (N.a.symm (x, y, (N.β a).2)) = a ∧
      N.a (N.a.symm (x, y, (N.β a).2)) = (x, y, (N.β a).2) ∧
      ‖N.a (N.a.symm (x, y, (N.β a).2))‖ ≤ r := by
  have hn : ‖((x, y, (N.β a).2) : ℂ × ℂ × (Fin N.m → ℂ))‖ ≤ r := by
    rw [norm_triple]
    exact max_le hx (max_le hy hw.le)
  have ht : (x, y, (N.β a).2) ∈ N.a.target :=
    htgt (mem_closedBall_zero_iff.2 (hn.trans (by linarith)))
  refine ⟨N.a.map_target ht, N.proj_symm_eq ht haβ ?_, N.a.right_inv ht, ?_⟩
  · exact Prod.ext hxy.symm rfl
  · rw [N.a.right_inv ht]
    exact hn

/-- The estimate on a branch of an unsmoothed node: the fibre over `a` has `τ = 0`. -/
theorem branch_bounds (N : NodeChart F) (cb : PartialHomeomorph F.B (BaseModel g n))
    (hcb : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb cb.source)
    (hcbs : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb.symm cb.target)
    {a c : F.B} (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val) (f : F.T → F.T)
    (hf : ∀ x, f (F.realise a x).val = (F.realise c (e.hom x)).val)
    (ha : a ∈ cb.source) (haβ : a ∈ N.β.source)
    {r : ℝ} (hr : 0 < r) (htgt : closedBall 0 (4 * r) ⊆ N.a.target)
    (hτ : (N.β a).1 = 0) (hw : ‖(N.β a).2‖ < r)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hsmall : C * ε < r / 2)
    (hsrc : ∀ z ∈ N.a.source, F.F.proj z = a → ‖N.a z‖ ≤ 2 * r → f z ∈ N.a.source)
    (hcollar : ∀ z ∈ N.a.source, F.F.proj z = a → ‖N.a z‖ ≤ r →
      r / 2 ≤ max ‖(N.a z).1‖ ‖(N.a z).2.1‖ → ‖N.a (f z) - N.a z‖ ≤ C * ε)
    (x : ℂ) (hx : ‖x‖ < r) :
    ‖(N.a (f (N.a.symm (x, 0, (N.β a).2)))).1 - x‖ ≤ 64 * C / r * ε * ‖x‖ ∧
      (N.a (f (N.a.symm (x, 0, (N.β a).2)))).2.1 = 0 := by
  set zz : ℂ → F.T := fun x => N.a.symm (x, 0, (N.β a).2) with hzz
  set X : ℂ → ℂ := fun x => (N.a (f (zz x))).1 with hX
  set Y : ℂ → ℂ := fun x => (N.a (f (zz x))).2.1 with hY
  have hpt : ∀ x : ℂ, ‖x‖ < r → zz x ∈ N.a.source ∧ F.F.proj (zz x) = a ∧
      N.a (zz x) = (x, 0, (N.β a).2) ∧ ‖N.a (zz x)‖ ≤ r := fun x hx =>
    N.fibre_point haβ htgt hr hw (by rw [mul_zero, hτ]) hx.le (by rw [norm_zero]; exact hr.le)
  have hsrc' : ∀ x : ℂ, ‖x‖ < r → f (zz x) ∈ N.a.source := fun x hx =>
    hsrc _ (hpt x hx).1 (hpt x hx).2.1 ((hpt x hx).2.2.2.trans (by linarith))
  have hfproj : ∀ x : ℂ, ‖x‖ < r → N.β c = (X x * Y x, (N.a (f (zz x))).2.2) := by
    intro x hx
    rw [← proj_iso e f hf (hpt x hx).2.1]
    exact N.eq _ (hsrc' x hx)
  have h00 : ‖(0 : ℂ)‖ < r := by rw [norm_zero]; exact hr
  have hnode : zz 0 ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    rw [N.smooth_iff (hpt 0 h00).1, not_not, (hpt 0 h00).2.2.1]
    exact ⟨rfl, rfl⟩
  have h0 := not_smooth_iso e f hf (hpt 0 h00).2.1 hnode
  rw [N.smooth_iff (hsrc' 0 h00), not_not] at h0
  have hσ : (N.β c).1 = 0 := by
    rw [hfproj 0 h00]
    show X 0 * Y 0 = 0
    rw [show X 0 = 0 from h0.1, zero_mul]
  have hXY : ∀ x : ℂ, ‖x‖ < r → X x * Y x = 0 := by
    intro x hx
    have h := congrArg Prod.fst (hfproj x hx)
    rw [hσ] at h
    exact h.symm
  have hmem : ∀ x ∈ ball (0 : ℂ) r, ‖x‖ < r := fun x hx => mem_ball_zero_iff.1 hx
  have hzc : ContinuousOn (fun x => f (zz x)) (ball 0 r) := by
    have h1 : ContinuousOn zz (ball 0 r) := by
      refine N.a.continuousOn_symm.comp (continuousOn_id.prod continuousOn_const) ?_
      intro x hx
      refine htgt (mem_closedBall_zero_iff.2 ?_)
      show ‖((x, 0, (N.β a).2) : ℂ × ℂ × (Fin N.m → ℂ))‖ ≤ 4 * r
      rw [norm_triple, norm_zero]
      exact max_le ((hmem x hx).le.trans (by linarith))
        (max_le (by linarith) (hw.le.trans (by linarith)))
    exact (continuousOn_iso e f hf).comp h1 (fun x hx => (hpt x (hmem x hx)).2.1)
  have hac : ContinuousOn (fun x => N.a (f (zz x))) (ball 0 r) :=
    N.a.continuousOn.comp hzc (fun x hx => hsrc' x (hmem x hx))
  have hdiffp : ∀ Gf : F.T → ℂ, (∀ z ∈ N.a.source,
      ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Gf z) →
      DifferentiableOn ℂ (fun x => Gf (f (zz x))) (ball 0 r \ {0}) := by
    intro Gf hG x hx
    have hxr := hmem x hx.1
    have hx0 : x ≠ 0 := by simpa using hx.2
    have hsymm : ∀ y : ℂ, (N.prodChart cb).symm (cb a, y) = zz y := by
      intro y
      rw [N.prodChart_symm_apply cb ha, hτ, zero_div]
    have hvec : N.vec cb (cb a, x) = (x, 0, (N.β a).2) := by
      unfold NodeChart.vec
      rw [cb.left_inv ha, hτ, zero_div]
    have ht : (cb a, x) ∈ (N.prodChart cb).target := by
      refine ⟨⟨cb.map_source ha, by rwa [cb.left_inv ha], hx0⟩, ?_⟩
      show N.vec cb (cb a, x) ∈ N.a.target
      rw [hvec, ← (hpt x hxr).2.2.1]
      exact N.a.map_source (hpt x hxr).1
    have hd := differentiableAt_iso F a c e (N.prodChart cb) (N.prodChart_holo cb hcb)
      (N.prodChart_holo_symm cb hcbs) f hf (cb a)
      (fun z _ hz => show cb (F.F.proj z) = cb a by rw [hz]) x ht
      (by rw [hsymm]; exact (hpt x hxr).2.1) Gf (by rw [hsymm]; exact hG _ (hsrc' x hxr))
    simp only [hsymm] at hd
    exact hd.differentiableWithinAt
  have hG1 : ∀ z ∈ N.a.source,
      ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun z => (N.a z).1) z := fun z hz =>
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin N.m → ℂ))).contMDiff.contMDiffAt.comp z
      (N.holo.contMDiffAt (N.a.open_source.mem_nhds hz))
  have hG2 : ∀ z ∈ N.a.source,
      ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun z => (N.a z).2.1) z := fun z hz =>
    ((ContinuousLinearMap.fst ℂ ℂ (Fin N.m → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.m → ℂ)))).contMDiff.contMDiffAt.comp z
      (N.holo.contMDiffAt (N.a.open_source.mem_nhds hz))
  have hb0 : ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ hr
  have hXd : DifferentiableOn ℂ X (ball 0 r) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hb0).1
      ⟨hdiffp _ hG1, (continuous_fst.comp_continuousOn hac).continuousAt hb0⟩
  have hYd : DifferentiableOn ℂ Y (ball 0 r) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hb0).1
      ⟨hdiffp _ hG2, (continuous_fst.comp_continuousOn
        (continuous_snd.comp_continuousOn hac)).continuousAt hb0⟩
  have hcol : ∀ x : ℂ, ‖x‖ < r → r / 2 ≤ ‖x‖ → ‖X x - x‖ ≤ C * ε := by
    intro x hx hx2
    have h := hcollar _ (hpt x hx).1 (hpt x hx).2.1 (hpt x hx).2.2.2
      (by rw [(hpt x hx).2.2.1]; exact hx2.trans (le_max_left _ _))
    rw [(hpt x hx).2.2.1] at h
    exact (norm_fst_le (N.a (f (zz x)) - (x, 0, (N.β a).2))).trans h
  have hY0 : EqOn Y 0 (ball 0 r) := by
    set x1 : ℂ := ((3 * r / 4 : ℝ) : ℂ) with hx1
    have hx1n : ‖x1‖ = 3 * r / 4 := by
      rw [hx1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hx1b : x1 ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2 (by rw [hx1n]; linarith)
    have hopen : IsOpen {x : ℂ | r / 2 < ‖x‖ ∧ ‖x‖ < r} :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hev : Y =ᶠ[𝓝 x1] 0 := by
      have hm : x1 ∈ {x : ℂ | r / 2 < ‖x‖ ∧ ‖x‖ < r} :=
        ⟨by rw [hx1n]; linarith, by rw [hx1n]; linarith⟩
      filter_upwards [hopen.mem_nhds hm] with y hy
      have h1 := hcol y hy.2 hy.1.le
      have hXy : X y ≠ 0 := by
        intro h
        rw [h, zero_sub, norm_neg] at h1
        linarith [hy.1]
      exact (mul_eq_zero.1 (hXY y hy.2)).resolve_left hXy
    exact (hYd.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected hx1b hev
  refine ⟨?_, hY0 (mem_ball_zero_iff.2 hx)⟩
  show ‖X x - x‖ ≤ 64 * C / r * ε * ‖x‖
  set d : ℂ → ℂ := fun x => X x - x with hd
  have hdd : DifferentiableOn ℂ d (ball 0 r) := hXd.sub differentiableOn_id
  have hd0 : d 0 = 0 := by
    show X 0 - 0 = 0
    rw [show X 0 = 0 from h0.1, sub_zero]
  have hq : DifferentiableOn ℂ (dslope d 0) (ball 0 r) := (Complex.differentiableOn_dslope hb0).2 hdd
  set ρ : ℝ := (max ‖x‖ (r / 2) + r) / 2 with hρ
  have hm : max ‖x‖ (r / 2) < r := max_lt hx (by linarith)
  have hρr : ρ < r := by rw [hρ]; linarith
  have hρ2 : r / 2 < ρ := by
    have := le_max_right ‖x‖ (r / 2)
    rw [hρ]; linarith
  have hxρ : ‖x‖ < ρ := by
    have := le_max_left ‖x‖ (r / 2)
    rw [hρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hbound : ‖dslope d 0 x‖ ≤ C * ε / ρ := by
    have hdc : DiffContOnCl ℂ (dslope d 0) (ball (0 : ℂ) ρ) :=
      hq.diffContOnCl_ball (closedBall_subset_ball hρr)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc ?_
      (subset_closure (mem_ball_zero_iff.2 hxρ))
    intro y hy
    rw [frontier_ball (0 : ℂ) hρ0.ne', mem_sphere_zero_iff_norm] at hy
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, norm_zero] at hy
      linarith
    rw [dslope_of_ne _ hy0, slope_def_field, hd0, sub_zero, sub_zero, norm_div, hy]
    exact div_le_div_of_nonneg_right (hcol y (hy ▸ hρr) (by rw [hy]; exact hρ2.le)) hρ0.le
  have he : d x = (x - 0) • dslope d 0 x := by
    rw [sub_smul_dslope, hd0, sub_zero]
  show ‖d x‖ ≤ _
  rw [he, sub_zero, norm_smul]
  have h2 : C * ε / ρ ≤ 64 * C / r * ε := by
    rw [div_le_iff₀ hρ0]
    have h3 : (1 : ℝ) ≤ 64 / r * ρ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC hε)
    have h5 : C * ε * (64 / r * ρ) = 64 * C / r * ε * ρ := by ring
    linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound.trans h2) (norm_nonneg _)

/-- Holomorphy of the isomorphism along the neck of a node. -/
theorem differentiableOn_neck (N : NodeChart F) (cb : PartialHomeomorph F.B (BaseModel g n))
    (hcb : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb cb.source)
    (hcbs : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb.symm cb.target)
    {a c : F.B} (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val) (f : F.T → F.T)
    (hf : ∀ x, f (F.realise a x).val = (F.realise c (e.hom x)).val)
    (ha : a ∈ cb.source) (haβ : a ∈ N.β.source)
    {r : ℝ} (hr : 0 < r) (htgt : closedBall 0 (4 * r) ⊆ N.a.target)
    (hw : ‖(N.β a).2‖ < r)
    (hsrc : ∀ z ∈ N.a.source, F.F.proj z = a → ‖N.a z‖ ≤ 2 * r → f z ∈ N.a.source)
    (Gf : F.T → ℂ)
    (hG : ∀ z ∈ N.a.source, ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Gf z) :
    DifferentiableOn ℂ (fun x => Gf (f (N.a.symm (x, (N.β a).1 / x, (N.β a).2))))
      {x : ℂ | ‖(N.β a).1‖ / r < ‖x‖ ∧ ‖x‖ < r} := by
  intro x hx
  have hx0 : x ≠ 0 := by
    intro h
    have h1 := hx.1
    rw [h, norm_zero] at h1
    exact absurd h1 (not_lt.2 (div_nonneg (norm_nonneg _) hr.le))
  have hxτ : ‖(N.β a).1 / x‖ < r := by
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hx0)]
    have h1 := hx.1
    rwa [div_lt_iff₀ hr, mul_comm] at h1
  have hpt := N.fibre_point haβ htgt hr hw (x := x) (y := (N.β a).1 / x)
    (mul_div_cancel₀ _ hx0) hx.2.le hxτ.le
  have hsrc' : f (N.a.symm (x, (N.β a).1 / x, (N.β a).2)) ∈ N.a.source :=
    hsrc _ hpt.1 hpt.2.1 (hpt.2.2.2.trans (by linarith))
  have hsymm : ∀ y : ℂ, (N.prodChart cb).symm (cb a, y) =
      N.a.symm (y, (N.β a).1 / y, (N.β a).2) := fun y => N.prodChart_symm_apply cb ha y
  have hvec : N.vec cb (cb a, x) = (x, (N.β a).1 / x, (N.β a).2) := by
    unfold NodeChart.vec
    rw [cb.left_inv ha]
  have ht : (cb a, x) ∈ (N.prodChart cb).target := by
    refine ⟨⟨cb.map_source ha, by rwa [cb.left_inv ha], hx0⟩, ?_⟩
    show N.vec cb (cb a, x) ∈ N.a.target
    rw [hvec, ← hpt.2.2.1]
    exact N.a.map_source hpt.1
  have hd := differentiableAt_iso F a c e (N.prodChart cb) (N.prodChart_holo cb hcb)
    (N.prodChart_holo_symm cb hcbs) f hf (cb a)
    (fun z _ hz => show cb (F.F.proj z) = cb a by rw [hz]) x ht
    (by rw [hsymm]; exact hpt.2.1) Gf (by rw [hsymm]; exact hG _ hsrc')
  simp only [hsymm] at hd
  exact hd.differentiableWithinAt

/-- Multiplicative bounds on the whole neck of a node from the size of the isomorphism on the
outer part. -/
theorem node_bounds (N : NodeChart F) (cb : PartialHomeomorph F.B (BaseModel g n))
    (hcb : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb cb.source)
    (hcbs : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb.symm cb.target)
    {a c : F.B} (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val) (f : F.T → F.T)
    (hf : ∀ x, f (F.realise a x).val = (F.realise c (e.hom x)).val)
    (ha : a ∈ cb.source) (haβ : a ∈ N.β.source)
    {r : ℝ} (hr : 0 < r) (htgt : closedBall 0 (4 * r) ⊆ N.a.target)
    (hτ : ‖(N.β a).1‖ < r ^ 2 / 4) (hw : ‖(N.β a).2‖ < r)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (h20 : 2 * C * ε / r ≤ 1 / 20) (hsmall : C * ε < r / 2)
    (hsrc : ∀ z ∈ N.a.source, F.F.proj z = a → ‖N.a z‖ ≤ 2 * r → f z ∈ N.a.source)
    (hcollar : ∀ z ∈ N.a.source, F.F.proj z = a → ‖N.a z‖ ≤ r →
      r / 2 ≤ max ‖(N.a z).1‖ ‖(N.a z).2.1‖ → ‖N.a (f z) - N.a z‖ ≤ C * ε)
    (z : F.T) (hz : z ∈ N.a.source) (hza : F.F.proj z = a) (hzr : ‖N.a z‖ < r) :
    ‖(N.a (f z)).1 - (N.a z).1‖ ≤ 64 * C / r * ε * ‖(N.a z).1‖ ∧
      ‖(N.a (f z)).2.1 - (N.a z).2.1‖ ≤ 64 * C / r * ε * ‖(N.a z).2.1‖ := by
  set τ : ℂ := (N.β a).1 with hτdef
  have hβz : N.β a = ((N.a z).1 * (N.a z).2.1, (N.a z).2.2) := by
    rw [← hza]
    exact N.eq z hz
  have hxy : (N.a z).1 * (N.a z).2.1 = τ := (congrArg Prod.fst hβz).symm
  have hwz : (N.a z).2.2 = (N.β a).2 := (congrArg Prod.snd hβz).symm
  have hzeq : N.a z = ((N.a z).1, (N.a z).2.1, (N.β a).2) :=
    Prod.ext rfl (Prod.ext rfl hwz)
  have hzsymm : N.a.symm ((N.a z).1, (N.a z).2.1, (N.β a).2) = z := by
    rw [← hzeq, N.a.left_inv hz]
  have hxr : ‖(N.a z).1‖ < r := (norm_fst_le (N.a z)).trans_lt hzr
  have hyr : ‖(N.a z).2.1‖ < r :=
    ((norm_fst_le (N.a z).2).trans (norm_snd_le (N.a z))).trans_lt hzr
  by_cases hτ0 : τ = 0
  · by_cases hy0 : (N.a z).2.1 = 0
    · have h := branch_bounds N cb hcb hcbs e f hf ha haβ hr htgt hτ0 hw hC hε hsmall hsrc
        hcollar (N.a z).1 hxr
      rw [← hy0, hzsymm] at h
      refine ⟨h.1, ?_⟩
      rw [h.2, hy0, sub_zero, norm_zero, mul_zero]
    · have hx0 : (N.a z).1 = 0 := by
        rw [hτ0] at hxy
        exact (mul_eq_zero.1 hxy).resolve_right hy0
      have h := branch_bounds N.swap cb hcb hcbs e f hf ha haβ hr
        (fun v hv => by
          rw [N.swap_target]
          refine htgt (mem_closedBall_zero_iff.2 ?_)
          rw [NodeChart.norm_swap]
          exact mem_closedBall_zero_iff.1 hv)
        hτ0 hw hC hε hsmall
        (fun z hz hza hzr => by
          rw [N.swap_apply, NodeChart.norm_swap] at hzr
          exact hsrc z hz hza hzr)
        (fun z hz hza hzr hcol => by
          rw [N.swap_apply, NodeChart.norm_swap] at hzr
          rw [N.swap_apply] at hcol
          have h := hcollar z hz hza hzr (by rw [max_comm]; exact hcol)
          rw [N.swap_apply, N.swap_apply]
          refine le_trans (le_of_eq ?_) h
          exact NodeChart.norm_swap (N.a (f z) - N.a z))
        (N.a z).2.1 hyr
      have hzs : N.swap.a.symm ((N.a z).2.1, 0, (N.β a).2) = z := by
        rw [N.swap_symm_apply, ← hx0]
        exact hzsymm
      rw [show N.swap.β = N.β from rfl, hzs] at h
      refine ⟨?_, h.1⟩
      have h2 : (N.a (f z)).1 = 0 := h.2
      rw [h2, hx0, sub_zero, norm_zero, mul_zero]
  · set X : ℂ → ℂ := fun x => (N.a (f (N.a.symm (x, τ / x, (N.β a).2)))).1 with hX
    set Y : ℂ → ℂ := fun x => (N.a (f (N.a.symm (x, τ / x, (N.β a).2)))).2.1 with hY
    have hτpos : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
    have hann : ∀ x : ℂ, ‖τ‖ / r < ‖x‖ → ‖x‖ < r → x ≠ 0 ∧ ‖τ / x‖ < r := by
      intro x h1 h2
      have hx0 : x ≠ 0 := by
        intro h
        rw [h, norm_zero] at h1
        exact absurd h1 (not_lt.2 (div_nonneg (norm_nonneg _) hr.le))
      refine ⟨hx0, ?_⟩
      rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hx0)]
      rwa [div_lt_iff₀ hr, mul_comm] at h1
    have hpt : ∀ x : ℂ, ‖τ‖ / r < ‖x‖ → ‖x‖ < r →
        N.a.symm (x, τ / x, (N.β a).2) ∈ N.a.source ∧
        F.F.proj (N.a.symm (x, τ / x, (N.β a).2)) = a ∧
        N.a (N.a.symm (x, τ / x, (N.β a).2)) = (x, τ / x, (N.β a).2) ∧
        ‖N.a (N.a.symm (x, τ / x, (N.β a).2))‖ ≤ r := fun x h1 h2 =>
      N.fibre_point haβ htgt hr hw (mul_div_cancel₀ _ (hann x h1 h2).1) h2.le (hann x h1 h2).2.le
    have hsrc' : ∀ x : ℂ, ‖τ‖ / r < ‖x‖ → ‖x‖ < r →
        f (N.a.symm (x, τ / x, (N.β a).2)) ∈ N.a.source := fun x h1 h2 =>
      hsrc _ (hpt x h1 h2).1 (hpt x h1 h2).2.1 ((hpt x h1 h2).2.2.2.trans (by linarith))
    have hdiff : ∀ Gf : F.T → ℂ, (∀ z ∈ N.a.source,
        ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω Gf z) →
        DifferentiableOn ℂ (fun x => Gf (f (N.a.symm (x, τ / x, (N.β a).2))))
          {x : ℂ | ‖τ‖ / r < ‖x‖ ∧ ‖x‖ < r} := by
      intro Gf hG x hx
      have hx0 := (hann x hx.1 hx.2).1
      have hsymm : ∀ y : ℂ, (N.prodChart cb).symm (cb a, y) =
          N.a.symm (y, τ / y, (N.β a).2) := fun y => N.prodChart_symm_apply cb ha y
      have hvec : N.vec cb (cb a, x) = (x, τ / x, (N.β a).2) := by
        unfold NodeChart.vec
        rw [cb.left_inv ha]
      have ht : (cb a, x) ∈ (N.prodChart cb).target := by
        refine ⟨⟨cb.map_source ha, by rwa [cb.left_inv ha], hx0⟩, ?_⟩
        show N.vec cb (cb a, x) ∈ N.a.target
        rw [hvec, ← (hpt x hx.1 hx.2).2.2.1]
        exact N.a.map_source (hpt x hx.1 hx.2).1
      have hd := differentiableAt_iso F a c e (N.prodChart cb) (N.prodChart_holo cb hcb)
        (N.prodChart_holo_symm cb hcbs) f hf (cb a)
        (fun z _ hz => show cb (F.F.proj z) = cb a by rw [hz]) x ht
        (by rw [hsymm]; exact (hpt x hx.1 hx.2).2.1) Gf
        (by rw [hsymm]; exact hG _ (hsrc' x hx.1 hx.2))
      simp only [hsymm] at hd
      exact hd.differentiableWithinAt
    have hXd := hdiff (fun z => (N.a z).1) fun z hz =>
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin N.m → ℂ))).contMDiff.contMDiffAt.comp z
        (N.holo.contMDiffAt (N.a.open_source.mem_nhds hz))
    have hYd := hdiff (fun z => (N.a z).2.1) fun z hz =>
      ((ContinuousLinearMap.fst ℂ ℂ (Fin N.m → ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin N.m → ℂ)))).contMDiff.contMDiffAt.comp z
        (N.holo.contMDiffAt (N.a.open_source.mem_nhds hz))
    have hneck := NeckQuotient.neck_single r C ε τ (N.β c).1 X Y hr hC hε hτ0 hτ h20 hXd hYd
      (fun x h1 h2 => by
        have h := N.eq _ (hsrc' x h1 h2)
        rw [proj_iso e f hf (hpt x h1 h2).2.1] at h
        exact (congrArg Prod.fst h).symm)
      (fun x h1 h2 h3 => by
        have h := hcollar _ (hpt x h1 h2).1 (hpt x h1 h2).2.1 (hpt x h1 h2).2.2.2
          (by rw [(hpt x h1 h2).2.2.1]; exact h3.trans (le_max_left _ _))
        rw [(hpt x h1 h2).2.2.1] at h
        exact (norm_fst_le (N.a (f (N.a.symm (x, τ / x, (N.β a).2))) -
          (x, τ / x, (N.β a).2))).trans h)
      (fun x h1 h2 h3 => by
        have h := hcollar _ (hpt x h1 h2).1 (hpt x h1 h2).2.1 (hpt x h1 h2).2.2.2
          (by rw [(hpt x h1 h2).2.2.1]; exact h3.trans (le_max_right _ _))
        rw [(hpt x h1 h2).2.2.1] at h
        exact ((norm_fst_le (N.a (f (N.a.symm (x, τ / x, (N.β a).2))) -
          (x, τ / x, (N.β a).2)).2).trans (norm_snd_le _)).trans h)
    have hx0 : (N.a z).1 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hxy
      exact hτ0 hxy.symm
    have h1 : ‖τ‖ / r < ‖(N.a z).1‖ := by
      rw [div_lt_iff₀ hr, ← hxy, norm_mul]
      exact mul_lt_mul_of_pos_left hyr (norm_pos_iff.2 hx0)
    have hyτ : τ / (N.a z).1 = (N.a z).2.1 := by
      rw [← hxy, mul_div_cancel_left₀ _ hx0]
    have h := hneck.2 (N.a z).1 h1 hxr
    have hXz : X (N.a z).1 = (N.a (f z)).1 := by
      show (N.a (f (N.a.symm ((N.a z).1, τ / (N.a z).1, (N.β a).2)))).1 = _
      rw [hyτ, hzsymm]
    have hYz : Y (N.a z).1 = (N.a (f z)).2.1 := by
      show (N.a (f (N.a.symm ((N.a z).1, τ / (N.a z).1, (N.β a).2)))).2.1 = _
      rw [hyτ, hzsymm]
    rw [hXz, hYz, hyτ] at h
    exact h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit

end
