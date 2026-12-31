import ImplicitAtlas.Specs.Full.DM.GromovBasis

/-!
# Holomorphic fibre coordinates at a smooth point of a curve patch

Near a smooth point `p` of the total space of a curve patch the projection is a holomorphic
submersion with one dimensional fibres.  The inverse function theorem gives coordinates
`(ζ, b) ↦ Π (ζ, b)` with `proj (Π (ζ, b)) = b`, whose inverse is `q ↦ (Z q, proj q)`.
-/

noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Local

/-- A holomorphic map of complex manifolds is smooth for the underlying real structures. -/
theorem realOfComplex {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedSpace ℝ E₁] [IsScalarTower ℝ ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedSpace ℝ E₂] [IsScalarTower ℝ ℂ E₂] {M₁ M₂ : Type*} [TopologicalSpace M₁]
    [ChartedSpace E₁ M₁] [TopologicalSpace M₂] [ChartedSpace E₂ M₂] {f : M₁ → M₂} {s : Set M₁}
    (hf : ContMDiffOn 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ω f s) : ContMDiffOn 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f s := by
  intro x hx
  have h : ContMDiffWithinAt 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ∞ f s x := (hf x hx).of_le le_top
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, h.2.restrict_scalars ℝ⟩

variable {g m : ℕ}

theorem exists_fibreChart (P : CurvePatch g m) (p : P.T)
    (hp : p ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m)) :
    ∃ (U : Set (ℂ × BaseModel g m)) (Pm : ℂ × BaseModel g m → P.T) (N : Set P.T)
      (Z : P.T → ℂ) (β : PartialHomeomorph P.B (BaseModel g m)),
      β = chartAt (BaseModel g m) (P.F.proj p) ∧
      IsOpen U ∧ IsOpen N ∧ p ∈ N ∧ ((0 : ℂ), β (P.F.proj p)) ∈ U ∧
      Pm (0, β (P.F.proj p)) = p ∧
      N ⊆ P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) ∧
      (∀ u ∈ U, Pm u ∈ N ∧ u.2 ∈ β.target ∧ P.F.proj (Pm u) = β.symm u.2 ∧ Z (Pm u) = u.1) ∧
      (∀ q ∈ N, P.F.proj q ∈ β.source ∧ (Z q, β (P.F.proj q)) ∈ U ∧
        Pm (Z q, β (P.F.proj q)) = q) ∧
      ContMDiffOn 𝓘(ℝ, ℂ × BaseModel g m) 𝓘(ℝ, TotalModel g m) ∞ Pm U ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, ℂ) ω Z N ∧
      (∀ q ∈ N, ∀ v : TangentSpace 𝓘(ℝ, TotalModel g m) q,
        v ∈ P.F.vertical 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) q →
        mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, ℂ) Z q v = 0 → v = 0) := by
  have := P.geom.total
  have := P.geom.base
  set φ : PartialHomeomorph P.T (TotalModel g m) := chartAt (TotalModel g m) p with hφ
  set β : PartialHomeomorph P.B (BaseModel g m) := chartAt (BaseModel g m) (P.F.proj p) with hβ
  have hpφ : p ∈ φ.source := mem_chart_source _ p
  have hpβ : P.F.proj p ∈ β.source := mem_chart_source _ _
  set O : Set (TotalModel g m) := φ.target ∩ φ.symm ⁻¹' (P.F.proj ⁻¹' β.source) with hOd
  have hOo : IsOpen O :=
    φ.isOpen_inter_preimage_symm (β.open_source.preimage P.F.proj_continuous)
  set Q : TotalModel g m → BaseModel g m := fun x => β (P.F.proj (φ.symm x)) with hQ
  have hQs : ContDiffOn ℂ ω Q O := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, BaseModel g m) ω
        (fun x => P.F.proj (φ.symm x)) O :=
      P.hol.comp_contMDiffOn (contMDiffOn_chart_symm.mono inter_subset_left)
    exact contMDiffOn_chart.comp h1 fun x hx => hx.2
  have hQd : ∀ x ∈ O, DifferentiableAt ℂ Q x := fun x hx =>
    ((hQs x hx).contDiffAt (hOo.mem_nhds hx)).differentiableAt le_top
  -- the real derivative of the projection read in the two charts
  have hchain : ∀ q ∈ φ.source, φ q ∈ O → ∀ v : TangentSpace 𝓘(ℝ, TotalModel g m) q,
      mfderiv 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) β (P.F.proj q)
          (mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj q v) =
        fderiv ℂ Q (φ q)
          (mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, TotalModel g m) φ q v) := by
    intro q hq hqO v
    have hqβ : P.F.proj q ∈ β.source := by
      have := hqO.2
      rwa [mem_preimage, mem_preimage, φ.left_inv hq] at this
    have hβd : MDifferentiableAt 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) β (P.F.proj q) :=
      (mdifferentiable_chart (P.F.proj p)).mdifferentiableAt hqβ
    have hpd : MDifferentiableAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj q :=
      (P.geom.projection q).mdifferentiableAt (by simp)
    have hφd : MDifferentiableAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, TotalModel g m) φ q :=
      (mdifferentiable_chart p).mdifferentiableAt hq
    have hQr : DifferentiableAt ℝ Q (φ q) := (hQd _ hqO).restrictScalars ℝ
    have hev : (β ∘ P.F.proj) =ᶠ[𝓝 q] (Q ∘ φ) := by
      filter_upwards [φ.open_source.mem_nhds hq] with q' hq'
      simp only [Function.comp, hQ, φ.left_inv hq']
    have h1 := mfderiv_comp q hβd hpd
    have h2 := mfderiv_comp q hQr.mdifferentiableAt hφd
    rw [hev.mfderiv_eq] at h1
    have h3 := congrArg (fun T => T v) (h1.symm.trans h2)
    have h4 : mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) Q (φ q) =
        (fderiv ℂ Q (φ q)).restrictScalars ℝ := by
      rw [mfderiv_eq_fderiv]
      exact ((hQd _ hqO).hasFDerivAt.restrictScalars ℝ).fderiv
    rw [h4] at h3
    exact h3
  have hφpO : φ p ∈ O := by
    refine ⟨φ.map_source hpφ, ?_⟩
    rw [mem_preimage, mem_preimage, φ.left_inv hpφ]
    exact hpβ
  -- choice of the fibre coordinate
  set L : TotalModel g m →L[ℂ] BaseModel g m := fderiv ℂ Q (φ p) with hL
  have hLs : Function.Surjective L := by
    intro w
    have hbij := (mdifferentiable_chart (I := 𝓘(ℝ, BaseModel g m)) (P.F.proj p)).mfderiv_surjective
      (show P.F.proj p ∈ β.source from hpβ)
    obtain ⟨w', hw'⟩ := hbij w
    obtain ⟨v, hv⟩ := hp w'
    refine ⟨mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, TotalModel g m) φ p v, ?_⟩
    rw [hL, ← hchain p hpφ hφpO v, hv]
    exact hw'
  have hrank : Module.finrank ℂ (LinearMap.ker L.toLinearMap) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have h2 : LinearMap.range L.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hLs
    rw [h2, finrank_top] at h1
    simp only [Module.finrank_fin_fun] at h1
    omega
  obtain ⟨v0, hv0m, hv0⟩ : ∃ v ∈ LinearMap.ker L.toLinearMap, v ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
    rw [hbot, finrank_bot] at hrank
    exact zero_ne_one hrank
  obtain ⟨i, hi⟩ : ∃ i, v0 i ≠ 0 := Function.ne_iff.1 hv0
  set f : TotalModel g m →L[ℂ] ℂ := ContinuousLinearMap.proj i with hf
  have hinj : Function.Injective (f.prod L) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv1 : v i = 0 := congrArg Prod.fst hv
    have hv2 : v ∈ LinearMap.ker L.toLinearMap := congrArg Prod.snd hv
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
      (⟨v0, hv0m⟩ : LinearMap.ker L.toLinearMap)
      (fun h => hv0 (congrArg Subtype.val h))).1 hrank ⟨v, hv2⟩
    have hc' : c • v0 = v := congrArg Subtype.val hc
    have : c * v0 i = 0 := by
      rw [← hc'] at hv1
      exact hv1
    rcases mul_eq_zero.1 this with h | h
    · rw [← hc', h, zero_smul]
    · exact absurd h hi
  have hdim : Module.finrank ℂ (TotalModel g m) = Module.finrank ℂ (ℂ × BaseModel g m) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  set e : TotalModel g m ≃L[ℂ] ℂ × BaseModel g m :=
    (LinearMap.linearEquivOfInjective (f.prod L).toLinearMap hinj hdim).toContinuousLinearEquiv
    with he
  have hecoe : (e : TotalModel g m →L[ℂ] ℂ × BaseModel g m) = f.prod L := by
    ext1 v
    rfl
  set Φ : TotalModel g m → ℂ × BaseModel g m := fun x => (f x - f (φ p), Q x) with hΦ
  have hΦs : ContDiffOn ℂ ω Φ O :=
    ((f.contDiff.contDiffOn).sub contDiffOn_const).prod hQs
  have hΦd : ∀ x ∈ O, HasFDerivAt Φ (f.prod (fderiv ℂ Q x)) x := fun x hx =>
    (f.hasFDerivAt.sub_const _).prod (hQd x hx).hasFDerivAt
  set O' : Set (TotalModel g m) := O ∩ (fun x => f.prod (fderiv ℂ Q x)) ⁻¹'
    range ((↑) : (TotalModel g m ≃L[ℂ] ℂ × BaseModel g m) →
      TotalModel g m →L[ℂ] ℂ × BaseModel g m) with hO'
  have hO'o : IsOpen O' := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hOo ContinuousLinearEquiv.isOpen
    have hcont : ContinuousOn (fderiv ℂ Φ) O := hΦs.continuousOn_fderiv_of_isOpen hOo le_top
    exact hcont.congr fun x hx => (hΦd x hx).fderiv.symm
  have hφpO' : φ p ∈ O' := ⟨hφpO, e, hecoe⟩
  have hΦat : HasFDerivAt Φ (e : TotalModel g m →L[ℂ] ℂ × BaseModel g m) (φ p) := by
    rw [hecoe]
    exact hΦd _ hφpO
  have hΦc : ContDiffAt ℂ ω Φ (φ p) := (hΦs _ hφpO).contDiffAt (hOo.mem_nhds hφpO)
  set Ψ0 := hΦc.toPartialHomeomorph Φ hΦat le_top with hΨ0
  set Ψ := Ψ0.restrOpen O' hO'o with hΨ
  have hΨco : ⇑Ψ = Φ := rfl
  have hΨsrc : Ψ.source = Ψ0.source ∩ O' := rfl
  have hpΨ : φ p ∈ Ψ.source := by
    rw [hΨsrc]
    exact ⟨hΦc.mem_toPartialHomeomorph_source hΦat le_top, hφpO'⟩
  have hΨsub : Ψ.source ⊆ O' := hΨsrc ▸ inter_subset_right
  have hsymm : ContDiffOn ℂ ω Ψ.symm Ψ.target := by
    intro y hy
    have hx : Ψ.symm y ∈ O' := hΨsub (Ψ.map_target hy)
    obtain ⟨e', he'⟩ := hx.2
    refine (Ψ.contDiffAt_symm (f₀' := e') hy ?_ ?_).contDiffWithinAt
    · rw [hΨco, he']
      exact hΦd _ hx.1
    · rw [hΨco]
      exact (hΦs _ hx.1).contDiffAt (hOo.mem_nhds hx.1)
  set Z : P.T → ℂ := fun q => f (φ q) - f (φ p) with hZ
  set N : Set P.T := φ.source ∩ φ ⁻¹' Ψ.source with hN
  set Pm : ℂ × BaseModel g m → P.T := fun u => φ.symm (Ψ.symm u) with hPm
  have hNo : IsOpen N := φ.isOpen_inter_preimage Ψ.open_source
  have hfwd : ∀ q ∈ N, Ψ (φ q) = (Z q, β (P.F.proj q)) := by
    intro q hq
    rw [hΨco]
    simp only [hΦ, hQ, φ.left_inv hq.1, hZ]
  have hback : ∀ q ∈ N, P.F.proj q ∈ β.source ∧ (Z q, β (P.F.proj q)) ∈ Ψ.target ∧
      Pm (Z q, β (P.F.proj q)) = q := by
    intro q hq
    have hqO : φ q ∈ O := (hΨsub hq.2).1
    refine ⟨?_, ?_, ?_⟩
    · have := hqO.2
      rwa [mem_preimage, mem_preimage, φ.left_inv hq.1] at this
    · rw [← hfwd q hq]
      exact Ψ.map_source hq.2
    · rw [← hfwd q hq]
      simp only [hPm, Ψ.left_inv hq.2, φ.left_inv hq.1]
  have hmaps : ∀ u ∈ Ψ.target, Pm u ∈ N ∧ u.2 ∈ β.target ∧ P.F.proj (Pm u) = β.symm u.2 ∧
      Z (Pm u) = u.1 := by
    intro u hu
    have hx : Ψ.symm u ∈ Ψ.source := Ψ.map_target hu
    have hxO : Ψ.symm u ∈ O := (hΨsub hx).1
    have hmem : Pm u ∈ N := by
      refine ⟨φ.map_target hxO.1, ?_⟩
      rw [mem_preimage, show φ (Pm u) = Ψ.symm u from φ.right_inv hxO.1]
      exact hx
    have hu' : (Z (Pm u), β (P.F.proj (Pm u))) = u := by
      rw [← hfwd _ hmem, show φ (Pm u) = Ψ.symm u from φ.right_inv hxO.1]
      exact Ψ.right_inv hu
    have hpr : P.F.proj (Pm u) ∈ β.source := (hback _ hmem).1
    have h2 : β (P.F.proj (Pm u)) = u.2 := congrArg Prod.snd hu'
    refine ⟨hmem, h2 ▸ β.map_source hpr, ?_, congrArg Prod.fst hu'⟩
    rw [← h2, β.left_inv hpr]
  have hp0 : (Z p, β (P.F.proj p)) = ((0 : ℂ), β (P.F.proj p)) := by
    simp only [hZ, sub_self]
  have hpN : p ∈ N := ⟨hpφ, hpΨ⟩
  refine ⟨Ψ.target, Pm, N, Z, β, rfl, Ψ.open_target, hNo, hpN, ?_, ?_, ?_, hmaps, hback,
    ?_, ?_, ?_⟩
  · rw [← hp0]
    exact (hback p hpN).2.1
  · rw [← hp0]
    exact (hback p hpN).2.2
  · intro q hq w
    have hqO' : φ q ∈ O' := hΨsub hq.2
    obtain ⟨e', he'⟩ := hqO'.2
    have hs : Function.Surjective (fderiv ℂ Q (φ q)) := by
      intro y
      obtain ⟨v, hv⟩ := e'.surjective (0, y)
      refine ⟨v, ?_⟩
      have h1 : (e' : TotalModel g m →L[ℂ] ℂ × BaseModel g m) v = (0, y) := hv
      rw [he'] at h1
      exact congrArg Prod.snd h1
    have hpr : P.F.proj q ∈ β.source := (hback q hq).1
    have hβm := (mdifferentiable_chart (I := 𝓘(ℝ, BaseModel g m)) (P.F.proj p))
    obtain ⟨v, hv⟩ := hs (mfderiv 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g m) β (P.F.proj q) w)
    have hφs := (mdifferentiable_chart (I := 𝓘(ℝ, TotalModel g m)) p).mfderiv_surjective
      (show q ∈ φ.source from hq.1)
    obtain ⟨v', hv'⟩ := hφs v
    refine ⟨v', hβm.mfderiv_injective (show P.F.proj q ∈ β.source from hpr) ?_⟩
    rw [hchain q hq.1 hqO'.1 v', hv']
    exact hv
  · refine (realOfComplex (contMDiffOn_chart_symm (I := 𝓘(ℂ, TotalModel g m)) (n := ω)
      (x := p))).comp ((hsymm.restrict_scalars ℝ).of_le le_top).contMDiffOn ?_
    exact fun u hu => (hΨsub (Ψ.map_target hu)).1.1
  · have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, ℂ) ω (fun x => f x - f (φ p)) univ :=
      (f.contDiff.sub contDiff_const).contMDiff.contMDiffOn
    exact h1.comp (contMDiffOn_chart.mono inter_subset_left) (mapsTo_univ _ _)
  · intro q hq v hv hzv
    have hqO' : φ q ∈ O' := hΨsub hq.2
    obtain ⟨e', he'⟩ := hqO'.2
    have hφd : MDifferentiableAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, TotalModel g m) φ q :=
      (mdifferentiable_chart p).mdifferentiableAt hq.1
    set w : TotalModel g m := mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, TotalModel g m) φ q v with hw
    have hw1 : fderiv ℂ Q (φ q) w = 0 := by
      have h1 := hchain q hq.1 hqO'.1 v
      rw [show mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj q v = 0 from hv,
        map_zero] at h1
      exact h1.symm
    have hw2 : f w = 0 := by
      have hz : DifferentiableAt ℝ (fun x => f x - f (φ p)) (φ q) :=
        (f.differentiableAt.sub_const _).restrictScalars ℝ
      have h1 := mfderiv_comp q hz.mdifferentiableAt hφd
      have h2 : fderiv ℝ (fun x => f x - f (φ p)) (φ q) = f.restrictScalars ℝ :=
        ((f.hasFDerivAt.sub_const _).restrictScalars ℝ).fderiv
      have h3 := congrArg (fun T => T v) h1
      rw [mfderiv_eq_fderiv, h2] at h3
      exact h3.symm.trans hzv
    have hw0 : w = 0 := by
      apply e'.injective
      rw [map_zero]
      have h1 : (e' : TotalModel g m →L[ℂ] ℂ × BaseModel g m) w = 0 := by
        rw [he']
        exact Prod.ext hw2 hw1
      exact h1
    exact (mdifferentiable_chart (I := 𝓘(ℝ, TotalModel g m)) p).mfderiv_injective
      (show q ∈ φ.source from hq.1) (by rw [← hw, hw0, map_zero])

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Local
end
