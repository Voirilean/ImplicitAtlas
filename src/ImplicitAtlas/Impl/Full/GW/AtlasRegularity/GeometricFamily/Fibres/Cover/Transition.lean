import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Covers

/-! Local smooth coordinate transitions between two overlapping patches on the
normalized Riemann surface, together with shrinking and the chain rule. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover

set_option maxHeartbeats 2400000

/-- Local smooth diffeomorphism between `PlaneCoord` and `ℂ` from a `ContDiffAt`
map with bijective Fréchet derivative. -/
lemma local_diffeo_plane_complex {F : PlaneCoord → ℂ} {z₀ : PlaneCoord}
    (hF : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ F z)
    (hbij : Function.Bijective (fderiv ℝ F z₀)) :
    ∃ (e : PartialHomeomorph PlaneCoord ℂ),
      z₀ ∈ e.source ∧
      (∀ z ∈ e.source, e z = F z) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have hd : ContDiffAt ℝ ∞ F z₀ := hF.self_of_nhds
  let L : PlaneCoord ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hL : HasFDerivAt F (L : PlaneCoord →L[ℝ] ℂ) z₀ :=
    (hd.differentiableAt (by simp)).hasFDerivAt
  let p : PartialHomeomorph PlaneCoord ℂ := hd.toPartialHomeomorph F hL (by simp)
  have hz₀ : z₀ ∈ p.source := hd.mem_toPartialHomeomorph_source hL (by simp)
  have hFz₀ : F z₀ ∈ p.target := p.map_source hz₀
  have hdet_open : IsOpen {A : PlaneCoord →L[ℝ] ℂ | Function.Bijective A} := by
    let e0 : ℂ ≃L[ℝ] PlaneCoord := L.symm
    have hcomp : Continuous (fun A : PlaneCoord →L[ℝ] ℂ => e0.toContinuousLinearMap.comp A) :=
      (ContinuousLinearMap.compL ℝ PlaneCoord ℂ PlaneCoord e0.toContinuousLinearMap).continuous
    convert Units.isOpen.preimage hcomp using 1
    ext A
    simp only [mem_setOf_eq, mem_preimage]
    constructor
    · intro hA
      let eA : PlaneCoord ≃L[ℝ] PlaneCoord :=
        (LinearEquiv.ofBijective (e0.toContinuousLinearMap.comp A).toLinearMap
          (e0.bijective.comp hA)).toContinuousLinearEquiv
      exact ⟨⟨e0.toContinuousLinearMap.comp A, eA.symm.toContinuousLinearMap,
        ContinuousLinearMap.ext eA.apply_symm_apply,
        ContinuousLinearMap.ext eA.symm_apply_apply⟩, rfl⟩
    · rintro ⟨u, hu⟩
      have hbi : Function.Bijective (e0.toContinuousLinearMap.comp A) := by
        rw [← hu]
        exact (ContinuousLinearEquiv.ofUnit u).bijective
      have hAeq : A = (L : PlaneCoord → ℂ) ∘ (e0.toContinuousLinearMap.comp A) := by
        ext x
        simp [e0]
      rw [hAeq]
      exact L.bijective.comp hbi
  have hbij_nhds : ∀ᶠ z in 𝓝 z₀, Function.Bijective (fderiv ℝ F z) :=
    (hd.fderiv_right (m := ∞) (by simp)).continuousAt.preimage_mem_nhds
      (hdet_open.mem_nhds hbij)
  have hsymm_nhds : ∀ᶠ w in 𝓝 (F z₀), ContDiffAt ℝ ∞ p.symm w := by
    have ht : Tendsto p.symm (𝓝 (F z₀)) (𝓝 z₀) := by
      have h := (p.symm.continuousAt hFz₀).tendsto
      have h' : p.symm (F z₀) = z₀ := p.left_inv hz₀
      rwa [h'] at h
    filter_upwards [p.open_target.mem_nhds hFz₀, ht.eventually hF, ht.eventually hbij_nhds]
      with w hw hFw hbw
    let Lw : PlaneCoord ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ F (p.symm w)).toLinearMap hbw).toContinuousLinearEquiv
    have hLw : HasFDerivAt p (Lw : PlaneCoord →L[ℝ] ℂ) (p.symm w) :=
      (hFw.differentiableAt (by simp)).hasFDerivAt
    exact p.contDiffAt_symm hw hLw hFw
  obtain ⟨U, hUsub, hUopen, hUmem⟩ := mem_nhds_iff.mp hsymm_nhds
  let V := U ∩ p.target
  have hVopen : IsOpen V := hUopen.inter p.open_target
  have hVmem : F z₀ ∈ V := ⟨hUmem, hFz₀⟩
  let e : PartialHomeomorph PlaneCoord ℂ := p.restr (p.source ∩ p ⁻¹' V)
  have hsrc_open : IsOpen (p.source ∩ p ⁻¹' V) :=
    p.continuousOn.isOpen_inter_preimage p.open_source hVopen
  have he_src : e.source = p.source ∩ p ⁻¹' V := by
    simp [e, PartialHomeomorph.restr_source, hsrc_open.interior_eq, Set.inter_assoc]
  have he_tgt : e.target = V := by
    ext w
    simp only [e, PartialHomeomorph.restr_target, hsrc_open.interior_eq, mem_inter_iff,
      mem_preimage]
    constructor
    · intro ⟨hw, _, hpw⟩
      rwa [p.right_inv hw] at hpw
    · intro hw
      exact ⟨hw.2, p.map_target hw.2, by rwa [p.right_inv hw.2]⟩
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [he_src]
    exact ⟨hz₀, hVmem⟩
  · intro z _
    rfl
  · intro w hw
    rw [he_tgt] at hw
    have hcw : ContDiffAt ℝ ∞ p.symm w := hUsub hw.1
    exact hcw.contDiffWithinAt

/-- Shrink a `Transition W V Φ Ψ` to an open subset `W' ⊆ W`. -/
lemma shrink_transition {W V W' : Set PlaneCoord} {Φ Ψ : PlaneCoord → PlaneCoord}
    (hT : Transition W V Φ Ψ) (hW' : IsOpen W') (hsub : W' ⊆ W) :
    Transition W' (V ∩ Ψ ⁻¹' W') Φ Ψ := by
  rcases hT with ⟨hW, hV, hΦV, hΨW, hΨΦ, hΦΨ, hΦs, hΨs⟩
  have hV'open : IsOpen (V ∩ Ψ ⁻¹' W') :=
    hΨs.continuousOn.isOpen_inter_preimage hV hW'
  refine ⟨hW', hV'open, ?_, ?_, ?_, ?_, hΦs.mono hsub, hΨs.mono inter_subset_left⟩
  · intro y hy
    exact ⟨hΦV (hsub hy), by rw [mem_preimage, hΨΦ (hsub hy)]; exact hy⟩
  · intro y hy
    exact hy.2
  · exact hΨΦ.mono hsub
  · exact hΦΨ.mono inter_subset_left

/-- Coordinate-chart representation of a smooth immersion `f : PlaneCoord → g.D.Riem p`
has `ContDiffAt ℝ ∞` and bijective Fréchet derivative at `z₀`. -/
lemma chart_rep_smooth_bij {I : Context} {g : G I} {p : g.D.P}
    {f : PlaneCoord → g.D.Riem p} {U : Set PlaneCoord} {z₀ : PlaneCoord}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hf : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f U)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z₀)) :
    let e := chartAt ℂ (f z₀)
    (∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (e ∘ f) z) ∧
    Function.Bijective (fderiv ℝ (e ∘ f) z₀) := by
  intro e
  have hcont : ContinuousOn f U := hf.continuousOn
  have hsrc : U ∩ f ⁻¹' e.source ∈ 𝓝 z₀ :=
    (hcont.isOpen_inter_preimage hU e.open_source).mem_nhds
      ⟨hz₀, mem_chart_source ℂ (f z₀)⟩
  have he_on : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source :=
    contMDiffOn_chart (I := 𝓘(ℝ, ℂ))
  have hnear : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ (e ∘ f) z := by
    filter_upwards [hsrc] with z hz
    have hfz : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f z :=
      hf.contMDiffAt (hU.mem_nhds hz.1)
    have hez : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (f z) :=
      he_on.contMDiffAt (e.open_source.mem_nhds hz.2)
    exact (hez.comp z hfz).contDiffAt
  have hderiv : fderiv ℝ (e ∘ f) z₀ = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z₀ := by
    have hfz : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f z₀ :=
      (hf.contMDiffAt (hU.mem_nhds hz₀)).mdifferentiableAt (by simp)
    rw [hfz.mfderiv]
    simp [e, extChartAt, fderivWithin_univ]
  exact ⟨hnear, by rw [hderiv]; exact hbij⟩

/-- Build a local smooth coordinate transition `(W, V, Φ, Ψ)` between two smooth
immersions `f_a, f_b : PlaneCoord → g.D.Riem p` agreeing at `f_a z₀ = f_b y₀`. -/
theorem build_transition {I : Context} {g : G I} {p : g.D.P}
    {f_a f_b : PlaneCoord → g.D.Riem p} {U_a U_b : Set PlaneCoord} {z₀ y₀ : PlaneCoord}
    (hUa : IsOpen U_a) (hz₀ : z₀ ∈ U_a)
    (hfa : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f_a U_a)
    (hbija : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f_a z₀))
    (hUb : IsOpen U_b) (hy₀ : y₀ ∈ U_b)
    (hfb : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f_b U_b)
    (hbijb : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f_b y₀))
    (heq : f_a z₀ = f_b y₀) :
    ∃ (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord),
      z₀ ∈ W ∧ W ⊆ U_a ∧ V ⊆ U_b ∧ Φ z₀ = y₀ ∧
      Transition W V Φ Ψ ∧
      (∀ y ∈ W, f_a y = f_b (Φ y)) ∧
      (∀ y ∈ W, ∀ v, g.deriv p f_a y v = g.deriv p f_b (Φ y) (fderiv ℝ Φ y v)) := by
  let e := chartAt ℂ (f_a z₀)
  have he_on : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source :=
    contMDiffOn_chart (I := 𝓘(ℝ, ℂ))
  have hrep_a := chart_rep_smooth_bij (g := g) hUa hz₀ hfa hbija
  have hrep_b : (∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ ∞ (e ∘ f_b) z) ∧
      Function.Bijective (fderiv ℝ (e ∘ f_b) y₀) := by
    have hb := chart_rep_smooth_bij (g := g) hUb hy₀ hfb hbijb
    simpa only [e, heq] using hb
  obtain ⟨pa, hza, hpa_eq, hpa_symm⟩ := local_diffeo_plane_complex hrep_a.1 hrep_a.2
  obtain ⟨pb, hyb, hpb_eq, hpb_symm⟩ := local_diffeo_plane_complex hrep_b.1 hrep_b.2
  let O_a : Set PlaneCoord := (U_a ∩ f_a ⁻¹' e.source) ∩ pa.source
  let O_b : Set PlaneCoord := (U_b ∩ f_b ⁻¹' e.source) ∩ pb.source
  have hOa_open : IsOpen O_a :=
    (hfa.continuousOn.isOpen_inter_preimage hUa e.open_source).inter pa.open_source
  have hOb_open : IsOpen O_b :=
    (hfb.continuousOn.isOpen_inter_preimage hUb e.open_source).inter pb.open_source
  have hOa_mem : z₀ ∈ O_a := ⟨⟨hz₀, mem_chart_source ℂ (f_a z₀)⟩, hza⟩
  have hOb_mem : y₀ ∈ O_b :=
    ⟨⟨hy₀, by change f_b y₀ ∈ e.source; rw [← heq]; exact mem_chart_source ℂ (f_a z₀)⟩, hyb⟩
  let Ta : Set ℂ := pa.target ∩ pa.symm ⁻¹' O_a
  let Tb : Set ℂ := pb.target ∩ pb.symm ⁻¹' O_b
  have hTa_open : IsOpen Ta :=
    pa.symm.continuousOn.isOpen_inter_preimage pa.open_target hOa_open
  have hTb_open : IsOpen Tb :=
    pb.symm.continuousOn.isOpen_inter_preimage pb.open_target hOb_open
  let T : Set ℂ := Ta ∩ Tb
  have hTopen : IsOpen T := hTa_open.inter hTb_open
  have hpa_pb : pa z₀ = pb y₀ := by
    rw [hpa_eq z₀ hza, hpb_eq y₀ hyb]
    exact congrArg e heq
  have hTmem : pa z₀ ∈ T := by
    refine ⟨⟨pa.map_source hza, ?_⟩, ⟨by rw [hpa_pb]; exact pb.map_source hyb, ?_⟩⟩
    · rw [mem_preimage, pa.left_inv hza]; exact hOa_mem
    · rw [mem_preimage, hpa_pb, pb.left_inv hyb]; exact hOb_mem
  let W : Set PlaneCoord := O_a ∩ pa ⁻¹' T
  let V : Set PlaneCoord := O_b ∩ pb ⁻¹' T
  let Φ : PlaneCoord → PlaneCoord := pb.symm ∘ pa
  let Ψ : PlaneCoord → PlaneCoord := pa.symm ∘ pb
  have hWopen : IsOpen W := by
    have := pa.continuousOn.isOpen_inter_preimage pa.open_source hTopen
    convert hOa_open.inter this using 1
    ext y; simp only [W, O_a, mem_inter_iff, mem_preimage]; tauto
  have hVopen : IsOpen V := by
    have := pb.continuousOn.isOpen_inter_preimage pb.open_source hTopen
    convert hOb_open.inter this using 1
    ext y; simp only [V, O_b, mem_inter_iff, mem_preimage]; tauto
  have hWsub : W ⊆ U_a := fun _ hy => hy.1.1.1
  have hVsub : V ⊆ U_b := fun _ hy => hy.1.1.1
  have hΦz₀ : Φ z₀ = y₀ := by
    simp only [Φ, Function.comp_apply, hpa_pb, pb.left_inv hyb]
  have hΦmaps : MapsTo Φ W V := by
    intro y hy
    have hpyT : pa y ∈ T := hy.2
    have hpy_pbt : pa y ∈ pb.target := hpyT.2.1
    refine ⟨hpyT.2.2, ?_⟩
    rw [mem_preimage, show pb (Φ y) = pa y from pb.right_inv hpy_pbt]
    exact hpyT
  have hΨmaps : MapsTo Ψ V W := by
    intro y hy
    have hpyT : pb y ∈ T := hy.2
    have hpy_pat : pb y ∈ pa.target := hpyT.1.1
    refine ⟨hpyT.1.2, ?_⟩
    rw [mem_preimage, show pa (Ψ y) = pb y from pa.right_inv hpy_pat]
    exact hpyT
  have hΨΦ : LeftInvOn Ψ Φ W := by
    intro y hy
    simp only [Ψ, Φ, Function.comp_apply]
    rw [pb.right_inv hy.2.2.1, pa.left_inv hy.1.2]
  have hΦΨ : LeftInvOn Φ Ψ V := by
    intro y hy
    simp only [Φ, Ψ, Function.comp_apply]
    rw [pa.right_inv hy.2.1.1, pb.left_inv hy.1.2]
  have hpa_smooth : ContDiffOn ℝ ∞ pa W := by
    intro y hy
    have hfy : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f_a y :=
      hfa.contMDiffAt (hUa.mem_nhds (hWsub hy))
    have hey : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (f_a y) :=
      he_on.contMDiffAt (e.open_source.mem_nhds hy.1.1.2)
    have hcd : ContDiffAt ℝ ∞ (e ∘ f_a) y := (hey.comp y hfy).contDiffAt
    have hev : pa =ᶠ[𝓝 y] (e ∘ f_a) := by
      filter_upwards [pa.open_source.mem_nhds hy.1.2] with w hw
      exact hpa_eq w hw
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  have hpb_smooth : ContDiffOn ℝ ∞ pb V := by
    intro y hy
    have hfy : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ f_b y :=
      hfb.contMDiffAt (hUb.mem_nhds (hVsub hy))
    have hey : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (f_b y) :=
      he_on.contMDiffAt (e.open_source.mem_nhds hy.1.1.2)
    have hcd : ContDiffAt ℝ ∞ (e ∘ f_b) y := (hey.comp y hfy).contDiffAt
    have hev : pb =ᶠ[𝓝 y] (e ∘ f_b) := by
      filter_upwards [pb.open_source.mem_nhds hy.1.2] with w hw
      exact hpb_eq w hw
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  have hΦsmooth : ContDiffOn ℝ ∞ Φ W :=
    hpb_symm.comp hpa_smooth (fun _ hy => hy.2.2.1)
  have hΨsmooth : ContDiffOn ℝ ∞ Ψ V :=
    hpa_symm.comp hpb_smooth (fun _ hy => hy.2.1.1)
  have hlift : ∀ y ∈ W, f_a y = f_b (Φ y) := by
    intro y hy
    have hΦy : Φ y ∈ V := hΦmaps hy
    have he_eq : e (f_a y) = e (f_b (Φ y)) := by
      change (e ∘ f_a) y = (e ∘ f_b) (Φ y)
      rw [← hpa_eq y hy.1.2, ← hpb_eq (Φ y) hΦy.1.2]
      exact (pb.right_inv hy.2.2.1).symm
    exact e.injOn hy.1.1.2 hΦy.1.1.2 he_eq
  have hchain : ∀ y ∈ W, ∀ v, g.deriv p f_a y v = g.deriv p f_b (Φ y) (fderiv ℝ Φ y v) := by
    intro y hy v
    have hev : f_a =ᶠ[𝓝 y] f_b ∘ Φ := by
      filter_upwards [hWopen.mem_nhds hy] with w hw
      exact hlift w hw
    have hfb_diff : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f_b (Φ y) :=
      (hfb.contMDiffAt (hUb.mem_nhds (hVsub (hΦmaps hy)))).mdifferentiableAt (by simp)
    have hΦ_diff : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ y :=
      (hΦsmooth.contDiffAt (hWopen.mem_nhds hy)).contMDiffAt.mdifferentiableAt (by simp)
    unfold G.deriv
    rw [hev.mfderiv_eq, mfderiv_comp y hfb_diff hΦ_diff]
    change (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) f_b (Φ y))
      ((mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) Φ y) v) = _
    rw [mfderiv_eq_fderiv]
    rfl
  exact ⟨W, V, Φ, Ψ, ⟨hOa_mem, hTmem⟩, hWsub, hVsub, hΦz₀,
    ⟨hWopen, hVopen, hΦmaps, hΨmaps, hΨΦ, hΦΨ, hΦsmooth, hΨsmooth⟩, hlift, hchain⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
