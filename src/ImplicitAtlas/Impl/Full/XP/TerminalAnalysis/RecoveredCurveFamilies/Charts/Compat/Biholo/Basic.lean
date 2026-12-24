import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Injective.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.Osgood.Basic

/-!
# The classifying map of a chart is a local biholomorphism

Deligne–Mumford 1969 §1, Proposition (1.5); Pardon (B.1.3).  A holomorphic map which is injective
on an open set of a complex manifold, into a manifold of the same dimension, is a biholomorphism
onto an open image (Osgood's theorem and the analytic inverse function theorem).  Apply this to the
classifying map of a chart on the base, injective near the centre, and then to its lift on the
total spaces, which is injective over the same open set because it is injective on fibres.
-/

noncomputable section
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic

section General

variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [TopologicalSpace N] [ChartedSpace (Fin d → ℂ) N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω N]

/-- Near each point of an open set on which a holomorphic map is injective, the map is a
biholomorphism. -/
theorem local_biholomorphism (f : M → N) {S : Set M} (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω f S) (hinj : Set.InjOn f S)
    {x : M} (hx : x ∈ S) :
    ∃ h : PartialHomeomorph M N, x ∈ h.source ∧ h.source ⊆ S ∧ Set.EqOn (⇑h) f h.source ∧
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω h.symm h.target := by
  let φ := chartAt (Fin d → ℂ) x
  let ψ := chartAt (Fin d → ℂ) (f x)
  let F : (Fin d → ℂ) → (Fin d → ℂ) := fun z => ψ (f (φ.symm z))
  let W : Set (Fin d → ℂ) := φ.target ∩ φ.symm ⁻¹' (S ∩ f ⁻¹' ψ.source)
  have hW : IsOpen W := φ.isOpen_inter_preimage_symm
    (hf.continuousOn.isOpen_inter_preimage hS ψ.open_source)
  have hFω : ContDiffOn ℂ ω F W := by
    apply contMDiffOn_iff_contDiffOn.1
    have h1 : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω φ.symm W :=
      (contMDiffOn_chart_symm (x := x)).mono Set.inter_subset_left
    have h2 : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (f ∘ φ.symm) W :=
      hf.comp h1 (fun z hz => hz.2.1)
    exact (contMDiffOn_chart (x := f x)).comp h2 (fun z hz => hz.2.2)
  have hinjF : Set.InjOn F W := by
    intro a ha b hb hab
    have h1 : f (φ.symm a) = f (φ.symm b) := ψ.injOn ha.2.2 hb.2.2 hab
    have h2 : φ.symm a = φ.symm b := hinj ha.2.1 hb.2.1 h1
    exact φ.symm.injOn ha.1 hb.1 h2
  have hbij : ∀ z ∈ W, Function.Bijective (fderiv ℂ F z) :=
    ImplicitAtlas.Full.DM.Impl.Deformation.osgood d W hW F (hFω.differentiableOn le_top) hinjF
  have hxφ : x ∈ φ.source := mem_chart_source _ x
  have hxW : φ x ∈ W := by
    refine ⟨mem_chart_target _ x, ?_⟩
    rw [Set.mem_preimage, φ.left_inv hxφ]
    exact ⟨hx, mem_chart_source _ (f x)⟩
  obtain ⟨e, hxe, heW, heF, -⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.OsgoodAux.local_inverse hW F (hFω.of_le le_top)
      (φ x) hxW (hbij _ hxW).1
  have hes : ContDiffOn ℂ ω e.symm e.target := by
    intro u hu
    have hz : e.symm u ∈ W := heW (e.map_target hu)
    let A : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
      (LinearEquiv.ofBijective (fderiv ℂ F (e.symm u)).toLinearMap
        (hbij _ hz)).toContinuousLinearEquiv
    have hA : HasFDerivAt e (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (e.symm u) := by
      have hAF : (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) = fderiv ℂ F (e.symm u) := by
        ext v
        rfl
      rw [hAF, heF]
      exact ((hFω.contDiffAt (hW.mem_nhds hz)).differentiableAt le_top).hasFDerivAt
    have hcd : ContDiffAt ℂ ω e (e.symm u) := by
      rw [heF]
      exact hFω.contDiffAt (hW.mem_nhds hz)
    exact (e.contDiffAt_symm hu hA hcd).contDiffWithinAt
  have key : ∀ y ∈ ((φ.trans e).trans ψ.symm).source,
      y ∈ S ∧ ((φ.trans e).trans ψ.symm) y = f y := by
    intro y hy
    rw [PartialHomeomorph.trans_source, PartialHomeomorph.trans_source] at hy
    obtain ⟨⟨hyφ, hye⟩, -⟩ := hy
    have hw : φ y ∈ W := heW hye
    have h1 : φ.symm (φ y) = y := φ.left_inv hyφ
    have h2 : y ∈ S ∩ f ⁻¹' ψ.source := by
      have h := hw.2
      rwa [Set.mem_preimage, h1] at h
    refine ⟨h2.1, ?_⟩
    change ψ.symm (e (φ y)) = f y
    rw [heF]
    change ψ.symm (ψ (f (φ.symm (φ y)))) = f y
    rw [h1]
    exact ψ.left_inv h2.2
  refine ⟨(φ.trans e).trans ψ.symm, ?_, fun y hy => (key y hy).1,
    fun y hy => (key y hy).2, ?_⟩
  · rw [PartialHomeomorph.trans_source, PartialHomeomorph.trans_source]
    refine ⟨⟨hxφ, hxe⟩, ?_⟩
    change e (φ x) ∈ ψ.target
    rw [heF]
    change ψ (f (φ.symm (φ x))) ∈ ψ.target
    rw [φ.left_inv hxφ]
    exact mem_chart_target _ (f x)
  · have ht : ((φ.trans e).trans ψ.symm).target
        = ψ.source ∩ ψ ⁻¹' (e.target ∩ e.symm ⁻¹' φ.target) := by
      rw [PartialHomeomorph.trans_target, PartialHomeomorph.trans_target]
      rfl
    rw [ht]
    have h1 : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω e.symm e.target :=
      contMDiffOn_iff_contDiffOn.2 hes
    have h2 : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (e.symm ∘ ψ)
        (ψ.source ∩ ψ ⁻¹' (e.target ∩ e.symm ⁻¹' φ.target)) :=
      h1.comp ((contMDiffOn_chart (x := f x)).mono Set.inter_subset_left) (fun z hz => hz.2.1)
    exact (contMDiffOn_chart_symm (x := x)).comp h2 (fun z hz => hz.2.2)

/-- A holomorphic map injective on an open set is a biholomorphism of that set onto its image. -/
theorem exists_partialHomeomorph [Nonempty M] (f : M → N) {S : Set M} (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω f S) (hinj : Set.InjOn f S) :
    ∃ h : PartialHomeomorph M N, h.source = S ∧ h.target = f '' S ∧ ⇑h = f ∧
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω h.symm h.target := by
  have himg : ∀ O : Set M, IsOpen O → O ⊆ S → IsOpen (f '' O) := by
    intro O hO hOS
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨h, hxh, -, heq, -⟩ := local_biholomorphism f hS hf hinj (hOS hx)
    refine ⟨h '' (h.source ∩ O), ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz.2, (heq hz.1).symm⟩
    · exact h.isOpen_image_of_subset_source (h.open_source.inter hO) Set.inter_subset_left
    · exact ⟨x, ⟨hxh, hx⟩, heq hxh⟩
  let E : PartialEquiv M N := hinj.toPartialEquiv f S
  have hopen : IsOpenMap (E.source.restrict E) := by
    intro O hO
    have h1 : IsOpen (Subtype.val '' O : Set M) := hS.isOpenMap_subtype_val O hO
    have h2 : E.source.restrict E '' O = f '' (Subtype.val '' O) := by
      rw [← Set.image_comp]
      rfl
    rw [h2]
    refine himg _ h1 ?_
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  let H : PartialHomeomorph M N :=
    PartialHomeomorph.ofContinuousOpenRestrict E hf.continuousOn hopen hS
  refine ⟨H, rfl, rfl, rfl, ?_⟩
  intro y hy
  have hx : H.symm y ∈ S := H.map_target hy
  obtain ⟨h, hxh, hhS, heq, hsm⟩ := local_biholomorphism f hS hf hinj hx
  have hfx : f (H.symm y) = y := H.right_inv hy
  have hyh : y ∈ h.target := by
    have hm := h.map_source hxh
    rwa [heq hxh, hfx] at hm
  have hev : H.symm =ᶠ[𝓝 y] h.symm := by
    filter_upwards [h.open_target.mem_nhds hyh, H.open_target.mem_nhds hy] with z hz hz'
    have h1 : h.symm z ∈ h.source := h.map_target hz
    have h2 : f (h.symm z) = z := by
      rw [← heq h1]
      exact h.right_inv hz
    have h3 : f (H.symm z) = z := H.right_inv hz'
    exact hinj (H.map_target hz') (hhS h1) (h3.trans h2.symm)
  exact ((hsm.contMDiffAt (h.open_target.mem_nhds hyh)).congr_of_eventuallyEq
    hev).contMDiffWithinAt

end General

/-- The classifying map of a chart, and its lift to the total spaces, are biholomorphisms near the
central fibre. -/
theorem local_inverse (g n : ℕ)
    (P : ImplicitAtlas.Full.DM.CurveFamilyData g n) (Q : ImplicitAtlas.Full.DM.CurvePatch g n)
    (hQ : ImplicitAtlas.Full.WT.HolomorphicPatch Q) (b : P.B) (c : Q.B)
    (e : ImplicitAtlas.Full.GW.MarkedCurve.Iso (P.obj b).val (Q.obj c).val)
    (L : ImplicitAtlas.Full.DM.LocalClassification P (Q.toData hQ) b c e) :
    ∃ (gb : PartialHomeomorph Q.B P.B) (w : PartialHomeomorph Q.T P.T),
      c ∈ gb.source ∧ gb.source ⊆ L.U ∧ Set.EqOn (⇑gb) L.f gb.source ∧
      w.source = Q.F.proj ⁻¹' gb.source ∧ w.target = P.F.proj ⁻¹' gb.target ∧
      Set.EqOn (⇑w) L.u w.source ∧
      ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n)
        𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n) ω gb gb.source ∧
      ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n)
        𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n) ω gb.symm gb.target ∧
      ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n)
        𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n) ω w w.source ∧
      ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n)
        𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n) ω w.symm w.target := by
  obtain ⟨V, hV, hcV, hVU, hfV⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Injective.Basic.f_injective_near_c
      g n P Q hQ b c e L
  haveI : Nonempty Q.B := ⟨c⟩
  haveI := (Q.obj c).val.curve.connected
  obtain ⟨x0⟩ : Nonempty (Q.obj c).val.curve.C := inferInstance
  haveI : Nonempty Q.T := ⟨(Q.realise c x0).val⟩
  have hfsm : ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n)
      𝓘(ℂ, ImplicitAtlas.Full.DM.BaseModel g n) ω (show Q.B → P.B from L.f) V :=
    L.holBase.mono hVU
  obtain ⟨gb, hgs, hgt, hgf, hgsm⟩ := exists_partialHomeomorph
    (show Q.B → P.B from L.f) hV hfsm hfV
  have hS : IsOpen (Q.F.proj ⁻¹' V) := hV.preimage Q.F.proj_continuous
  have huS : ContMDiffOn 𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n)
      𝓘(ℂ, ImplicitAtlas.Full.DM.TotalModel g n) ω (show Q.T → P.T from L.u)
      (Q.F.proj ⁻¹' V) :=
    L.holTotal.mono (Set.preimage_mono hVU)
  have huinj : Set.InjOn (show Q.T → P.T from L.u) (Q.F.proj ⁻¹' V) := by
    intro z1 hz1 z2 hz2 h
    have hf12 : L.f (Q.F.proj z1) = L.f (Q.F.proj z2) := by
      have h1 : P.F.proj (L.u z1) = L.f (Q.F.proj z1) := L.over z1 (hVU hz1)
      have h2 : P.F.proj (L.u z2) = L.f (Q.F.proj z2) := L.over z2 (hVU hz2)
      exact h1.symm.trans ((congrArg P.F.proj h).trans h2)
    have ha : Q.F.proj z1 = Q.F.proj z2 := hfV hz1 hz2 hf12
    obtain ⟨i, hi⟩ := L.fibre (Q.F.proj z1) (hVU hz1)
    obtain ⟨x1, hx1⟩ : ∃ x, (Q.realise (Q.F.proj z1) x).val = z1 :=
      ⟨(Q.realise (Q.F.proj z1)).symm ⟨z1, rfl⟩, by rw [Homeomorph.apply_symm_apply]⟩
    obtain ⟨x2, hx2⟩ : ∃ x, (Q.realise (Q.F.proj z1) x).val = z2 :=
      ⟨(Q.realise (Q.F.proj z1)).symm ⟨z2, ha.symm⟩, by rw [Homeomorph.apply_symm_apply]⟩
    have h12 : L.u z1 = (P.realise (L.f (Q.F.proj z1)) (i.hom x1)).val :=
      (congrArg L.u hx1).symm.trans (hi x1)
    have h22 : L.u z2 = (P.realise (L.f (Q.F.proj z1)) (i.hom x2)).val :=
      (congrArg L.u hx2).symm.trans (hi x2)
    have h3 : P.realise (L.f (Q.F.proj z1)) (i.hom x1)
        = P.realise (L.f (Q.F.proj z1)) (i.hom x2) :=
      Subtype.val_injective (h12.symm.trans (h.trans h22))
    have h4 : x1 = x2 := i.hom.injective ((P.realise _).injective h3)
    exact hx1.symm.trans ((congrArg (fun x => (Q.realise (Q.F.proj z1) x).val) h4).trans hx2)
  obtain ⟨w, hws, hwt, hwf, hwsm⟩ := exists_partialHomeomorph
    (show Q.T → P.T from L.u) hS huS huinj
  have htar : (show Q.T → P.T from L.u) '' (Q.F.proj ⁻¹' V)
      = P.F.proj ⁻¹' ((show Q.B → P.B from L.f) '' V) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      have h1 : P.F.proj (L.u z) = L.f (Q.F.proj z) := L.over z (hVU hz)
      exact ⟨Q.F.proj z, hz, h1.symm⟩
    · intro y hy
      obtain ⟨a, ha, hay⟩ := hy
      obtain ⟨i, hi⟩ := L.fibre a (hVU ha)
      have hy' : y ∈ P.F.fibre (L.f a) := hay.symm
      obtain ⟨x, hx⟩ : ∃ x, (P.realise (L.f a) x).val = y :=
        ⟨(P.realise (L.f a)).symm ⟨y, hy'⟩, by rw [Homeomorph.apply_symm_apply]⟩
      refine ⟨(Q.realise a (i.hom.symm x)).val, ?_, ?_⟩
      · have h1 : Q.F.proj (Q.realise a (i.hom.symm x)).val = a := (Q.realise a (i.hom.symm x)).2
        show Q.F.proj (Q.realise a (i.hom.symm x)).val ∈ V
        rw [h1]
        exact ha
      · have h2 : L.u (Q.realise a (i.hom.symm x)).val
            = (P.realise (L.f a) (i.hom (i.hom.symm x))).val := hi (i.hom.symm x)
        rw [Equiv.apply_symm_apply] at h2
        exact h2.trans hx
  refine ⟨gb, w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgsm, ?_, hwsm⟩
  · rw [hgs]
    exact hcV
  · rw [hgs]
    exact hVU
  · intro z _
    rw [hgf]
  · rw [hws, hgs]
  · rw [hwt, hgt, htar]
  · intro z _
    rw [hwf]
  · rw [hgf, hgs]
    exact hfsm
  · rw [hwf, hws]
    exact huS

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic
