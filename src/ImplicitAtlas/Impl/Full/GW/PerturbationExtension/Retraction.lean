import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.FibreData
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth local retractions along the central fibre (Pardon Lemma 9.2.9)

Given a coordinate chart `coord` of the normalizing surface `a.domain.curve.N` around `z₀`,
constructs a smooth local map `r_loc : F.C → PlaneCoord` near `φ (ν z₀)` such that
`r_loc (φ (ν z)) = coord z` for `z` near `z₀`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {J : TameJ W} {β : H₂ X} {g n r : ℕ}

/-- Any injective linear map between finite-dimensional real spaces admits a continuous left inverse. -/
private theorem exists_left_inverse {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (hL : Function.Injective L) :
    ∃ π : E₂ →L[ℝ] E₁, π.comp L = ContinuousLinearMap.id ℝ E₁ := by
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hL)
  refine ⟨π₀.toContinuousLinearMap, ContinuousLinearMap.ext fun v => ?_⟩
  exact LinearMap.congr_fun hπ₀ v

/-- Smooth local inverse for a `C^∞` map with identity derivative at `a`. -/
private theorem smooth_local_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → E) (a : E)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ E) a)
    (hsm : ∀ᶠ z in 𝓝 a, ContDiffAt ℝ ∞ f z) :
    ∃ e : PartialHomeomorph E E, a ∈ e.source ∧ (⇑e = f) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hfa := hsm.self_of_nhds
  have hstrict : HasStrictFDerivAt f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) a := by
    have h := hfa.hasStrictFDerivAt (by norm_num)
    rwa [hd.fderiv] at h
  let e := hstrict.toPartialHomeomorph f
  have he : ⇑e = f := hstrict.toPartialHomeomorph_coe
  have ha : a ∈ e.source := hstrict.mem_toPartialHomeomorph_source
  have hc : ContinuousAt (fderiv ℝ f) a := (hfa.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hi : ∀ᶠ z in 𝓝 a, Function.Injective (fderiv ℝ f z) :=
    hc.preimage_mem_nhds ((ContinuousLinearMap.isOpen_injective (𝕜 := ℝ)).mem_nhds
      (by rw [hd.fderiv]; exact Function.injective_id))
  obtain ⟨U, hU, hUo, haU⟩ := mem_nhds_iff.mp (hsm.and hi)
  let e' := e.restrOpen U hUo
  have he' : e'.source = e.source ∩ U := e.restrOpen_source U hUo
  refine ⟨e', by rw [he']; exact ⟨ha, haU⟩, he, ?_⟩
  intro y hy
  have hz : e'.symm y ∈ e'.source := e'.map_target hy
  obtain ⟨hs, hinj⟩ := hU (he' ▸ hz).2
  have hsurj : Function.Surjective (fderiv ℝ f (e'.symm y)).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  let D : E ≃L[ℝ] E := (LinearEquiv.ofBijective (fderiv ℝ f (e'.symm y)).toLinearMap
    ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hD : HasFDerivAt f (D : E →L[ℝ] E) (e'.symm y) :=
    (hs.differentiableAt (by norm_num)).hasFDerivAt
  have hh : ⇑e' = f := he
  exact (e'.contDiffAt_symm hy (hh ▸ hD) (hh ▸ hs)).contDiffWithinAt

/-- Smooth local retraction `r_loc : F.C → PlaneCoord` near `fd.liftMap z₀` matching `coord` along
`fd.liftMap`. -/
theorem exists_local_retraction {a : StableMap J β g n} {D : IncidenceDivisor V X}
    {F : ThickeningFamily g n r} {φ : a.domain.curve.C → F.C}
    (fd : FibreData a D F φ)
    (coord : PartialHomeomorph a.domain.curve.N EL.PlaneCoord)
    (hcoord_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) ∞ coord coord.source)
    (hcoord_inv : ContMDiffOn 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ coord.symm coord.target)
    (core : Set EL.PlaneCoord) (hcore_open : IsOpen core) (hcore_sub : core ⊆ coord.target)
    (z₀ : a.domain.curve.N) (hz₀_src : z₀ ∈ coord.source) (hz₀_core : coord z₀ ∈ core) :
    ∃ (W_C : Set F.C) (V_N : Set a.domain.curve.N) (r_loc : F.C → EL.PlaneCoord),
      IsOpen W_C ∧ fd.liftMap z₀ ∈ W_C ∧
      IsOpen V_N ∧ z₀ ∈ V_N ∧
      ContMDiffOn 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, EL.PlaneCoord) ∞ r_loc W_C ∧
      (∀ c ∈ W_C, r_loc c ∈ core) ∧
      (∀ z ∈ V_N, z ∈ coord.source ∧ coord z ∈ core ∧
        fd.liftMap z ∈ W_C ∧ r_loc (fd.liftMap z) = coord z) := by
  let IC := 𝓘(ℝ, TotalModel g (n + r))
  letI : IsManifold IC ∞ F.C := F.geom.total
  let c₀ : F.C := fd.liftMap z₀
  let y₀ : EL.PlaneCoord := coord z₀
  let ch := chartAt (TotalModel g (n + r)) c₀
  have hc₀_ch : c₀ ∈ ch.source := mem_chart_source _ c₀
  have hy₀_tgt : y₀ ∈ coord.target := hcore_sub hz₀_core
  let f_loc : EL.PlaneCoord → TotalModel g (n + r) := fun y => ch (fd.liftMap (coord.symm y))
  have hf_loc_sm : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ f_loc y := by
    have hU_open : IsOpen (coord.target ∩ coord.symm ⁻¹' (fd.liftMap ⁻¹' ch.source)) :=
      coord.continuousOn_symm.isOpen_inter_preimage coord.open_target
        (ch.open_source.preimage fd.liftMap_smooth.continuous)
    have hy₀_U : y₀ ∈ coord.target ∩ coord.symm ⁻¹' (fd.liftMap ⁻¹' ch.source) :=
      ⟨hy₀_tgt, by change fd.liftMap (coord.symm (coord z₀)) ∈ ch.source; rw [coord.left_inv hz₀_src]; exact hc₀_ch⟩
    filter_upwards [hU_open.mem_nhds hy₀_U] with y hy
    have h1 : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) ∞ coord.symm y :=
      hcoord_inv.contMDiffAt (coord.open_target.mem_nhds hy.1)
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) IC ∞ fd.liftMap (coord.symm y) :=
      fd.liftMap_smooth.contMDiffAt
    have h3 : ContMDiffAt IC IC ∞ ch (fd.liftMap (coord.symm y)) :=
      contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds hy.2)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp y (h2.comp y h1))
  have hL_inj : Function.Injective (fderiv ℝ f_loc y₀) := by
    have hsymm_y₀ : coord.symm y₀ = z₀ := coord.left_inv hz₀_src
    have hmem_ch : fd.liftMap (coord.symm y₀) ∈ ch.source := by rw [hsymm_y₀]; exact hc₀_ch
    have hd1 : MDifferentiableAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) coord.symm y₀ :=
      (hcoord_inv.contMDiffAt (coord.open_target.mem_nhds hy₀_tgt)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) IC fd.liftMap (coord.symm y₀) :=
      fd.liftMap_smooth.mdifferentiableAt (by simp)
    have hd3 : MDifferentiableAt IC IC ch (fd.liftMap (coord.symm y₀)) :=
      ((contMDiffOn_chart (n := ∞)).contMDiffAt (ch.open_source.mem_nhds hmem_ch)).mdifferentiableAt (by simp)
    have hmf : mfderiv 𝓘(ℝ, EL.PlaneCoord) IC f_loc y₀ = fderiv ℝ f_loc y₀ := mfderiv_eq_fderiv
    rw [← hmf]
    have hcomp1 := mfderiv_comp (I := 𝓘(ℝ, EL.PlaneCoord)) (I' := IC) (I'' := IC) y₀
      hd3 (hd2.comp y₀ hd1)
    have hcomp2 := mfderiv_comp (I := 𝓘(ℝ, EL.PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := IC) y₀ hd2 hd1
    change Function.Injective (mfderiv 𝓘(ℝ, EL.PlaneCoord) IC (ch ∘ (fd.liftMap ∘ coord.symm)) y₀)
    rw [hcomp1, hcomp2]
    have h1_inj : Function.Injective (mfderiv 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, ℂ) coord.symm y₀) := by
      intro u₁ u₂ hu
      have hcc := mfderiv_comp y₀
        ((hcoord_sm.contMDiffAt (coord.open_source.mem_nhds
          (by rw [hsymm_y₀]; exact hz₀_src))).mdifferentiableAt (by simp)) hd1
      have hev : (coord ∘ coord.symm) =ᶠ[𝓝 y₀] id := by
        filter_upwards [coord.open_target.mem_nhds hy₀_tgt] with y hy
        exact coord.right_inv hy
      rw [hev.mfderiv_eq, mfderiv_id] at hcc
      have e1 := congrArg (fun L => L u₁) hcc
      have e2 := congrArg (fun L => L u₂) hcc
      exact e1.trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) coord (coord.symm y₀)) hu).trans e2.symm)
    have h2_inj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) IC fd.liftMap (coord.symm y₀)) :=
      fd.liftMap_immersion (coord.symm y₀)
    have h3_inj : Function.Injective (mfderiv IC IC ch (fd.liftMap (coord.symm y₀))) := by
      intro w₁ w₂ hw
      have hcs : MDifferentiableAt IC IC ch.symm (ch (fd.liftMap (coord.symm y₀))) :=
        ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
          (ch.open_target.mem_nhds (ch.map_source hmem_ch))).mdifferentiableAt (by simp)
      have hcc := mfderiv_comp (fd.liftMap (coord.symm y₀)) hcs hd3
      have hev : (ch.symm ∘ ch) =ᶠ[𝓝 (fd.liftMap (coord.symm y₀))] id := by
        filter_upwards [ch.open_source.mem_nhds hmem_ch] with q hq
        exact ch.left_inv hq
      rw [hev.mfderiv_eq, mfderiv_id] at hcc
      have e1 := congrArg (fun L => L w₁) hcc
      have e2 := congrArg (fun L => L w₂) hcc
      exact e1.trans ((congrArg (mfderiv IC IC ch.symm (ch (fd.liftMap (coord.symm y₀)))) hw).trans e2.symm)
    exact h3_inj.comp (h2_inj.comp h1_inj)
  obtain ⟨π, hπ⟩ := exists_left_inverse (fderiv ℝ f_loc y₀) hL_inj
  let α : EL.PlaneCoord → EL.PlaneCoord := fun y => π (f_loc y)
  have hα_deriv : HasFDerivAt α (ContinuousLinearMap.id ℝ EL.PlaneCoord) y₀ := by
    have hf_d : HasFDerivAt f_loc (fderiv ℝ f_loc y₀) y₀ :=
      (hf_loc_sm.self_of_nhds.differentiableAt (by norm_num)).hasFDerivAt
    have hcomp := π.hasFDerivAt.comp y₀ hf_d
    rwa [hπ] at hcomp
  have hα_sm : ∀ᶠ y in 𝓝 y₀, ContDiffAt ℝ ∞ α y := by
    filter_upwards [hf_loc_sm] with y hy
    exact π.contDiff.contDiffAt.comp y hy
  obtain ⟨e, hy₀_e, he_coe, he_symm⟩ := smooth_local_inv α y₀ hα_deriv hα_sm
  let r_loc : F.C → EL.PlaneCoord := fun c => e.symm (π (ch c))
  let W_C : Set F.C := ch.source ∩ (fun c => π (ch c)) ⁻¹' (e.target ∩ e.symm ⁻¹' core)
  have hT_open : IsOpen (e.target ∩ e.symm ⁻¹' core) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hcore_open
  have hW_open : IsOpen W_C :=
    (π.continuous.comp_continuousOn ch.continuousOn).isOpen_inter_preimage ch.open_source hT_open
  have hπc₀ : π (ch c₀) = e y₀ := by
    rw [he_coe]
    change π (ch c₀) = π (ch (fd.liftMap (coord.symm (coord z₀))))
    rw [coord.left_inv hz₀_src]
  have hc₀_W : c₀ ∈ W_C := by
    refine ⟨hc₀_ch, ?_, ?_⟩
    · show π (ch c₀) ∈ e.target; rw [hπc₀]; exact e.map_source hy₀_e
    · show e.symm (π (ch c₀)) ∈ core
      rw [hπc₀, e.left_inv hy₀_e]
      exact hz₀_core
  let V_N : Set a.domain.curve.N :=
    coord.source ∩ coord ⁻¹' (core ∩ e.source) ∩ fd.liftMap ⁻¹' W_C
  have hV_open : IsOpen V_N :=
    (coord.continuousOn.isOpen_inter_preimage coord.open_source (hcore_open.inter e.open_source)).inter
      (hW_open.preimage fd.liftMap_smooth.continuous)
  have hz₀_V : z₀ ∈ V_N := ⟨⟨hz₀_src, hz₀_core, hy₀_e⟩, hc₀_W⟩
  refine ⟨W_C, V_N, r_loc, hW_open, hc₀_W, hV_open, hz₀_V, ?_, ?_, ?_⟩
  · intro c hc
    have h1 : ContMDiffAt IC IC ∞ ch c := contMDiffOn_chart.contMDiffAt (ch.open_source.mem_nhds hc.1)
    have h2 : ContMDiffAt IC 𝓘(ℝ, EL.PlaneCoord) ∞ (fun q => π (ch q)) c :=
      π.contDiff.contMDiff.contMDiffAt.comp c h1
    have h3 : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord) 𝓘(ℝ, EL.PlaneCoord) ∞ e.symm (π (ch c)) :=
      (he_symm.contDiffAt (e.open_target.mem_nhds hc.2.1)).contMDiffAt
    exact (h3.comp c h2).contMDiffWithinAt
  · intro c hc
    exact hc.2.2
  · intro z hz
    refine ⟨hz.1.1, hz.1.2.1, hz.2, ?_⟩
    show e.symm (π (ch (fd.liftMap z))) = coord z
    have hαz : π (ch (fd.liftMap z)) = e (coord z) := by
      rw [he_coe]
      change π (ch (fd.liftMap z)) = π (ch (fd.liftMap (coord.symm (coord z))))
      rw [coord.left_inv hz.1.1]
    rw [hαz, e.left_inv hz.1.2.2]

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
