import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff

/-!
# Tangent-Bundle Differentiability Lifting Lemmas

Provides reusable manifold-to-normed-space differentiability bridges:
1. Constant-base tangent bundle projection (`differentiableAt_of_mdifferentiableAt_tangent_const_base`).
2. Parallel transport smoothness (`differentiableAt_pt`).
3. Smoothness of `ξ' ↦ ⟨u_map ξ' (φ y₀), mfderiv (u_map ξ') (φ y₀) a⟩` via `tangentMapWithin`
   and a local inverse of the chart `φ`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set Topology Filter Metric
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

private lemma extChartAt_tangent_mk_self {I : Context} (x₀ : I.X) (v₀ v : I.V) :
    letI := I.J.ac.manifold
    extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, v₀⟩ : I.TX) (⟨x₀, v⟩ : I.TX) =
      (extChartAt 𝓘(ℝ, I.V) x₀ x₀, v) := by
  letI := I.J.ac.manifold
  refine Prod.ext rfl ?_
  change tangentCoordChange 𝓘(ℝ, I.V) x₀ x₀ x₀ v = v
  rw [tangentCoordChange_self (mem_extChartAt_source x₀)]

/-- If a map into the tangent bundle `I.TX` has constant basepoint `x₀` and is `MDifferentiableAt`
at `ξ`, then its fiber coordinate `h : E → I.V` is `DifferentiableAt ℝ` at `ξ`. -/
theorem differentiableAt_of_mdifferentiableAt_tangent_const_base {I : Context}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : I.X} {h : E → I.V} {ξ : E}
    (hs : letI := I.J.ac.manifold
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent (fun ξ' => (⟨x₀, h ξ'⟩ : I.TX)) ξ) :
    DifferentiableAt ℝ h ξ := by
  letI := I.J.ac.manifold
  have hd : DifferentiableWithinAt ℝ
      (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, h ξ⟩ : I.TX) ∘
        (fun ξ' => (⟨x₀, h ξ'⟩ : I.TX)) ∘ (extChartAt 𝓘(ℝ, E) ξ).symm)
      (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) ξ ξ) :=
    hs.differentiableWithinAt_writtenInExtChartAt
  rw [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hd
  have hd' : DifferentiableAt ℝ
      (fun ξ' => extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, h ξ⟩ : I.TX) (⟨x₀, h ξ'⟩ : I.TX)) ξ := by
    simpa [extChartAt_model_space_eq_id] using hd
  have h2 : DifferentiableAt ℝ
      (fun ξ' => (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, h ξ⟩ : I.TX) (⟨x₀, h ξ'⟩ : I.TX)).2) ξ :=
    differentiableAt_snd.comp ξ hd'
  have heq : (fun ξ' => (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, h ξ⟩ : I.TX) (⟨x₀, h ξ'⟩ : I.TX)).2) = h := by
    funext ξ'
    rw [extChartAt_tangent_mk_self]
  rwa [heq] at h2

/-- Parallel transport of an `MDifferentiableAt` section `s : E → I.TX` to a fixed basepoint `x₀`
is `DifferentiableAt ℝ` at `ξ` whenever `((s ξ).1, x₀) ∈ g.tube.target`. -/
theorem differentiableAt_pt {I : Context} {g : G I} (hg : g.Good)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → I.TX} {x₀ : I.X} {ξ : E}
    (hs : letI := I.J.ac.manifold
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent s ξ)
    (htgt : ((s ξ).1, x₀) ∈ g.tube.target) :
    DifferentiableAt ℝ (fun ξ' => g.tube.pt (s ξ').1 x₀ (s ξ').2) ξ := by
  letI := I.J.ac.manifold
  have hopen_tgt : IsOpen g.tube.target := hg.2.2.2.1.2.1
  have hpt_smooth : ContMDiffOn (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
      (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
      {t | (t.1.1, t.2) ∈ g.tube.target} := hg.2.2.2.1.2.2.2.2.1
  have hU_open : IsOpen {t : I.TX × I.X | (t.1.1, t.2) ∈ g.tube.target} :=
    hopen_tgt.preimage
      (((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))).comp continuous_fst).prod_mk
        continuous_snd)
  have hpt_md : MDifferentiableAt (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent
      (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX)) (s ξ, x₀) :=
    (hpt_smooth.contMDiffAt (hU_open.mem_nhds htgt)).mdifferentiableAt (by simp)
  have hconst : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, I.V) (fun _ : E => x₀) ξ :=
    mdifferentiableAt_const
  have hpair : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V))
      (fun ξ' => (s ξ', x₀)) ξ := hs.prod_mk hconst
  have hcomp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent
      (fun ξ' => (⟨x₀, g.tube.pt (s ξ').1 x₀ (s ξ').2⟩ : I.TX)) ξ :=
    MDifferentiableAt.comp
      (g := fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
      (f := fun ξ' => (s ξ', x₀)) ξ hpt_md hpair
  exact differentiableAt_of_mdifferentiableAt_tangent_const_base hcomp

/-- A constant-base linear map into `I.TX` is smooth. -/
lemma contMDiff_tangent_const_base_clm {I : Context}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : I.X) (L : E →L[ℝ] I.V) :
    letI := I.J.ac.manifold
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent ∞ (fun v : E => (⟨x₀, L v⟩ : I.TX)) := by
  letI := I.J.ac.manifold
  intro v
  rw [contMDiffAt_iff]
  refine ⟨?_, ?_⟩
  · have htriv : Continuous (fun w : E =>
        Bundle.TotalSpace.mk' I.V x₀
          ((trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀).symm x₀ (L w))) :=
      (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀).continuousOn_symm.comp_continuous
        (continuous_const.prod_mk L.continuous) fun w =>
          ⟨mem_baseSet_trivializationAt I.V _ x₀, mem_univ _⟩
    have hproj : Continuous (fun w : E => (⟨x₀, L w⟩ : I.TX)) := by
      have heq : (fun w : E =>
          Bundle.TotalSpace.mk' I.V x₀
            ((trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀).symm x₀ (L w))) =
          (fun w : E => (⟨x₀, L w⟩ : I.TX)) := by
        funext w
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        have htriv_app : ((trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀) (⟨x₀, L w⟩ : I.TX)).2 = L w := by
          change tangentCoordChange 𝓘(ℝ, I.V) x₀ x₀ x₀ (L w) = L w
          rw [tangentCoordChange_self (mem_extChartAt_source x₀)]
        change (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀).symm x₀ (L w) = L w
        conv_lhs => rw [← htriv_app]
        exact (trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀).symm_apply_apply_mk
          (mem_baseSet_trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀) (L w)
      rwa [heq] at htriv
    exact hproj.continuousAt
  · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
    have heq : (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, L v⟩ : I.TX) ∘
          (fun w : E => (⟨x₀, L w⟩ : I.TX)) ∘ id) =
        fun w : E => (extChartAt 𝓘(ℝ, I.V) x₀ x₀, L w) := by
      funext w
      exact extChartAt_tangent_mk_self x₀ (L v) (L w)
    rw [heq]
    exact contDiffAt_const.prod L.contDiff.contDiffAt

/-- Local inverse of a smooth immersion `φ : PlaneCoord → S` with bijective `mfderiv φ y₀`. -/
lemma exists_local_inverse_chart {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {φ : PlaneCoord → S} {Uφ : Set PlaneCoord} {y₀ : PlaneCoord}
    (hUφ : IsOpen Uφ) (hy₀ : y₀ ∈ Uφ) (hφ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ φ Uφ)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ y₀)) :
    ∃ ψ : S → PlaneCoord,
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ (φ y₀) ∧
      ψ (φ y₀) = y₀ ∧
      ∀ᶠ z in 𝓝 (φ y₀), φ (ψ z) = z := by
  let e := extChartAt 𝓘(ℝ, ℂ) (φ y₀)
  have hφ_at : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ φ y₀ := hφ.contMDiffAt (hUφ.mem_nhds hy₀)
  have hφ_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ y₀ := hφ_at.mdifferentiableAt (by simp)
  have heφ_cd : ContDiffAt ℝ ∞ (e ∘ φ) y₀ := by
    have h := (contMDiffAt_iff.mp hφ_at).2
    simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, range_id, e] using h
  have hL_eq : fderiv ℝ (e ∘ φ) y₀ = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ y₀ := by
    rw [mfderiv, if_pos hφ_md]
    simp [writtenInExtChartAt, extChartAt_model_space_eq_id, range_id, e]
  let L : PlaneCoord ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofBijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ y₀)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hstrict : HasStrictFDerivAt (e ∘ φ) (L : PlaneCoord →L[ℝ] ℂ) y₀ := by
    have h1 := heφ_cd.hasStrictFDerivAt (by simp)
    rwa [hL_eq] at h1
  let ψ_e : ℂ → PlaneCoord := hstrict.localInverse (e ∘ φ) L y₀
  have hψ_e_strict : HasStrictFDerivAt ψ_e (L.symm : ℂ →L[ℝ] PlaneCoord) (e (φ y₀)) :=
    hstrict.to_localInverse
  have hψ_e_eq : ψ_e (e (φ y₀)) = y₀ := hstrict.localInverse_apply_image
  have hright : ∀ᶠ w in 𝓝 (e (φ y₀)), (e ∘ φ) (ψ_e w) = w := hstrict.eventually_right_inverse
  refine ⟨ψ_e ∘ e, ?_, hψ_e_eq, ?_⟩
  · have he_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (φ y₀) :=
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := φ y₀) (n := ∞)).mdifferentiableAt (by simp)
    have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ψ_e (e (φ y₀)) :=
      hψ_e_strict.differentiableAt.mdifferentiableAt
    exact hψ_md.comp (φ y₀) he_md
  · have he_cont : ContinuousAt e (φ y₀) := continuousAt_extChartAt (I := 𝓘(ℝ, ℂ)) (φ y₀)
    have hmem_src : ∀ᶠ z in 𝓝 (φ y₀), z ∈ e.source :=
      extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) (φ y₀)
    have hφψ_src : ∀ᶠ z in 𝓝 (φ y₀), φ (ψ_e (e z)) ∈ e.source := by
      have hcont : ContinuousAt (fun z => φ (ψ_e (e z))) (φ y₀) := by
        have h1 : ContinuousAt (fun z => ψ_e (e z)) (φ y₀) :=
          hψ_e_strict.continuousAt.comp he_cont
        have h2 : ContinuousAt φ (ψ_e (e (φ y₀))) := by
          rw [hψ_e_eq]; exact hφ_md.continuousAt
        exact ContinuousAt.comp (g := φ) (f := fun z => ψ_e (e z)) h2 h1
      exact hcont.preimage_mem_nhds (by rwa [hψ_e_eq])
    filter_upwards [he_cont.preimage_mem_nhds hright, hmem_src, hφψ_src] with z hz hz_src hφ_src
    exact e.injOn hφ_src hz_src hz

/-- Smoothness of `ξ' ↦ ⟨u_map ξ' (φ y₀), mfderiv (u_map ξ') (φ y₀) a⟩` into `I.TX` via
`tangentMapWithin Ψ UΨ` whenever `u_map ξ' (φ y) = Ψ (y, F_vec ξ' y)` near `y₀`. -/
theorem mdifferentiableAt_mfderiv_comp_chart {I : Context}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {φ : PlaneCoord → S} {Uφ : Set PlaneCoord} {y₀ : PlaneCoord}
    (hUφ : IsOpen Uφ) (hy₀ : y₀ ∈ Uφ) (hφ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ φ Uφ)
    (hbij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ y₀))
    {F_vec : E → PlaneCoord → I.R} {Ψ : PlaneCoord × I.R → I.X} {UΨ : Set (PlaneCoord × I.R)}
    {u_map : E → S → I.X} {ξ : E}
    (hUΨ : IsOpen UΨ) (hmemΨ : (y₀, F_vec ξ y₀) ∈ UΨ)
    (hΨ : letI := I.J.ac.manifold
      ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞ Ψ UΨ)
    (hF_y : ∀ᶠ ξ' in 𝓝 ξ, DifferentiableAt ℝ (F_vec ξ') y₀)
    (hF_eval : DifferentiableAt ℝ (fun ξ' => F_vec ξ' y₀) ξ)
    (hF_deriv : ∀ u : PlaneCoord, DifferentiableAt ℝ (fun ξ' => fderiv ℝ (F_vec ξ') y₀ u) ξ)
    (hmatch : ∀ᶠ ξ' in 𝓝 ξ, ∀ᶠ y in 𝓝 y₀, u_map ξ' (φ y) = Ψ (y, F_vec ξ' y))
    (a : ℂ) :
    letI := I.J.ac.manifold
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent
      (fun ξ' => (⟨u_map ξ' (φ y₀), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (u_map ξ') (φ y₀) a⟩ : I.TX)) ξ := by
  letI := I.J.ac.manifold
  obtain ⟨u_a_t, hu_a⟩ := hbij.2 a
  let u_a : PlaneCoord := u_a_t
  obtain ⟨ψ, hψ_md, hψ_eq, hφψ⟩ := exists_local_inverse_chart hUφ hy₀ hφ hbij
  have hφ_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ y₀ :=
    (hφ.contMDiffAt (hUφ.mem_nhds hy₀)).mdifferentiableAt (by simp)
  have hpair_cont : ContinuousAt (fun ξ' => (y₀, F_vec ξ' y₀)) ξ :=
    continuousAt_const.prod hF_eval.continuousAt
  have hmem_ev : ∀ᶠ ξ' in 𝓝 ξ, (y₀, F_vec ξ' y₀) ∈ UΨ :=
    hpair_cont.preimage_mem_nhds (hUΨ.mem_nhds hmemΨ)
  have h_ev_eq :
      (fun ξ' => (⟨u_map ξ' (φ y₀), mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (u_map ξ') (φ y₀) a⟩ : I.TX))
      =ᶠ[𝓝 ξ]
      (fun ξ' => tangentMapWithin 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ UΨ
        (⟨(y₀, F_vec ξ' y₀), (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)⟩ :
          TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R))) := by
    filter_upwards [hF_y, hmatch, hmem_ev] with ξ' hFy hm hmem'
    have hΨ' : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ (y₀, F_vec ξ' y₀) :=
      (hΨ.contMDiffAt (hUΨ.mem_nhds hmem')).mdifferentiableAt (by simp)
    have hval : u_map ξ' (φ y₀) = Ψ (y₀, F_vec ξ' y₀) := hm.self_of_nhds
    have hcomp_eq : (u_map ξ' ∘ φ) =ᶠ[𝓝 y₀] (fun y => Ψ (y, F_vec ξ' y)) := hm
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (u_map ξ') (φ y₀) := by
      have hloc : u_map ξ' =ᶠ[𝓝 (φ y₀)] (fun z => Ψ (ψ z, F_vec ξ' (ψ z))) := by
        have hψ_cont : ContinuousAt ψ (φ y₀) := hψ_md.continuousAt
        have h1 : ∀ᶠ z in 𝓝 (φ y₀), u_map ξ' (φ (ψ z)) = Ψ (ψ z, F_vec ξ' (ψ z)) :=
          hψ_cont.eventually (by rwa [hψ_eq])
        filter_upwards [h1, hφψ] with z hz1 hz2
        rwa [hz2] at hz1
      have h_inner : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord × I.R)
          (fun z => (ψ z, F_vec ξ' (ψ z))) (φ y₀) := by
        rw [mdifferentiableAt_iff]
        have hψ_w : DifferentiableAt ℝ (ψ ∘ (extChartAt 𝓘(ℝ, ℂ) (φ y₀)).symm)
            (extChartAt 𝓘(ℝ, ℂ) (φ y₀) (φ y₀)) := by
          have h := hψ_md.differentiableWithinAt_writtenInExtChartAt
          simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, range_id,
            differentiableWithinAt_univ] using h
        have hF_w : DifferentiableAt ℝ (F_vec ξ' ∘ ψ ∘ (extChartAt 𝓘(ℝ, ℂ) (φ y₀)).symm)
            (extChartAt 𝓘(ℝ, ℂ) (φ y₀) (φ y₀)) := by
          have hFy' : DifferentiableAt ℝ (F_vec ξ')
              ((ψ ∘ (extChartAt 𝓘(ℝ, ℂ) (φ y₀)).symm) (extChartAt 𝓘(ℝ, ℂ) (φ y₀) (φ y₀))) := by
            simp only [Function.comp_apply, PartialEquiv.left_inv _ (mem_extChartAt_source _), hψ_eq]
            exact hFy
          exact hFy'.comp _ hψ_w
        refine ⟨hψ_md.continuousAt.prod (by
            have hFc : ContinuousAt (F_vec ξ') (ψ (φ y₀)) := by rw [hψ_eq]; exact hFy.continuousAt
            exact ContinuousAt.comp (g := F_vec ξ') (f := ψ) hFc hψ_md.continuousAt), ?_⟩
        simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, range_id] using
          (hψ_w.prod hF_w).differentiableWithinAt
      have h_rhs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
          (fun z => Ψ (ψ z, F_vec ξ' (ψ z))) (φ y₀) := by
        have hΨ0 : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ (ψ (φ y₀), F_vec ξ' (ψ (φ y₀))) := by
          rwa [hψ_eq]
        exact hΨ0.comp (φ y₀) h_inner
      exact h_rhs.congr_of_eventuallyEq hloc
    have h_inner_y : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R)
        (fun y => (y, F_vec ξ' y)) y₀ :=
      (differentiableAt_id.prod hFy).mdifferentiableAt
    have hmf : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (u_map ξ') (φ y₀) a =
        mfderivWithin 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ UΨ (y₀, F_vec ξ' y₀)
          (u_a, fderiv ℝ (F_vec ξ') y₀ u_a) := by
      rw [mfderivWithin_eq_mfderiv (hUΨ.uniqueMDiffWithinAt hmem') hΨ']
      rw [← hu_a]
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (u_map ξ') (φ y₀)) ((mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ y₀) u_a) = _
      rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp y₀ hu_md hφ_md]
      rw [hcomp_eq.mfderiv_eq]
      have hcomp2 := mfderiv_comp y₀ hΨ' h_inner_y
      change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (Ψ ∘ fun y => (y, F_vec ξ' y)) y₀ u_a = _
      rw [hcomp2]
      simp only [ContinuousLinearMap.comp_apply]
      apply congrArg (mfderiv 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ (y₀, F_vec ξ' y₀))
      rw [mfderiv_eq_fderiv]
      have hfd : HasFDerivAt (fun y => (y, F_vec ξ' y))
          ((ContinuousLinearMap.id ℝ PlaneCoord).prod (fderiv ℝ (F_vec ξ') y₀)) y₀ :=
        (hasFDerivAt_id y₀).prod hFy.hasFDerivAt
      rw [hfd.fderiv]
      rfl
    refine Bundle.TotalSpace.ext hval (heq_of_eq ?_)
    exact hmf
  have htm_on : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R).tangent 𝓘(ℝ, I.V).tangent ∞
      (tangentMapWithin 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ UΨ)
      (Bundle.TotalSpace.proj ⁻¹' UΨ) := by
    have h := hΨ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hUΨ.uniqueMDiffOn
    simpa using h
  have htm_open : IsOpen (Bundle.TotalSpace.proj ⁻¹' UΨ :
      Set (TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R))) :=
    hUΨ.preimage (FiberBundle.continuous_proj (PlaneCoord × I.R)
      (TangentSpace 𝓘(ℝ, PlaneCoord × I.R)))
  let p₀ : TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R) :=
    ⟨(y₀, F_vec ξ y₀), (u_a, fderiv ℝ (F_vec ξ) y₀ u_a)⟩
  have htm : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R).tangent 𝓘(ℝ, I.V).tangent
      (tangentMapWithin 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ UΨ) p₀ :=
    (htm_on.contMDiffAt (htm_open.mem_nhds hmemΨ)).mdifferentiableAt (by simp)
  have hsec : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, PlaneCoord × I.R).tangent
      (fun ξ' => (⟨(y₀, F_vec ξ' y₀), (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)⟩ :
        TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R))) ξ := by
    rw [mdifferentiableAt_iff]
    let tr := trivializationAt (PlaneCoord × I.R) (TangentSpace 𝓘(ℝ, PlaneCoord × I.R)) p₀.1
    have h1 : DifferentiableAt ℝ (fun ξ' => (y₀, F_vec ξ' y₀)) ξ := (differentiableAt_const y₀).prod hF_eval
    have h2 : DifferentiableAt ℝ (fun ξ' => (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)) ξ :=
      (differentiableAt_const u_a).prod (hF_deriv u_a)
    refine ⟨?_, ?_⟩
    · have hmem : ((y₀, F_vec ξ y₀), (u_a, fderiv ℝ (F_vec ξ) y₀ u_a)) ∈ tr.target := ⟨mem_univ _, mem_univ _⟩
      have hcont_symm : ContinuousAt (fun ξ' => Bundle.TotalSpace.mk' (PlaneCoord × I.R)
          (y₀, F_vec ξ' y₀) (tr.symm (y₀, F_vec ξ' y₀) (u_a, fderiv ℝ (F_vec ξ') y₀ u_a))) ξ :=
        ContinuousAt.comp (g := fun z : (PlaneCoord × I.R) × (PlaneCoord × I.R) =>
            Bundle.TotalSpace.mk' (PlaneCoord × I.R) z.1 (tr.symm z.1 z.2))
          (f := fun ξ' => ((y₀, F_vec ξ' y₀), (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)))
          (tr.continuousOn_symm.continuousAt (tr.open_target.mem_nhds hmem)) (h1.continuousAt.prod h2.continuousAt)
      have heq_symm : (fun ξ' => Bundle.TotalSpace.mk' (PlaneCoord × I.R) (y₀, F_vec ξ' y₀)
            (tr.symm (y₀, F_vec ξ' y₀) (u_a, fderiv ℝ (F_vec ξ') y₀ u_a))) =
          (fun ξ' => (⟨(y₀, F_vec ξ' y₀), (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)⟩ :
            TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R))) := by
        funext ξ'; refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        have htriv_app : (tr (⟨(y₀, F_vec ξ' y₀), (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)⟩ :
            TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R))).2 = (u_a, fderiv ℝ (F_vec ξ') y₀ u_a) := by
          change tangentCoordChange 𝓘(ℝ, PlaneCoord × I.R) (y₀, F_vec ξ' y₀) (y₀, F_vec ξ y₀) (y₀, F_vec ξ' y₀)
                (u_a, fderiv ℝ (F_vec ξ') y₀ u_a) = _
          simp [tangentCoordChange, extChartAt_model_space_eq_id]
        change tr.symm (y₀, F_vec ξ' y₀) (u_a, fderiv ℝ (F_vec ξ') y₀ u_a) = _
        conv_lhs => rw [← htriv_app]
        exact tr.symm_apply_apply_mk (mem_univ _) (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)
      rwa [heq_symm] at hcont_symm
    · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ]
      have heq_chart : (extChartAt 𝓘(ℝ, PlaneCoord × I.R).tangent p₀ ∘
          (fun ξ' => (⟨(y₀, F_vec ξ' y₀), (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)⟩ :
            TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R))) ∘ id) =
          (fun ξ' => ((y₀, F_vec ξ' y₀), (u_a, fderiv ℝ (F_vec ξ') y₀ u_a))) := by
        funext ξ'; refine Prod.ext rfl ?_
        change tangentCoordChange 𝓘(ℝ, PlaneCoord × I.R) (y₀, F_vec ξ' y₀) (y₀, F_vec ξ y₀) (y₀, F_vec ξ' y₀)
              (u_a, fderiv ℝ (F_vec ξ') y₀ u_a) = _
        simp [tangentCoordChange, extChartAt_model_space_eq_id]
      rw [heq_chart]; exact h1.prod h2
  have hcomp_tm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, I.V).tangent
      (fun ξ' => tangentMapWithin 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ UΨ
        (⟨(y₀, F_vec ξ' y₀), (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)⟩ :
          TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R))) ξ :=
    MDifferentiableAt.comp
      (g := tangentMapWithin 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) Ψ UΨ)
      (f := fun ξ' => (⟨(y₀, F_vec ξ' y₀), (u_a, fderiv ℝ (F_vec ξ') y₀ u_a)⟩ :
        TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R)))
      ξ htm hsec
  exact hcomp_tm.congr_of_eventuallyEq h_ev_eq

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
end
