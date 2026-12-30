import ImplicitAtlas.Specs.Full.AN.Floer.HamiltonianSimplex

/-!
# Smooth manifold structure on the unit time circle `TimeCircle`

Provides a self-contained smooth `1`-manifold structure on a wrapper `TimeCircle` around
`AN.FloerTime = AddCircle (1 : ℝ)` using two open interval charts `(-1/2, 1/2)` and `(0, 1)`.
Every transition map and every chart representation of the covering projection `ℝ → TimeCircle`
is locally a constant translation `t ↦ t + k`, so `tangentCoordChange` is identically `id` and
`proj : ℝ → TimeCircle` has `HasMFDerivAt` equal to `id` everywhere.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow

open ImplicitAtlas.Full

/-- A wrapper around `AN.FloerTime = AddCircle (1 : ℝ)` carrying a clean smooth manifold structure
without interfering with Mathlib instances on `AddCircle`. -/
@[ext]
structure TimeCircle where
  val : AN.FloerTime

namespace TimeCircle

instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

instance : TopologicalSpace TimeCircle :=
  TopologicalSpace.induced TimeCircle.val inferInstance

/-- Canonical homeomorphism between `TimeCircle` and `AN.FloerTime = AddCircle (1 : ℝ)`. -/
def homeomorph : TimeCircle ≃ₜ AN.FloerTime where
  toFun := TimeCircle.val
  invFun := TimeCircle.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : CompactSpace TimeCircle :=
  homeomorph.symm.compactSpace

instance : T2Space TimeCircle :=
  homeomorph.isEmbedding.t2Space

/-- Covering projection `ℝ → TimeCircle`. -/
def proj (t : ℝ) : TimeCircle :=
  ⟨(t : AN.FloerTime)⟩

theorem continuous_proj : Continuous proj :=
  homeomorph.symm.continuous.comp (QuotientAddGroup.continuous_mk)

theorem isOpenMap_proj : IsOpenMap proj :=
  homeomorph.symm.isOpenMap.comp QuotientAddGroup.isOpenMap_coe

theorem proj_add_int (t : ℝ) (n : ℤ) : proj (t + n) = proj t := by
  ext
  change ((t + (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ))
  rw [QuotientAddGroup.mk_add]
  have h0 : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    simp [zsmul_eq_mul]
  rw [h0, add_zero]

theorem proj_add_one (t : ℝ) : proj (t + 1) = proj t := by
  simpa using proj_add_int t 1

/-- Open interval chart `(a, a + 1) ≃ TimeCircle \ {proj a}`. -/
def chartIoo (a : ℝ) : PartialHomeomorph TimeCircle ℝ where
  toFun θ := (AddCircle.equivIco (1 : ℝ) a θ.val).val
  invFun := proj
  source := {θ : TimeCircle | θ.val ≠ (a : AN.FloerTime)}
  target := Ioo a (a + 1)
  map_source' θ hθ := by
    have hmem := (AddCircle.equivIco (1 : ℝ) a θ.val).property
    refine ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
    intro heq
    dsimp only at heq
    apply hθ
    have hsym := (AddCircle.equivIco (1 : ℝ) a).symm_apply_apply θ.val
    change ((AddCircle.equivIco (1 : ℝ) a θ.val).val : AN.FloerTime) = θ.val at hsym
    rw [← heq] at hsym
    exact hsym.symm
  map_target' t ht := by
    change (t : AN.FloerTime) ≠ (a : AN.FloerTime)
    intro heq
    have ht' : t ∈ Ico a (a + 1) := Ioo_subset_Ico_self ht
    have ha' : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
    have h1 : AddCircle.equivIco (1 : ℝ) a (t : AN.FloerTime) = ⟨t, ht'⟩ :=
      (AddCircle.equivIco (1 : ℝ) a).apply_symm_apply ⟨t, ht'⟩
    have h2 : AddCircle.equivIco (1 : ℝ) a (a : AN.FloerTime) = ⟨a, ha'⟩ :=
      (AddCircle.equivIco (1 : ℝ) a).apply_symm_apply ⟨a, ha'⟩
    rw [heq, h2] at h1
    exact ht.1.ne (congrArg Subtype.val h1)
  left_inv' θ _ := by
    ext
    exact (AddCircle.equivIco (1 : ℝ) a).symm_apply_apply θ.val
  right_inv' t ht := by
    have ht' : t ∈ Ico a (a + 1) := Ioo_subset_Ico_self ht
    exact congrArg Subtype.val ((AddCircle.equivIco (1 : ℝ) a).apply_symm_apply ⟨t, ht'⟩)
  open_source := by
    have hclosed : IsClosed ({(a : AN.FloerTime)} : Set AN.FloerTime) := isClosed_singleton
    exact hclosed.isOpen_compl.preimage homeomorph.continuous
  open_target := isOpen_Ioo
  continuousOn_toFun := by
    have hopen : IsOpen {θ : TimeCircle | θ.val ≠ (a : AN.FloerTime)} :=
      (isClosed_singleton (x := (a : AN.FloerTime))).isOpen_compl.preimage homeomorph.continuous
    rw [continuousOn_open_iff hopen]
    intro U hU
    have hset :
        {θ : TimeCircle | θ.val ≠ (a : AN.FloerTime)} ∩
          (fun θ : TimeCircle => (AddCircle.equivIco (1 : ℝ) a θ.val).val) ⁻¹' U =
        proj '' (U ∩ Ioo a (a + 1)) := by
      ext θ
      constructor
      · rintro ⟨hθ, hUθ⟩
        set t := (AddCircle.equivIco (1 : ℝ) a θ.val).val
        have hmem := (AddCircle.equivIco (1 : ℝ) a θ.val).property
        have hlt : a < t := lt_of_le_of_ne hmem.1 fun heq => hθ <| by
          have hsym := (AddCircle.equivIco (1 : ℝ) a).symm_apply_apply θ.val
          change (t : AN.FloerTime) = θ.val at hsym
          rw [← heq] at hsym
          exact hsym.symm
        refine ⟨t, ⟨hUθ, hlt, hmem.2⟩, ?_⟩
        ext
        exact (AddCircle.equivIco (1 : ℝ) a).symm_apply_apply θ.val
      · rintro ⟨t, ⟨htU, hta, htb⟩, rfl⟩
        have ht' : t ∈ Ico a (a + 1) := ⟨hta.le, htb⟩
        have hval : (AddCircle.equivIco (1 : ℝ) a (t : AN.FloerTime)).val = t :=
          congrArg Subtype.val ((AddCircle.equivIco (1 : ℝ) a).apply_symm_apply ⟨t, ht'⟩)
        refine ⟨?_, ?_⟩
        · intro heq
          change (t : AN.FloerTime) = (a : AN.FloerTime) at heq
          have ha' : a ∈ Ico a (a + 1) := ⟨le_rfl, by linarith⟩
          have h2 : (AddCircle.equivIco (1 : ℝ) a (a : AN.FloerTime)).val = a :=
            congrArg Subtype.val ((AddCircle.equivIco (1 : ℝ) a).apply_symm_apply ⟨a, ha'⟩)
          rw [heq, h2] at hval
          exact hta.ne hval
        · simpa [Set.mem_preimage, proj, hval] using htU
    rw [hset]
    exact isOpenMap_proj _ (hU.inter isOpen_Ioo)
  continuousOn_invFun := continuous_proj.continuousOn

theorem chartIoo_proj_eventuallyEq (a t₀ : ℝ) (hmem : proj t₀ ∈ (chartIoo a).source) :
    ∃ k : ℝ, (k : AN.FloerTime) = 0 ∧
      (fun t => chartIoo a (proj t)) =ᶠ[𝓝 t₀] (fun t => t + k) := by
  set s₀ := chartIoo a (proj t₀)
  set k := s₀ - t₀
  have hs₀ : s₀ ∈ Ioo a (a + 1) := (chartIoo a).map_source hmem
  have hproj_eq : (s₀ : AN.FloerTime) = (t₀ : AN.FloerTime) := by
    have h := (chartIoo a).left_inv hmem
    exact congrArg TimeCircle.val h
  have hk0 : (k : AN.FloerTime) = 0 := by
    change ((s₀ - t₀ : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [QuotientAddGroup.mk_sub, hproj_eq, sub_self]
  refine ⟨k, hk0, ?_⟩
  have hopen : IsOpen ((fun t : ℝ => t + k) ⁻¹' Ioo a (a + 1)) :=
    isOpen_Ioo.preimage (continuous_id.add continuous_const)
  have ht₀ : t₀ ∈ (fun t : ℝ => t + k) ⁻¹' Ioo a (a + 1) := by
    change t₀ + (s₀ - t₀) ∈ Ioo a (a + 1)
    rwa [add_sub_cancel]
  filter_upwards [hopen.mem_nhds ht₀] with t ht
  have heq : proj t = proj (t + k) := by
    ext
    change (t : AddCircle (1 : ℝ)) = ((t + k : ℝ) : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.mk_add, hk0, add_zero]
  rw [heq]
  exact (chartIoo a).right_inv ht

theorem chartIoo_transition_eventuallyEq (a b t₀ : ℝ)
    (ht₀ : t₀ ∈ ((chartIoo a).symm.trans (chartIoo b)).source) :
    ∃ k : ℝ, (fun t => chartIoo b ((chartIoo a).symm t)) =ᶠ[𝓝 t₀] (fun t => t + k) := by
  have hmem : proj t₀ ∈ (chartIoo b).source := ht₀.2
  obtain ⟨k, _, hev⟩ := chartIoo_proj_eventuallyEq b t₀ hmem
  exact ⟨k, hev⟩

theorem chartIoo_mem_contDiffGroupoid (a b : ℝ) :
    (chartIoo a).symm.trans (chartIoo b) ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℝ) := by
  constructor
  · intro t₀ ht₀
    have ht₀' : t₀ ∈ ((chartIoo a).symm.trans (chartIoo b)).source := ht₀.1
    obtain ⟨k, hev⟩ := chartIoo_transition_eventuallyEq a b t₀ ht₀'
    have hcd : ContDiffAt ℝ ∞ (fun t : ℝ => t + k) t₀ :=
      (contDiff_id.add contDiff_const).contDiffAt
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro t₀ ht₀
    have ht₀' : t₀ ∈ ((chartIoo b).symm.trans (chartIoo a)).source := ht₀.1
    obtain ⟨k, hev⟩ := chartIoo_transition_eventuallyEq b a t₀ ht₀'
    have hcd : ContDiffAt ℝ ∞ (fun t : ℝ => t + k) t₀ :=
      (contDiff_id.add contDiff_const).contDiffAt
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

instance : ChartedSpace ℝ TimeCircle where
  atlas := {chartIoo (-1 / 2 : ℝ), chartIoo (0 : ℝ)}
  chartAt θ := if θ.val = (0 : AN.FloerTime) then chartIoo (-1 / 2 : ℝ) else chartIoo (0 : ℝ)
  mem_chart_source θ := by
    by_cases h0 : θ.val = (0 : AN.FloerTime)
    · simp only [if_pos h0]
      change θ.val ≠ ((-1 / 2 : ℝ) : AN.FloerTime)
      rw [h0]
      intro heq
      have h0mem : (0 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨by norm_num, by norm_num⟩
      have hm : (-1 / 2 : ℝ) ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := ⟨le_rfl, by norm_num⟩
      have h1 : AddCircle.equivIco (1 : ℝ) (-1 / 2) ((0 : ℝ) : AN.FloerTime) = ⟨0, h0mem⟩ :=
        (AddCircle.equivIco (1 : ℝ) (-1 / 2)).apply_symm_apply ⟨0, h0mem⟩
      have h2 : AddCircle.equivIco (1 : ℝ) (-1 / 2) ((-1 / 2 : ℝ) : AN.FloerTime) = ⟨-1 / 2, hm⟩ :=
        (AddCircle.equivIco (1 : ℝ) (-1 / 2)).apply_symm_apply ⟨-1 / 2, hm⟩
      have h0' : ((0 : ℝ) : AN.FloerTime) = (0 : AN.FloerTime) := rfl
      rw [h0', heq] at h1
      rw [h2] at h1
      have hval : (-1 / 2 : ℝ) = 0 := congrArg Subtype.val h1
      norm_num at hval
    · simp only [if_neg h0]
      exact h0
  chart_mem_atlas θ := by
    by_cases h0 : θ.val = (0 : AN.FloerTime) <;> simp [h0]

instance : IsManifold 𝓘(ℝ, ℝ) ∞ TimeCircle where
  compatible := by
    rintro e₁ e₂ he₁ he₂
    simp only [atlas, mem_insert_iff, mem_singleton_iff] at he₁ he₂
    rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
      exact chartIoo_mem_contDiffGroupoid _ _

theorem chartAt_eq_chartIoo (θ : TimeCircle) :
    ∃ a : ℝ, chartAt ℝ θ = chartIoo a := by
  by_cases h0 : θ.val = (0 : AN.FloerTime)
  · refine ⟨-1 / 2, ?_⟩
    change (if θ.val = (0 : AN.FloerTime) then chartIoo (-1 / 2 : ℝ) else chartIoo (0 : ℝ)) = _
    simp [h0]
  · refine ⟨0, ?_⟩
    change (if θ.val = (0 : AN.FloerTime) then chartIoo (-1 / 2 : ℝ) else chartIoo (0 : ℝ)) = _
    simp [h0]

theorem extChartAt_symm_eq_proj (θ : TimeCircle) (t : ℝ) :
    (extChartAt 𝓘(ℝ, ℝ) θ).symm t = proj t := by
  obtain ⟨a, ha⟩ := chartAt_eq_chartIoo θ
  simp only [extChartAt, ha, PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_def, id_eq]
  rfl

theorem tangentCoordChange_eq_id (θ₁ θ₂ θ : TimeCircle)
    (h1 : θ ∈ (chartAt ℝ θ₁).source) (h2 : θ ∈ (chartAt ℝ θ₂).source) :
    tangentCoordChange 𝓘(ℝ, ℝ) θ₁ θ₂ θ = ContinuousLinearMap.id ℝ ℝ := by
  obtain ⟨a, ha⟩ := chartAt_eq_chartIoo θ₁
  obtain ⟨b, hb⟩ := chartAt_eq_chartIoo θ₂
  have hmem : extChartAt 𝓘(ℝ, ℝ) θ₁ θ ∈ ((chartIoo a).symm.trans (chartIoo b)).source := by
    refine ⟨?_, ?_⟩
    · simp only [extChartAt, ha, PartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
        Function.comp_def, id_eq]
      exact (chartIoo a).map_source (by rwa [← ha])
    · change proj (extChartAt 𝓘(ℝ, ℝ) θ₁ θ) ∈ (chartIoo b).source
      have hleft : (extChartAt 𝓘(ℝ, ℝ) θ₁).symm (extChartAt 𝓘(ℝ, ℝ) θ₁ θ) = θ :=
        (extChartAt 𝓘(ℝ, ℝ) θ₁).left_inv (by rwa [extChartAt_source])
      rw [extChartAt_symm_eq_proj] at hleft
      rw [hleft, ← hb]
      exact h2
  obtain ⟨k, hev⟩ := chartIoo_transition_eventuallyEq a b (extChartAt 𝓘(ℝ, ℝ) θ₁ θ) hmem
  have hfun : (extChartAt 𝓘(ℝ, ℝ) θ₂ ∘ (extChartAt 𝓘(ℝ, ℝ) θ₁).symm) =
      fun t => chartIoo b ((chartIoo a).symm t) := by
    ext t
    simp only [extChartAt, ha, hb, Function.comp_def, PartialHomeomorph.extend_coe,
      PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      id_eq]
  rw [tangentCoordChange_def, hfun, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rw [hev.fderiv_eq]
  exact ((hasFDerivAt_id _).add (hasFDerivAt_const k _)).fderiv.trans (by simp)

theorem contMDiff_proj : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ proj := by
  intro t₀
  rw [contMDiffAt_iff]
  refine ⟨continuous_proj.continuousAt, ?_⟩
  obtain ⟨a, ha⟩ := chartAt_eq_chartIoo (proj t₀)
  have hmem : proj t₀ ∈ (chartIoo a).source := by
    rw [← ha]
    exact mem_chart_source ℝ (proj t₀)
  obtain ⟨k, _, hev⟩ := chartIoo_proj_eventuallyEq a t₀ hmem
  have hfun : (extChartAt 𝓘(ℝ, ℝ) (proj t₀) ∘ proj ∘ (extChartAt 𝓘(ℝ, ℝ) t₀).symm) =
      fun t => chartIoo a (proj t) := by
    ext t
    simp only [extChartAt, ha, chartAt_self_eq, Function.comp_def, PartialHomeomorph.extend_coe,
      PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply, id_eq]
  rw [hfun, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  exact ((contDiff_id.add contDiff_const).contDiffAt).congr_of_eventuallyEq hev

theorem hasMFDerivAt_proj (t₀ : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) proj t₀ (ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨continuous_proj.continuousAt, ?_⟩
  obtain ⟨a, ha⟩ := chartAt_eq_chartIoo (proj t₀)
  have hmem : proj t₀ ∈ (chartIoo a).source := by
    rw [← ha]
    exact mem_chart_source ℝ (proj t₀)
  obtain ⟨k, _, hev⟩ := chartIoo_proj_eventuallyEq a t₀ hmem
  have hfun : (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) t₀ proj) =
      fun t => chartIoo a (proj t) := by
    ext t
    simp only [writtenInExtChartAt, extChartAt, ha, chartAt_self_eq, Function.comp_def,
      PartialHomeomorph.extend_coe, PartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, PartialHomeomorph.refl_symm, PartialHomeomorph.refl_apply,
      id_eq]
  rw [hfun, ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  have hderiv : HasFDerivAt (fun t : ℝ => t + k) (ContinuousLinearMap.id ℝ ℝ) t₀ := by
    simpa using (hasFDerivAt_id t₀).add (hasFDerivAt_const k t₀)
  exact hderiv.congr_of_eventuallyEq hev

/-- If a curve `α : ℝ → TimeCircle` has constant tangent velocity `1` everywhere, then
`α t = ⟨(α 0).val + (t : AN.FloerTime)⟩` for all `t : ℝ`. -/
theorem curve_eq_add_of_deriv_one (α : ℝ → TimeCircle)
    (hα : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α t (ContinuousLinearMap.id ℝ ℝ)) :
    ∀ t : ℝ, (α t).val = (α 0).val + (t : AN.FloerTime) := by
  have hloc : ∀ t₀ : ℝ, ∀ᶠ t in 𝓝 t₀,
      (α t).val = (α t₀).val + ((t - t₀ : ℝ) : AN.FloerTime) := by
    intro t₀
    obtain ⟨a, ha⟩ := chartAt_eq_chartIoo (α t₀)
    have hsrc : α t₀ ∈ (chartAt ℝ (α t₀)).source := mem_chart_source ℝ (α t₀)
    have hopen : IsOpen ((chartAt ℝ (α t₀)).source) := (chartAt ℝ (α t₀)).open_source
    have hcont : ContinuousAt α t₀ := (hα t₀).continuousAt
    have hmem_nhds : ∀ᶠ t in 𝓝 t₀, α t ∈ (chartAt ℝ (α t₀)).source :=
      hcont.preimage_mem_nhds (hopen.mem_nhds hsrc)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.mp hmem_nhds
    have hderiv : ∀ t ∈ Metric.ball t₀ δ,
        HasDerivAt (fun s => extChartAt 𝓘(ℝ, ℝ) (α t₀) (α s)) 1 t := by
      intro t ht
      have htsrc : α t ∈ (chartAt ℝ (α t₀)).source := hδsub ht
      have hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (extChartAt 𝓘(ℝ, ℝ) (α t₀)) (α t) :=
        (contMDiffAt_extChartAt' (I := 𝓘(ℝ, ℝ)) (n := ∞) htsrc).mdifferentiableAt
          (by exact_mod_cast le_top)
      have hmf := hc.hasMFDerivAt.comp t (hα t)
      have hder := (hasMFDerivAt_iff_hasFDerivAt.mp hmf).hasDerivAt
      refine hder.congr_deriv ?_
      have hmc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (extChartAt 𝓘(ℝ, ℝ) (α t₀)) (α t) =
          tangentCoordChange 𝓘(ℝ, ℝ) (α t) (α t₀) (α t) := by
        rw [hc.mfderiv, tangentCoordChange_def]
        rfl
      rw [hmc, tangentCoordChange_eq_id (α t) (α t₀) (α t) (mem_chart_source ℝ (α t)) htsrc]
      rfl
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    have hdiff_sub : ∀ s ∈ Metric.ball t₀ δ,
        HasDerivAt (fun r => extChartAt 𝓘(ℝ, ℝ) (α t₀) (α r) - r) 0 s := by
      intro s hs
      simpa using (hderiv s hs).sub (hasDerivAt_id s)
    have hconst := (convex_ball t₀ δ).is_const_of_fderivWithin_eq_zero
      (f := fun r => extChartAt 𝓘(ℝ, ℝ) (α t₀) (α r) - r)
      (fun s hs => (hdiff_sub s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [DifferentiableAt.fderivWithin (hdiff_sub s hs).differentiableAt
          (Metric.isOpen_ball.uniqueDiffWithinAt hs),
          (hdiff_sub s hs).hasFDerivAt.fderiv]
        ext
        simp)
      ht (Metric.mem_ball_self hδ)
    have hval : extChartAt 𝓘(ℝ, ℝ) (α t₀) (α t) =
        extChartAt 𝓘(ℝ, ℝ) (α t₀) (α t₀) + (t - t₀) := by
      dsimp only at hconst
      linarith
    have hleft_t : proj (extChartAt 𝓘(ℝ, ℝ) (α t₀) (α t)) = α t := by
      rw [← extChartAt_symm_eq_proj (α t₀)]
      exact (extChartAt 𝓘(ℝ, ℝ) (α t₀)).left_inv (by rw [extChartAt_source]; exact hδsub ht)
    have hleft_0 : proj (extChartAt 𝓘(ℝ, ℝ) (α t₀) (α t₀)) = α t₀ := by
      rw [← extChartAt_symm_eq_proj (α t₀)]
      exact (extChartAt 𝓘(ℝ, ℝ) (α t₀)).left_inv (mem_extChartAt_source (α t₀))
    have h1 := congrArg TimeCircle.val hleft_t
    have h2 := congrArg TimeCircle.val hleft_0
    rw [← h1, hval]
    change ((extChartAt 𝓘(ℝ, ℝ) (α t₀) (α t₀) + (t - t₀) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [QuotientAddGroup.mk_add, ← h2]
    rfl
  -- Use connectedness of `ℝ`: the function `t ↦ (α t).val - (t : AN.FloerTime)` is locally constant.
  let g : ℝ → AN.FloerTime := fun t => (α t).val - (t : AN.FloerTime)
  have hlc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    filter_upwards [hloc t₀] with t ht
    change (α t).val - (t : AN.FloerTime) = (α t₀).val - (t₀ : AN.FloerTime)
    rw [ht]
    rw [QuotientAddGroup.mk_sub]
    abel
  intro t
  have hg := hlc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ 0)
  change (α t).val - (t : AN.FloerTime) = (α 0).val - ((0 : ℝ) : AN.FloerTime) at hg
  have h0 : ((0 : ℝ) : AN.FloerTime) = 0 := rfl
  rw [h0, sub_zero] at hg
  exact eq_add_of_sub_eq hg

end TimeCircle

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow
end
