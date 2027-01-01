import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal.BumpFunction
import VirtualFundamentalClass.Impl.Transversality.EuclideanSard

/-!
# Existence of a regular level value via Sard's theorem

Given `CutoffData` on a Hausdorff smooth `n`-manifold `B` with smooth cutoff `f : B → ℝ`
vanishing outside a compact subset `C` covered by finitely many coordinate charts, we apply
`VFC.volume_critical_values_eq_zero` to each chart to find a regular value `c ∈ (0, 1)` of `f`.
-/

open scoped Classical Manifold ContDiff Topology BigOperators
open MeasureTheory Set

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal

section RegularValue

variable {B : Type} [TopologicalSpace B] [T2Space B]
  {n : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]

/-- Standard linear isometry equivalence `ℝ ≃ₗᵢ[ℝ] VFC.Rn 1`. -/
private def realToRn1 : ℝ ≃ₗᵢ[ℝ] VFC.Rn 1 :=
  { toFun := fun x => (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => x)
    invFun := fun v => v 0
    left_inv := fun _ => rfl
    right_inv := fun v => by ext i; fin_cases i; rfl
    map_add' := fun _ _ => by ext i; rfl
    map_smul' := fun _ _ => by ext i; rfl
    norm_map' := fun x => by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] }

/-- Smoothness of `f ∘ e.symm` at any point in `e.target`, for any chart `e ∈ atlas (VFC.Rn n) B`. -/
lemma contDiffAt_comp_chart_symm {f : B → ℝ}
    (hf : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ f)
    {e : PartialHomeomorph B (VFC.Rn n)} (he : e ∈ atlas (VFC.Rn n) B)
    {y : VFC.Rn n} (hy : y ∈ e.target) :
    ContDiffAt ℝ ∞ (f ∘ e.symm) y := by
  let x := e.symm y
  let ex := chartAt (VFC.Rn n) x
  have hfx_sm : ContDiffAt ℝ ∞ (f ∘ ex.symm) (ex x) := by
    have h1 := (contMDiffAt_iff.1 (hf x)).2
    have h2 : ContDiffWithinAt ℝ ∞ (f ∘ ex.symm) Set.univ (ex x) := by
      simpa [ex, extChartAt, modelWithCornersSelf_coe, Set.range_id, Function.comp_def] using h1
    exact h2.contDiffAt Filter.univ_mem
  have htrans_mem : e.symm.trans ex ∈ contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n) :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n)) he (chart_mem_atlas _ x)
  have htrans_src : y ∈ (e.symm.trans ex).source :=
    ⟨hy, mem_chart_source (VFC.Rn n) x⟩
  have htrans_sm : ContDiffAt ℝ ∞ (ex ∘ e.symm) y := by
    have hsm := htrans_mem.1 y (by simpa [modelWithCornersSelf_coe, Set.range_id] using htrans_src)
    have hsm' : ContDiffWithinAt ℝ ∞ (ex ∘ e.symm) (e.symm.trans ex).source y := by
      simpa [modelWithCornersSelf_coe, Set.range_id, PartialHomeomorph.trans_apply] using hsm
    exact hsm'.contDiffAt ((e.symm.trans ex).open_source.mem_nhds htrans_src)
  have hcomp : ContDiffAt ℝ ∞ ((f ∘ ex.symm) ∘ (ex ∘ e.symm)) y :=
    hfx_sm.comp y htrans_sm
  have heq : (f ∘ ex.symm) ∘ (ex ∘ e.symm) =ᶠ[𝓝 y] (f ∘ e.symm) := by
    have hopen : IsOpen (e.target ∩ e.symm ⁻¹' ex.source) :=
      e.continuousOn_invFun.isOpen_inter_preimage e.open_target ex.open_source
    have hmem : y ∈ e.target ∩ e.symm ⁻¹' ex.source :=
      ⟨hy, mem_chart_source (VFC.Rn n) x⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simp only [Function.comp_apply, ex.left_inv hz.2]
  exact hcomp.congr_of_eventuallyEq heq.symm

/-- Invariance of surjectivity of the chart derivative of `f` under chart change. -/
private lemma surj_fderiv_chart_of_chart {f : B → ℝ}
    (hf : ContMDiff 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, ℝ) ∞ f)
    {p₁ : B} {e₁ e₂ : PartialHomeomorph B (VFC.Rn n)}
    (hp₁ : e₁ = chartAt (VFC.Rn n) p₁)
    (he₁ : e₁ ∈ atlas (VFC.Rn n) B) (he₂ : e₂ ∈ atlas (VFC.Rn n) B)
    {x : B} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (hsurj : Function.Surjective (fderiv ℝ (realToRn1 ∘ f ∘ e₁.symm) (e₁ x))) :
    Function.Surjective (fderiv ℝ (f ∘ e₂.symm) (e₂ x)) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have htrans_mem : e₂.symm.trans e₁ ∈ contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n) :=
    StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n)) he₂ he₁
  have htrans_src : e₂ x ∈ (e₂.symm.trans e₁).source :=
    ⟨e₂.map_source hx₂, by simpa [e₂.left_inv hx₂] using hx₁⟩
  have htrans_diff : DifferentiableAt ℝ (e₁ ∘ e₂.symm) (e₂ x) := by
    have hsm : ContDiffWithinAt ℝ ∞ (e₁ ∘ e₂.symm) (e₂.symm.trans e₁).source (e₂ x) := by
      have := htrans_mem.1 (e₂ x) (by simpa [modelWithCornersSelf_coe, Set.range_id] using htrans_src)
      simpa [modelWithCornersSelf_coe, Set.range_id, PartialHomeomorph.trans_apply] using this
    exact (hsm.contDiffAt ((e₂.symm.trans e₁).open_source.mem_nhds htrans_src)).differentiableAt h1
  have hinv_diff : DifferentiableAt ℝ (e₂ ∘ e₁.symm) (e₁ x) := by
    have hinv_mem : e₁.symm.trans e₂ ∈ contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n) :=
      StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℝ, VFC.Rn n)) he₁ he₂
    have hinv_src : e₁ x ∈ (e₁.symm.trans e₂).source :=
      ⟨e₁.map_source hx₁, by simpa [e₁.left_inv hx₁] using hx₂⟩
    have hsm : ContDiffWithinAt ℝ ∞ (e₂ ∘ e₁.symm) (e₁.symm.trans e₂).source (e₁ x) := by
      have := hinv_mem.1 (e₁ x) (by simpa [modelWithCornersSelf_coe, Set.range_id] using hinv_src)
      simpa [modelWithCornersSelf_coe, Set.range_id, PartialHomeomorph.trans_apply] using this
    exact (hsm.contDiffAt ((e₁.symm.trans e₂).open_source.mem_nhds hinv_src)).differentiableAt h1
  have hf_e₁ : ContDiffAt ℝ ∞ (f ∘ e₁.symm) (e₁ x) :=
    contDiffAt_comp_chart_symm hf he₁ (e₁.map_source hx₁)
  have hf_e₁_diff : DifferentiableAt ℝ (f ∘ e₁.symm) (e₁ x) := hf_e₁.differentiableAt h1
  have hchain : (f ∘ e₁.symm) ∘ (e₁ ∘ e₂.symm) =ᶠ[𝓝 (e₂ x)] (f ∘ e₂.symm) := by
    have hopen : IsOpen (e₂.target ∩ e₂.symm ⁻¹' e₁.source) :=
      e₂.continuousOn_invFun.isOpen_inter_preimage e₂.open_target e₁.open_source
    have hmem : e₂ x ∈ e₂.target ∩ e₂.symm ⁻¹' e₁.source :=
      ⟨e₂.map_source hx₂, by simpa [Set.mem_preimage, e₂.left_inv hx₂] using hx₁⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simp only [Function.comp_apply, e₁.left_inv hz.2]
  have hid : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm) =ᶠ[𝓝 (e₁ x)] id := by
    have hopen : IsOpen (e₁.target ∩ e₁.symm ⁻¹' e₂.source) :=
      e₁.continuousOn_invFun.isOpen_inter_preimage e₁.open_target e₂.open_source
    have hmem : e₁ x ∈ e₁.target ∩ e₁.symm ⁻¹' e₂.source :=
      ⟨e₁.map_source hx₁, by simpa [Set.mem_preimage, e₁.left_inv hx₁] using hx₂⟩
    filter_upwards [hopen.mem_nhds hmem] with z hz
    simp only [Function.comp_apply, id_eq, e₂.left_inv hz.2, e₁.right_inv hz.1]
  have hfderiv_trans_surj : Function.Surjective (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)) := by
    have heq : (e₂ ∘ e₁.symm) (e₁ x) = e₂ x := by simp [e₁.left_inv hx₁]
    have hcomp : fderiv ℝ ((e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm)) (e₁ x) =
        (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)).comp (fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x)) := by
      rw [← heq]
      exact fderiv_comp (e₁ x) (heq.symm ▸ htrans_diff) hinv_diff
    have hid_d : fderiv ℝ ((e₁ ∘ e₂.symm) ∘ (e₂ ∘ e₁.symm)) (e₁ x) =
        ContinuousLinearMap.id ℝ (VFC.Rn n) := by
      rw [hid.fderiv_eq, fderiv_id]
    rw [hid_d] at hcomp
    intro v
    refine ⟨fderiv ℝ (e₂ ∘ e₁.symm) (e₁ x) v, ?_⟩
    have := congrArg (fun L => L v) hcomp.symm
    simpa using this
  have hfe₁_surj : Function.Surjective (fderiv ℝ (f ∘ e₁.symm) (e₁ x)) := by
    have hlin : fderiv ℝ (realToRn1 ∘ f ∘ e₁.symm) (e₁ x) =
        realToRn1.toContinuousLinearMap.comp (fderiv ℝ (f ∘ e₁.symm) (e₁ x)) := by
      change fderiv ℝ (realToRn1.toContinuousLinearMap ∘ (f ∘ e₁.symm)) (e₁ x) = _
      rw [fderiv_comp (e₁ x) realToRn1.toContinuousLinearMap.differentiableAt hf_e₁_diff,
        ContinuousLinearMap.fderiv]
    intro r
    obtain ⟨v, hv⟩ := hsurj (realToRn1 r)
    rw [hlin] at hv
    exact ⟨v, realToRn1.injective hv⟩
  have hcomp_f : fderiv ℝ (f ∘ e₂.symm) (e₂ x) =
      (fderiv ℝ (f ∘ e₁.symm) (e₁ x)).comp (fderiv ℝ (e₁ ∘ e₂.symm) (e₂ x)) := by
    rw [← hchain.fderiv_eq]
    have heq : (e₁ ∘ e₂.symm) (e₂ x) = e₁ x := by simp [e₂.left_inv hx₂]
    rw [← heq]
    exact fderiv_comp (e₂ x) (heq.symm ▸ hf_e₁_diff) htrans_diff
  rw [hcomp_f]
  exact hfe₁_surj.comp hfderiv_trans_surj

/-- Existence of a regular value `c ∈ (0, 1)` of `D.f` at which `f ∘ (chartAt x).symm` has
surjective Fréchet derivative at `chartAt x x` for every `x` with `D.f x = c`. -/
theorem exists_regular_value {S W : Set B} (D : CutoffData B n S W) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x : B, D.f x = c →
        Function.Surjective
          (fderiv ℝ (D.f ∘ (chartAt (VFC.Rn n) x).symm) (chartAt (VFC.Rn n) x x)) := by
  let g : Fin D.k → VFC.Rn n → VFC.Rn 1 :=
    fun i y => realToRn1 (D.f ((chartAt (VFC.Rn n) (D.pts i)).symm y))
  let critVal : Fin D.k → Set (VFC.Rn 1) :=
    fun i => g i '' {y : VFC.Rn n |
      y ∈ (chartAt (VFC.Rn n) (D.pts i)).target ∧ ¬ Function.Surjective (fderiv ℝ (g i) y)}
  have hnull : ∀ i : Fin D.k, volume (critVal i) = 0 := by
    intro i
    let e := chartAt (VFC.Rn n) (D.pts i)
    have hg_sm : ContDiffOn ℝ ∞ (g i) e.target := by
      intro y hy
      have h1 : ContDiffAt ℝ ∞ (D.f ∘ e.symm) y :=
        contDiffAt_comp_chart_symm D.f_smooth (chart_mem_atlas _ (D.pts i)) hy
      exact (realToRn1.toContinuousLinearEquiv.contDiff.contDiffAt.comp y h1).contDiffWithinAt
    exact VFC.volume_critical_values_eq_zero e.target (g i) e.open_target hg_sm
  have hunion_null : volume (⋃ i : Fin D.k, critVal i) = 0 :=
    measure_iUnion_null hnull
  have hIoo_pos : 0 < volume (realToRn1 '' Set.Ioo (0 : ℝ) 1) := by
    have himg : realToRn1 '' Set.Ioo (0 : ℝ) 1 = realToRn1.symm ⁻¹' Set.Ioo (0 : ℝ) 1 :=
      realToRn1.toEquiv.image_eq_preimage _
    rw [himg, realToRn1.symm.measurePreserving.measure_preimage
      (MeasurableSet.nullMeasurableSet measurableSet_Ioo), Real.volume_Ioo]
    norm_num
  have hnot_sub : ¬ (realToRn1 '' Set.Ioo (0 : ℝ) 1 ⊆ ⋃ i : Fin D.k, critVal i) := by
    intro hsub
    have h0 := measure_mono_null hsub hunion_null
    exact hIoo_pos.ne' h0
  obtain ⟨v, ⟨c, hc, rfl⟩, hv_not⟩ := Set.not_subset.1 hnot_sub
  refine ⟨c, hc, fun x hfx => ?_⟩
  have hxC : x ∈ D.C := by
    by_contra hxnot
    have h0 := D.f_zero_outside x hxnot
    linarith [hc.1]
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 (D.C_subset_charts hxC)
  let e := chartAt (VFC.Rn n) (D.pts i)
  have hsurj_i : Function.Surjective (fderiv ℝ (g i) (e x)) := by
    by_contra hns
    apply hv_not
    refine Set.mem_iUnion.2 ⟨i, e x, ⟨e.map_source hxi, hns⟩, ?_⟩
    change realToRn1 (D.f (e.symm (e x))) = realToRn1 c
    rw [e.left_inv hxi, hfx]
  exact surj_fderiv_chart_of_chart D.f_smooth rfl (chart_mem_atlas _ _) (chart_mem_atlas _ _)
    hxi (mem_chart_source _ _) hsurj_i

end RegularValue

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal
