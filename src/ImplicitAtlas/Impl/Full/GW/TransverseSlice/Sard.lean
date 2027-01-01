import ImplicitAtlas.Impl.Full.GW.TransverseSlice.Linear
import VirtualFundamentalClass.Impl.Transversality.EuclideanSard
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Chart smoothness, Inverse Function Theorem, and Sard regular values

Proves the analytic core of Pardon Lemma 9.2.7:
1. Smoothness of `g₀ = p₀ ∘ c₀ ∘ f` in any chart of `N`.
2. Equivalence between surjectivity of `fderiv ℝ (g₀ ∘ e.symm) (e y)` and `mfderiv g₀ y`.
3. Positive Lebesgue measure of `g₀ '' (O ∩ S)` when `fderiv ℝ (g₀ ∘ φ.symm) (φ q) = id`.
4. Countable chart cover + `VFC.volume_critical_values_eq_zero` to obtain a regular value
   `v₀ = g₀ y₀` with `y₀ ∈ O ∩ S`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.TransverseSlice

section AnalyticCore

variable {a b : ℕ} {N M : Type}
  [TopologicalSpace N] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin a)) N]
  [ChartedSpace (EuclideanSpace ℝ (Fin b)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ N]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ M]

omit [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ N] in
/-- `g₀ = p₀ ∘ c₀ ∘ f` is `C^∞` at every point of `f ⁻¹' W₀`. -/
lemma contMDiffAt_proj_chart_comp
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ f)
    {c₀ : PartialHomeomorph M (EuclideanSpace ℝ (Fin b))}
    (hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ M)
    (p₀ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a))
    {y : N} (hy : f y ∈ c₀.source) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞
      (fun z => p₀ (c₀ (f z))) y := by
  have hp₀ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ p₀
      (c₀ (f y)) := p₀.contDiff.contMDiff.contMDiffAt
  have hc₀' : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ c₀
      (f y) := contMDiffAt_of_mem_maximalAtlas hc₀ hy
  exact (hp₀.comp (f y) hc₀').comp y (hf y)

/-- In any chart `e` of `N`, `(fun z => p₀ (c₀ (f z))) ∘ e.symm` is `C^∞` on the open overlap
`e.target ∩ e.symm ⁻¹' (f ⁻¹' W₀)`. -/
lemma contDiffOn_proj_chart_comp
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ f)
    {c₀ : PartialHomeomorph M (EuclideanSpace ℝ (Fin b))}
    (hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ M)
    {W₀ : Set M} (hW₀_sub : W₀ ⊆ c₀.source)
    (p₀ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a))
    {e : PartialHomeomorph N (EuclideanSpace ℝ (Fin a))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ N) :
    ContDiffOn ℝ ∞ ((fun z => p₀ (c₀ (f z))) ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' (f ⁻¹' W₀)) := by
  intro u hu
  have hg : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞
      (fun z => p₀ (c₀ (f z))) (e.symm u) :=
    contMDiffAt_proj_chart_comp hf hc₀ p₀ (hW₀_sub hu.2)
  have he' : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞
      e.symm u := contMDiffAt_symm_of_mem_maximalAtlas he hu.1
  exact (contMDiffAt_iff_contDiffAt.mp (hg.comp u he')).contDiffWithinAt

/-- Surjectivity of `fderiv ℝ (g₀ ∘ e.symm) (e y)` is equivalent to surjectivity of `mfderiv g₀ y`. -/
lemma fderiv_chart_comp_surjective_iff
    {g₀ : N → EuclideanSpace ℝ (Fin a)}
    {e : PartialHomeomorph N (EuclideanSpace ℝ (Fin a))}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ N)
    {y : N} (hy : y ∈ e.source)
    (hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) g₀ y) :
    Function.Surjective (fderiv ℝ (g₀ ∘ e.symm) (e y)) ↔
      Function.Surjective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) g₀ y) := by
  have he_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a))
      𝓘(ℝ, EuclideanSpace ℝ (Fin a)) e.symm (e y) :=
    (contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hy)).mdifferentiableAt (by simp)
  have hg' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a))
      𝓘(ℝ, EuclideanSpace ℝ (Fin a)) g₀ (e.symm (e y)) := by
    rwa [e.left_inv hy]
  have hcomp : fderiv ℝ (g₀ ∘ e.symm) (e y) =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) g₀ y).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) e.symm (e y)) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp (e y) hg' he_diff, e.left_inv hy]
  have hbij := mfderiv_chart_symm_bijective he (e.map_source hy)
  rw [hcomp]
  constructor
  · intro hsurj w
    obtain ⟨v, hv⟩ := hsurj w
    exact ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) e.symm (e y) v, hv⟩
  · intro hsurj w
    obtain ⟨u, hu⟩ := hsurj w
    obtain ⟨v, hv⟩ := hbij.2 u
    exact ⟨v, by
      change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) g₀ y)
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) e.symm (e y)) v) = w
      rw [hv, hu]⟩

/-- If `h : ℝ^a → ℝ^a` is `C^∞` at `x₀` with derivative `id`, then `h '' U₀` has positive volume
for every neighborhood `U₀ ∈ 𝓝 x₀`. -/
lemma volume_pos_image_of_fderiv_id
    {h : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin a)} {x₀ : EuclideanSpace ℝ (Fin a)}
    (hh : ContDiffAt ℝ ∞ h x₀)
    (hd : fderiv ℝ h x₀ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin a)))
    {U₀ : Set (EuclideanSpace ℝ (Fin a))} (hU₀ : U₀ ∈ 𝓝 x₀) :
    0 < volume (h '' U₀) := by
  have hstrict : HasStrictFDerivAt h
      ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin a)) :
        EuclideanSpace ℝ (Fin a) ≃L[ℝ] EuclideanSpace ℝ (Fin a)) :
        EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin a)) x₀ := by
    have h1 : HasStrictFDerivAt h (fderiv ℝ h x₀) x₀ :=
      (hh.hasStrictFDerivAt (by simp))
    simpa [hd] using h1
  let e := hstrict.toPartialHomeomorph h
  have hnhds : h '' U₀ ∈ 𝓝 (h x₀) := by
    have hU' : U₀ ∩ e.source ∈ 𝓝 x₀ :=
      Filter.inter_mem hU₀ (e.open_source.mem_nhds (hstrict.mem_toPartialHomeomorph_source))
    have himg : e '' (U₀ ∩ e.source) ∈ 𝓝 (e x₀) :=
      e.image_mem_nhds hstrict.mem_toPartialHomeomorph_source hU'
    have hsub : e '' (U₀ ∩ e.source) ⊆ h '' U₀ := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx.1, rfl⟩
    have hx₀ : e x₀ = h x₀ := rfl
    rw [hx₀] at himg
    exact Filter.mem_of_superset himg hsub
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  exact lt_of_lt_of_le
    (Metric.isOpen_ball.measure_pos volume ⟨h x₀, Metric.mem_ball_self hr⟩)
    (measure_mono hball)

/-- Countable chart cover + Sard's theorem (`VFC.volume_critical_values_eq_zero`) yields a regular
value `g₀ y₀` with `y₀ ∈ O ∩ S`. -/
lemma exists_regular_value_in_image [SecondCountableTopology N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ f)
    {c₀ : PartialHomeomorph M (EuclideanSpace ℝ (Fin b))}
    (hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ M)
    {W₀ : Set M} (hW₀ : IsOpen W₀) (hW₀_sub : W₀ ⊆ c₀.source)
    (p₀ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a))
    {O : Set N}
    (hpos : 0 < volume ((fun z => p₀ (c₀ (f z))) '' (O ∩ f ⁻¹' W₀))) :
    ∃ y₀ ∈ O ∩ f ⁻¹' W₀, ∀ y ∈ f ⁻¹' W₀,
      p₀ (c₀ (f y)) = p₀ (c₀ (f y₀)) →
        Function.Surjective
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a))
            (fun z => p₀ (c₀ (f z))) y) := by
  let S : Set N := f ⁻¹' W₀
  let g₀ : N → EuclideanSpace ℝ (Fin a) := fun z => p₀ (c₀ (f z))
  let CritS : Set N :=
    {y ∈ S | ¬ Function.Surjective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) g₀ y)}
  have hS_open : IsOpen S := hW₀.preimage hf.continuous
  have hCrit_null : volume (g₀ '' CritS) = 0 := by
    let U : S → Set N := fun x => (chartAt (EuclideanSpace ℝ (Fin a)) (x : N)).source ∩ S
    have hU_open : ∀ x : S, IsOpen (U x) := fun x =>
      (chartAt (EuclideanSpace ℝ (Fin a)) (x : N)).open_source.inter hS_open
    obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
    have hS_cov : S ⊆ ⋃ x ∈ T, U x := by
      intro y hy
      have hy_union : y ∈ ⋃ x : S, U x :=
        Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_chart_source _ y, hy⟩
      rw [← hT_eq] at hy_union
      exact hy_union
    have himg_sub : g₀ '' CritS ⊆ ⋃ x ∈ T, g₀ '' (CritS ∩ (chartAt (EuclideanSpace ℝ (Fin a)) (x : N)).source) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hxT, hxy⟩ := Set.mem_iUnion₂.mp (hS_cov hy.1)
      exact Set.mem_iUnion₂.mpr ⟨x, hxT, y, ⟨hy, hxy.1⟩, rfl⟩
    refine measure_mono_null himg_sub ((measure_biUnion_null_iff hT_count).mpr fun x _ => ?_)
    let e := chartAt (EuclideanSpace ℝ (Fin a)) (x : N)
    have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ N :=
      StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas _ _)
    let V : Set (EuclideanSpace ℝ (Fin a)) := e.target ∩ e.symm ⁻¹' S
    have hV_open : IsOpen V :=
      e.continuousOn_invFun.isOpen_inter_preimage e.open_target hS_open
    have hg_smooth : ContDiffOn ℝ ∞ (g₀ ∘ e.symm) V :=
      contDiffOn_proj_chart_comp hf hc₀ hW₀_sub p₀ he
    have hsub_crit : g₀ '' (CritS ∩ e.source) ⊆
        (g₀ ∘ e.symm) '' {u : VFC.Rn a | u ∈ V ∧ ¬ Function.Surjective (fderiv ℝ (g₀ ∘ e.symm) u)} := by
      rintro _ ⟨y, ⟨hyCrit, hye⟩, rfl⟩
      refine ⟨e y, ⟨⟨e.map_source hye, ?_⟩, ?_⟩, by simp [e.left_inv hye]⟩
      · simpa [e.left_inv hye] using hyCrit.1
      · have hg_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a))
            𝓘(ℝ, EuclideanSpace ℝ (Fin a)) g₀ y :=
          (contMDiffAt_proj_chart_comp hf hc₀ p₀ (hW₀_sub hyCrit.1)).mdifferentiableAt (by simp)
        rw [fderiv_chart_comp_surjective_iff he hye hg_diff]
        exact hyCrit.2
    exact measure_mono_null hsub_crit (VFC.volume_critical_values_eq_zero V (g₀ ∘ e.symm) hV_open hg_smooth)
  have hnot_sub : ¬ (g₀ '' (O ∩ S) ⊆ g₀ '' CritS) := by
    intro hsub
    have hzero : volume (g₀ '' (O ∩ S)) = 0 := measure_mono_null hsub hCrit_null
    exact hpos.ne' hzero
  obtain ⟨v, ⟨y₀, hy₀, rfl⟩, hv_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨y₀, hy₀, fun y hyS hgy => ?_⟩
  by_contra hnot_surj
  exact hv_not ⟨y, ⟨hyS, hnot_surj⟩, hgy⟩

end AnalyticCore

end ImplicitAtlas.Impl.Full.GW.TransverseSlice
