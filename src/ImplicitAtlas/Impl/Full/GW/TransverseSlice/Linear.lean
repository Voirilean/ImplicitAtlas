import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear projection and shifted-restricted charts for transverse slices

Provides:
1. `exists_leftInverse_clm`: every injective continuous linear map `ℝ^a →L[ℝ] ℝ^b`
   admits a continuous linear left inverse `p₀ : ℝ^b →L[ℝ] ℝ^a`.
2. `mfderiv_chart_bijective` and `mfderiv_chart_symm_bijective`: bijectivity of
   manifold derivatives of charts in the maximal `C^∞` atlas.
3. `restrOpenAddRight`: restricting a chart in the maximal `C^∞` atlas to an open
   subset of its source and translating its target by `-w₀` stays in the maximal atlas.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.TransverseSlice

/-- Any injective continuous linear map `ℝ^a →L[ℝ] ℝ^b` admits a continuous linear left inverse. -/
lemma exists_leftInverse_clm {a b : ℕ}
    (L : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin b))
    (hL : Function.Injective L) :
    ∃ p₀ : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin a),
      p₀.comp L = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin a)) := by
  obtain ⟨qL, hqL⟩ :=
    LinearMap.exists_leftInverse_of_injective L.toLinearMap (LinearMap.ker_eq_bot.mpr hL)
  refine ⟨qL.toContinuousLinearMap, ?_⟩
  exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hqL v

/-- `mfderiv` of a chart in the maximal `C^∞` atlas is bijective on its source. -/
lemma mfderiv_chart_bijective {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    {c : PartialHomeomorph Y F} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ Y)
    {y : Y} (hy : y ∈ c.source) :
    Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c y :=
    (contMDiffAt_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c y) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hy)).mdifferentiableAt (by simp)
  have hlr : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c y)).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c y) =
      ContinuousLinearMap.id ℝ _ := by
    have hcomp : c.symm ∘ c =ᶠ[𝓝 y] id := by
      filter_upwards [c.open_source.mem_nhds hy] with z hz
      exact c.left_inv hz
    rw [← mfderiv_comp y h2 h1, hcomp.mfderiv_eq]
    exact mfderiv_id
  have hrl : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c y).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c y)) =
      ContinuousLinearMap.id ℝ _ := by
    have h1' : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c (c.symm (c y)) := by
      rwa [c.left_inv hy]
    have hcomp : c ∘ c.symm =ᶠ[𝓝 (c y)] id := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hy)] with v hv
      exact c.right_inv hv
    have h := mfderiv_comp (c y) h1' h2
    rw [c.left_inv hy] at h
    rw [← h, hcomp.mfderiv_eq]
    exact mfderiv_id
  exact ⟨Function.LeftInverse.injective (fun v => by
      have := DFunLike.congr_fun hlr v
      simpa using this),
    Function.RightInverse.surjective (fun v => by
      have := DFunLike.congr_fun hrl v
      simpa using this)⟩

/-- `mfderiv` of the inverse of a chart in the maximal `C^∞` atlas is bijective on its target. -/
lemma mfderiv_chart_symm_bijective {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    {c : PartialHomeomorph Y F} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ Y)
    {v : F} (hv : v ∈ c.target) :
    Function.Bijective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c (c.symm v) :=
    (contMDiffAt_of_mem_maximalAtlas hc (c.map_target hv)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm v :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc hv).mdifferentiableAt (by simp)
  have hlr : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c (c.symm v)).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm v) =
      ContinuousLinearMap.id ℝ _ := by
    have hcomp : c ∘ c.symm =ᶠ[𝓝 v] id := by
      filter_upwards [c.open_target.mem_nhds hv] with w hw
      exact c.right_inv hw
    rw [← mfderiv_comp v h1 h2, hcomp.mfderiv_eq]
    exact mfderiv_id
  have hrl : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm v).comp (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) c (c.symm v)) =
      ContinuousLinearMap.id ℝ _ := by
    have h2' : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) c.symm (c (c.symm v)) := by
      rwa [c.right_inv hv]
    have hcomp : c.symm ∘ c =ᶠ[𝓝 (c.symm v)] id := by
      filter_upwards [c.open_source.mem_nhds (c.map_target hv)] with z hz
      exact c.left_inv hz
    have h := mfderiv_comp (c.symm v) h2' h1
    rw [c.right_inv hv] at h
    rw [← h, hcomp.mfderiv_eq]
    exact mfderiv_id
  exact ⟨Function.LeftInverse.injective (fun w => by
      have := DFunLike.congr_fun hlr w
      simpa using this),
    Function.RightInverse.surjective (fun w => by
      have := DFunLike.congr_fun hrl w
      simpa using this)⟩

/-- Restrict a chart `c₀` to an open subset `W₀ ⊆ c₀.source` and translate its target by `-w₀`. -/
def restrOpenAddRight {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (c₀ : PartialHomeomorph M E) (W₀ : Set M) (hW₀ : IsOpen W₀)
    (w₀ : E) : PartialHomeomorph M E :=
  (c₀.restrOpen W₀ hW₀).trans (Homeomorph.addRight (-w₀)).toPartialHomeomorph

lemma restrOpenAddRight_source {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (c₀ : PartialHomeomorph M E) (W₀ : Set M) (hW₀ : IsOpen W₀)
    (hsub : W₀ ⊆ c₀.source) (w₀ : E) :
    (restrOpenAddRight c₀ W₀ hW₀ w₀).source = W₀ := by
  ext y
  simp [restrOpenAddRight, PartialHomeomorph.trans_source, PartialHomeomorph.restrOpen_source]
  exact fun hy => hsub hy

lemma restrOpenAddRight_apply {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] (c₀ : PartialHomeomorph M E) (W₀ : Set M) (hW₀ : IsOpen W₀)
    (w₀ : E) (y : M) :
    restrOpenAddRight c₀ W₀ hW₀ w₀ y = c₀ y - w₀ := by
  simp [restrOpenAddRight, sub_eq_add_neg]
  rfl

lemma restrOpenAddRight_mem_maximalAtlas {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {c₀ : PartialHomeomorph M E} (hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {W₀ : Set M} (hW₀ : IsOpen W₀) (w₀ : E) :
    restrOpenAddRight c₀ W₀ hW₀ w₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := by
  intro e he
  have hcompat := hc₀ e he
  have h1 : e.symm.trans c₀ ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := hcompat.2
  have h2 : c₀.symm.trans e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := hcompat.1
  have hsub_s : (c₀.restrOpen W₀ hW₀).source ⊆ c₀.source := by
    rw [PartialHomeomorph.restrOpen_source]
    exact inter_subset_left
  have hsub_t : (c₀.restrOpen W₀ hW₀).target ⊆ c₀.target := by
    intro x hx
    exact hx.1
  have htrans : (Homeomorph.addRight (-w₀)).toPartialHomeomorph ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
    refine ⟨?_, ?_⟩
    · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
        (contDiff_id.add (contDiff_const (c := -w₀))).contDiffOn
    · have hsymm : ((Homeomorph.addRight (-w₀)).toPartialHomeomorph.symm : E → E) =
          fun x => x + w₀ := by
        ext x; simp [Homeomorph.addRight]
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, hsymm] using
        (contDiff_id.add (contDiff_const (c := w₀))).contDiffOn
  have hrestr : e.symm.trans (c₀.restrOpen W₀ hW₀) ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
    refine ⟨?_, ?_⟩
    · exact h1.1.mono (by
        intro x hx
        refine ⟨?_, hx.2⟩
        simp only [mem_preimage, modelWithCornersSelf_coe_symm, id_eq,
          PartialHomeomorph.trans_source, PartialHomeomorph.symm_source] at hx ⊢
        exact ⟨hx.1.1, hsub_s hx.1.2⟩)
    · exact h1.2.mono (by
        intro x hx
        refine ⟨?_, hx.2⟩
        simp only [mem_preimage, modelWithCornersSelf_coe_symm, id_eq,
          PartialHomeomorph.trans_target, PartialHomeomorph.symm_target] at hx ⊢
        exact ⟨hsub_t hx.1.1, hx.1.2⟩)
  have hrestr_symm : (c₀.restrOpen W₀ hW₀).symm.trans e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := by
    refine ⟨?_, ?_⟩
    · exact h2.1.mono (by
        intro x hx
        refine ⟨?_, hx.2⟩
        simp only [mem_preimage, modelWithCornersSelf_coe_symm, id_eq,
          PartialHomeomorph.trans_source, PartialHomeomorph.symm_source] at hx ⊢
        exact ⟨hsub_t hx.1.1, hx.1.2⟩)
    · exact h2.2.mono (by
        intro x hx
        refine ⟨?_, hx.2⟩
        simp only [mem_preimage, modelWithCornersSelf_coe_symm, id_eq,
          PartialHomeomorph.trans_target, PartialHomeomorph.symm_target] at hx ⊢
        exact ⟨hx.1.1, hsub_s hx.1.2⟩)
  constructor
  · change ((c₀.restrOpen W₀ hW₀).trans
      (Homeomorph.addRight (-w₀)).toPartialHomeomorph).symm.trans e ∈ contDiffGroupoid ∞ 𝓘(ℝ, E)
    have hsymm_tr : ((c₀.restrOpen W₀ hW₀).trans
        (Homeomorph.addRight (-w₀)).toPartialHomeomorph).symm =
        (Homeomorph.addRight (-w₀)).toPartialHomeomorph.symm.trans
          (c₀.restrOpen W₀ hW₀).symm := by
      ext x <;> rfl
    rw [hsymm_tr, PartialHomeomorph.trans_assoc]
    exact StructureGroupoid.trans _ (StructureGroupoid.symm _ htrans) hrestr_symm
  · change e.symm.trans ((c₀.restrOpen W₀ hW₀).trans
      (Homeomorph.addRight (-w₀)).toPartialHomeomorph) ∈ contDiffGroupoid ∞ 𝓘(ℝ, E)
    rw [← PartialHomeomorph.trans_assoc]
    exact StructureGroupoid.trans _ hrestr htrans

end ImplicitAtlas.Impl.Full.GW.TransverseSlice
