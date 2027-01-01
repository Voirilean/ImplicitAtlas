import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Impl.Full.GW.TransverseSlice.Sard

/-!
# Pardon Lemma 9.2.7: Transverse Slice Near an Immersion Point

Assembles the proof of `TransverseSliceStatement` (`XT3_GW_ATLAS_TRANSVERSE_SLICE`):
for any smooth map `f : N → M` between finite-dimensional smooth manifolds with `N`
second-countable, injective differential `df_q`, and neighborhoods `U ∈ 𝓝 (f q)` and
`O ∈ 𝓝 q`, there exists a boundaryless (`bd = ∅`) codimension-`a` slice submanifold
`D ⊆ U` transverse to `f` meeting `f '' O`.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.TransverseSlice.Main

/-- Proof of Pardon Lemma 9.2.7 (`TransverseSliceStatement`). -/
theorem proved : TransverseSliceStatement := by
  intro a b N M _ _ _ _ _ _ _ _ _ _ f hf q hq_inj U hU O hO
  let Ea := EuclideanSpace ℝ (Fin a)
  let Eb := EuclideanSpace ℝ (Fin b)
  let c₀ : PartialHomeomorph M Eb := chartAt Eb (f q)
  have hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eb) ∞ M :=
    StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas _ _)
  have hfq_src : f q ∈ c₀.source := mem_chart_source Eb (f q)
  -- Open neighborhood W₀ of f q inside c₀.source ∩ U
  obtain ⟨W₀, hW₀_sub_inter, hW₀_open, hfq_W₀⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (c₀.open_source.mem_nhds hfq_src) hU)
  have hW₀_src : W₀ ⊆ c₀.source := fun x hx => (hW₀_sub_inter hx).1
  have hW₀_U : W₀ ⊆ U := fun x hx => (hW₀_sub_inter hx).2
  -- Chart φ of N at q and injective differential L of c₀ ∘ f ∘ φ.symm at φ q
  let φ : PartialHomeomorph N Ea := chartAt Ea q
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Ea) ∞ N :=
    StructureGroupoid.subset_maximalAtlas _ (chart_mem_atlas _ _)
  have hq_src : q ∈ φ.source := mem_chart_source Ea q
  let L : Ea →L[ℝ] Eb := fderiv ℝ (c₀ ∘ f ∘ φ.symm) (φ q)
  have hL_inj : Function.Injective L := by
    have hφ_diff : MDifferentiableAt 𝓘(ℝ, Ea) 𝓘(ℝ, Ea) φ.symm (φ q) :=
      (contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hq_src)).mdifferentiableAt (by simp)
    have hf_diff : MDifferentiableAt 𝓘(ℝ, Ea) 𝓘(ℝ, Eb) f (φ.symm (φ q)) :=
      (hf (φ.symm (φ q))).mdifferentiableAt (by simp)
    have hc₀_diff : MDifferentiableAt 𝓘(ℝ, Eb) 𝓘(ℝ, Eb) c₀ (f (φ.symm (φ q))) := by
      rw [φ.left_inv hq_src]
      exact (contMDiffAt_of_mem_maximalAtlas hc₀ hfq_src).mdifferentiableAt (by simp)
    have hL_eq : L = (mfderiv 𝓘(ℝ, Eb) 𝓘(ℝ, Eb) c₀ (f q)).comp
        ((mfderiv 𝓘(ℝ, Ea) 𝓘(ℝ, Eb) f q).comp
          (mfderiv 𝓘(ℝ, Ea) 𝓘(ℝ, Ea) φ.symm (φ q))) := by
      dsimp only [L]
      rw [← mfderiv_eq_fderiv]
      have h1 := mfderiv_comp (φ q) (hc₀_diff.comp (φ.symm (φ q)) hf_diff) hφ_diff
      have h2 := mfderiv_comp (φ.symm (φ q)) hc₀_diff hf_diff
      rw [φ.left_inv hq_src] at h2
      change mfderiv 𝓘(ℝ, Ea) 𝓘(ℝ, Eb) ((c₀ ∘ f) ∘ φ.symm) (φ q) = _
      rw [h1, φ.left_inv hq_src]
      rw [h2, ContinuousLinearMap.comp_assoc]
    rw [hL_eq]
    have hc₀_inj := (mfderiv_chart_bijective hc₀ hfq_src).1
    have hφ_inj := (mfderiv_chart_symm_bijective hφ (φ.map_source hq_src)).1
    exact hc₀_inj.comp (hq_inj.comp hφ_inj)
  -- Continuous linear left inverse p₀ : Eb →L[ℝ] Ea of L
  obtain ⟨p₀, hp₀L⟩ := exists_leftInverse_clm L hL_inj
  have hp₀_surj : Function.Surjective p₀ :=
    Function.RightInverse.surjective (fun v => by
      have := DFunLike.congr_fun hp₀L v
      simpa using this)
  -- Smooth map g₀ = p₀ ∘ c₀ ∘ f has fderiv (g₀ ∘ φ.symm) (φ q) = id
  let S : Set N := f ⁻¹' W₀
  have hS_open : IsOpen S := hW₀_open.preimage hf.continuous
  have hq_S : q ∈ S := hfq_W₀
  let g₀ : N → Ea := fun z => p₀ (c₀ (f z))
  have hg₀_smooth : ContDiffAt ℝ ∞ (g₀ ∘ φ.symm) (φ q) := by
    have h1 := contMDiffAt_proj_chart_comp hf hc₀ p₀ hfq_src
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hq_src)
    have h1' : ContMDiffAt 𝓘(ℝ, Ea) 𝓘(ℝ, Ea) ∞ g₀ (φ.symm (φ q)) := by
      rwa [φ.left_inv hq_src]
    exact contMDiffAt_iff_contDiffAt.mp (h1'.comp (φ q) h2)
  have hg₀_fderiv : fderiv ℝ (g₀ ∘ φ.symm) (φ q) = ContinuousLinearMap.id ℝ Ea := by
    have hcomp_diff : DifferentiableAt ℝ (c₀ ∘ f ∘ φ.symm) (φ q) := by
      have h1 : ContMDiffAt 𝓘(ℝ, Eb) 𝓘(ℝ, Eb) ∞ c₀ (f (φ.symm (φ q))) := by
        rw [φ.left_inv hq_src]
        exact contMDiffAt_of_mem_maximalAtlas hc₀ hfq_src
      have h2 := hf (φ.symm (φ q))
      have h3 := contMDiffAt_symm_of_mem_maximalAtlas hφ (φ.map_source hq_src)
      exact (contMDiffAt_iff_contDiffAt.mp ((h1.comp _ h2).comp (φ q) h3)).differentiableAt (by simp)
    have hfun : g₀ ∘ φ.symm = p₀ ∘ (c₀ ∘ f ∘ φ.symm) := rfl
    rw [hfun, fderiv_comp (φ q) p₀.differentiableAt hcomp_diff, p₀.fderiv]
    exact hp₀L
  -- Positive volume of g₀ '' (O ∩ S) via Inverse Function Theorem
  have hpos : 0 < volume (g₀ '' (O ∩ S)) := by
    let U₀ : Set Ea := φ.target ∩ φ.symm ⁻¹' (O ∩ S)
    have hU₀ : U₀ ∈ 𝓝 (φ q) := by
      have hOS : O ∩ S ∈ 𝓝 q := Filter.inter_mem hO (hS_open.mem_nhds hq_S)
      have hcont : ContinuousAt φ.symm (φ q) :=
        φ.continuousOn_invFun.continuousAt (φ.open_target.mem_nhds (φ.map_source hq_src))
      have hpre : φ.symm ⁻¹' (O ∩ S) ∈ 𝓝 (φ q) := by
        rw [← φ.left_inv hq_src] at hOS
        exact hcont.preimage_mem_nhds hOS
      exact Filter.inter_mem (φ.open_target.mem_nhds (φ.map_source hq_src)) hpre
    have hsub : (g₀ ∘ φ.symm) '' U₀ ⊆ g₀ '' (O ∩ S) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨φ.symm u, hu.2, rfl⟩
    exact lt_of_lt_of_le (volume_pos_image_of_fderiv_id hg₀_smooth hg₀_fderiv hU₀) (measure_mono hsub)
  -- Apply Sard's theorem to find a regular value v₀ = g₀ y₀ with y₀ ∈ O ∩ S
  obtain ⟨y₀, hy₀, hreg⟩ := exists_regular_value_in_image hf hc₀ hW₀_open hW₀_src p₀ hpos
  -- Lift v₀ = g₀ y₀ to w₀ ∈ Eb with p₀ w₀ = v₀
  obtain ⟨w₀, hw₀⟩ := hp₀_surj (g₀ y₀)
  -- Construct shifted-restricted chart c_v and linear projection p : Eb →L[ℝ] (Fin a → ℝ)
  let c_v : PartialHomeomorph M Eb := restrOpenAddRight c₀ W₀ hW₀_open w₀
  have hc_v_atlas : c_v ∈ IsManifold.maximalAtlas 𝓘(ℝ, Eb) ∞ M :=
    restrOpenAddRight_mem_maximalAtlas hc₀ hW₀_open w₀
  have hc_v_src : c_v.source = W₀ := restrOpenAddRight_source c₀ W₀ hW₀_open hW₀_src w₀
  let eA : Ea ≃L[ℝ] (Fin a → ℝ) := EuclideanSpace.equiv (Fin a) ℝ
  let p : Eb →L[ℝ] (Fin a → ℝ) := eA.toContinuousLinearMap.comp p₀
  have hp_surj : Function.Surjective p := eA.surjective.comp hp₀_surj
  -- Define D and bd = ∅
  let D : Set M := {x ∈ W₀ | p (c_v x) = 0}
  refine ⟨D, ∅, ?_, ?_, ?_, ⟨y₀, hy₀.1, ?_⟩⟩
  · -- IsSliceSubmanifold Eb a D ∅
    refine ⟨Set.empty_subset D, fun x hx => ⟨c_v, p, hc_v_atlas, by rw [hc_v_src]; exact hx.1, hp_surj,
      Or.inl ⟨Set.not_mem_empty x, fun y hy => ?_⟩⟩⟩
    rw [hc_v_src] at hy
    exact ⟨⟨fun h => h.2, fun h => ⟨hy, h⟩⟩, Set.not_mem_empty y⟩
  · -- D ⊆ U
    exact fun x hx => hW₀_U hx.1
  · -- TransverseToSlice Eb Ea f a D ∅
    intro y hyD
    have hyS : y ∈ S := hyD.1
    have hpy0 : p (c_v (f y)) = 0 := hyD.2
    have hgy_eq : g₀ y = g₀ y₀ := by
      have h1 : eA (p₀ (c₀ (f y) - w₀)) = 0 := by
        simpa [p, c_v, restrOpenAddRight_apply] using hpy0
      have h2 : p₀ (c₀ (f y) - w₀) = 0 := eA.injective (by simpa using h1)
      rw [map_sub, hw₀, sub_eq_zero] at h2
      exact h2
    have hsurj_g₀ : Function.Surjective
        (mfderiv 𝓘(ℝ, Ea) 𝓘(ℝ, Ea) g₀ y) := hreg y hyS hgy_eq
    refine ⟨c_v, p, ⟨hc_v_atlas, by rwa [hc_v_src], hp_surj,
      Or.inl ⟨Set.not_mem_empty (f y), fun z hz => ?_⟩⟩, ?_⟩
    · rw [hc_v_src] at hz
      exact ⟨⟨fun h => h.2, fun h => ⟨hz, h⟩⟩, Set.not_mem_empty z⟩
    · -- mfderiv (fun z => p (c_v (f z))) y = eA ∘ mfderiv g₀ y, hence surjective
      have hfun : (fun z => p (c_v (f z))) = (fun v => eA (v - g₀ y₀)) ∘ g₀ := by
        ext z i
        change eA (p₀ (c_v (f z))) i = eA (g₀ z - g₀ y₀) i
        rw [restrOpenAddRight_apply, map_sub, hw₀]
      have hg₀_diff : MDifferentiableAt 𝓘(ℝ, Ea) 𝓘(ℝ, Ea) g₀ y :=
        (contMDiffAt_proj_chart_comp hf hc₀ p₀ (hW₀_src hyS)).mdifferentiableAt (by simp)
      have haff_diff : MDifferentiableAt 𝓘(ℝ, Ea) 𝓘(ℝ, Fin a → ℝ)
          (fun v => eA (v - g₀ y₀)) (g₀ y) := by
        have h1 : ContDiff ℝ ∞ (fun v : Ea => eA (v - g₀ y₀)) :=
          eA.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
        exact h1.contMDiff.mdifferentiableAt (by simp)
      have haff_deriv : mfderiv 𝓘(ℝ, Ea) 𝓘(ℝ, Fin a → ℝ) (fun v => eA (v - g₀ y₀)) (g₀ y) =
          eA.toContinuousLinearMap := by
        rw [mfderiv_eq_fderiv]
        have h1 : HasFDerivAt (fun v : Ea => v - g₀ y₀) (ContinuousLinearMap.id ℝ Ea) (g₀ y) :=
          (hasFDerivAt_id (g₀ y)).sub_const (g₀ y₀)
        exact ((eA.toContinuousLinearMap.hasFDerivAt).comp (g₀ y) h1).fderiv
      rw [hfun, mfderiv_comp y haff_diff hg₀_diff, haff_deriv]
      exact eA.surjective.comp hsurj_g₀
  · -- f y₀ ∈ D
    refine ⟨hy₀.2, ?_⟩
    change eA (p₀ (c_v (f y₀))) = 0
    rw [restrOpenAddRight_apply, map_sub, hw₀]
    change eA (g₀ y₀ - g₀ y₀) = 0
    simp

end ImplicitAtlas.Impl.Full.GW.TransverseSlice.Main
