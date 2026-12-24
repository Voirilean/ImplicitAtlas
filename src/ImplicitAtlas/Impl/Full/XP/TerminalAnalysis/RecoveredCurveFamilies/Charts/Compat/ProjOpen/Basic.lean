import ImplicitAtlas.Specs.Full.DM.CurveFamilyData

/-!
# The projection of a nodal family of stable curves is open

Deligne–Mumford 1969 §1, Lemma (1.4).  At a smooth point of a fibre the projection is a
submersion; at a node it is the model `(x, y, s) ↦ (x y, s)`, which is open at the origin because
every complex number has a square root.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-- A smooth map between manifolds without boundary is open at a point where its derivative is
surjective. -/
theorem map_nhds_eq_of_surjective_mfderiv {E F M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
    [ChartedSpace F N] {f : M → N} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (c : M)
    (hs : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f c)) :
    Filter.map f (𝓝 c) = 𝓝 (f c) := by
  have hr : Set.range 𝓘(ℝ, E) = Set.univ := by simp
  have hr' : Set.range 𝓘(ℝ, F) = Set.univ := by simp
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f c := hf c
  have hd : ContDiffAt ℝ ∞ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) c f)
      (extChartAt 𝓘(ℝ, E) c c) := by
    have h := (contMDiffAt_iff.mp hc).2
    rw [hr, contDiffWithinAt_univ] at h
    exact h
  have hm : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f c =
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) c f) (extChartAt 𝓘(ℝ, E) c c) := by
    rw [(hc.mdifferentiableAt (by exact_mod_cast le_top)).mfderiv, hr, fderivWithin_univ]
  have hsurj : LinearMap.range (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) c f)
      (extChartAt 𝓘(ℝ, E) c c)) = ⊤ := by
    refine LinearMap.range_eq_top.mpr ?_
    rw [hm] at hs
    exact hs
  have hstrict := hd.hasStrictFDerivAt (by exact_mod_cast le_top)
  have hmap := hstrict.map_nhds_eq_of_surj hsurj
  have hx : (extChartAt 𝓘(ℝ, E) c).symm (extChartAt 𝓘(ℝ, E) c c) = c := extChartAt_to_inv c
  have h1 : Filter.map (extChartAt 𝓘(ℝ, E) c).symm (𝓝 (extChartAt 𝓘(ℝ, E) c c)) = 𝓝 c := by
    have h := map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℝ, E)) c
    rwa [hr, nhdsWithin_univ] at h
  have h2 : Filter.map (extChartAt 𝓘(ℝ, F) (f c)).symm
      (𝓝 (extChartAt 𝓘(ℝ, F) (f c) (f c))) = 𝓝 (f c) := by
    have h := map_extChartAt_symm_nhdsWithin_range (I := 𝓘(ℝ, F)) (f c)
    rwa [hr', nhdsWithin_univ] at h
  have h3 : (fun x => f ((extChartAt 𝓘(ℝ, E) c).symm x))
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) c c)]
        (fun x => (extChartAt 𝓘(ℝ, F) (f c)).symm
          (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) c f x)) := by
    have hcont : ContinuousAt (fun x => f ((extChartAt 𝓘(ℝ, E) c).symm x))
        (extChartAt 𝓘(ℝ, E) c c) := by
      refine ContinuousAt.comp (g := f) ?_ (continuousAt_extChartAt_symm c)
      exact hf.continuous.continuousAt
    have hmem : (fun x => f ((extChartAt 𝓘(ℝ, E) c).symm x)) ⁻¹'
        (extChartAt 𝓘(ℝ, F) (f c)).source ∈ 𝓝 (extChartAt 𝓘(ℝ, E) c c) := by
      refine hcont.preimage_mem_nhds ?_
      rw [hx]
      exact extChartAt_source_mem_nhds (f c)
    filter_upwards [hmem] with x hxm
    exact ((extChartAt 𝓘(ℝ, F) (f c)).left_inv hxm).symm
  have hφc : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) c f (extChartAt 𝓘(ℝ, E) c c) =
      extChartAt 𝓘(ℝ, F) (f c) (f c) := by
    change extChartAt 𝓘(ℝ, F) (f c)
      (f ((extChartAt 𝓘(ℝ, E) c).symm (extChartAt 𝓘(ℝ, E) c c))) = _
    rw [hx]
  calc Filter.map f (𝓝 c)
      = Filter.map f (Filter.map (extChartAt 𝓘(ℝ, E) c).symm
          (𝓝 (extChartAt 𝓘(ℝ, E) c c))) := by rw [h1]
    _ = Filter.map (fun x => f ((extChartAt 𝓘(ℝ, E) c).symm x))
          (𝓝 (extChartAt 𝓘(ℝ, E) c c)) := Filter.map_map
    _ = Filter.map (fun x => (extChartAt 𝓘(ℝ, F) (f c)).symm
          (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) c f x))
          (𝓝 (extChartAt 𝓘(ℝ, E) c c)) := Filter.map_congr h3
    _ = Filter.map (extChartAt 𝓘(ℝ, F) (f c)).symm
          (Filter.map (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) c f)
            (𝓝 (extChartAt 𝓘(ℝ, E) c c))) := Filter.map_map.symm
    _ = 𝓝 (f c) := by rw [hmap, hφc, h2]

/-- Deligne–Mumford 1969 §1, Lemma (1.4): the projection of the family is an open map. -/
theorem proj_isOpenMap (g n : ℕ) (Q : ImplicitAtlas.Full.DM.CurveFamilyData g n) :
    IsOpenMap Q.F.proj := by
  refine isOpenMap_iff_nhds_le.mpr fun c => ?_
  by_cases hc : c ∈ Q.F.smoothLocus 𝓘(ℝ, ImplicitAtlas.Full.DM.BaseModel g n)
      𝓘(ℝ, ImplicitAtlas.Full.DM.TotalModel g n)
  · exact (map_nhds_eq_of_surjective_mfderiv Q.geom.projection c hc).ge
  · obtain ⟨k, a, b, hca, ha0, hm, -, -, -, -, heq⟩ := Q.geom.nodes c hc
    intro s hs
    have hbp : Q.F.proj c ∈ b.source := hm hca
    have hb0 : b (Q.F.proj c) = 0 := by
      rw [heq c hca, ha0]
      simp
    have hU : a '' (Q.F.proj ⁻¹' s ∩ a.source) ∈ 𝓝 (0 : ℂ × ℂ × (Fin k → ℂ)) := by
      rw [← ha0, ← a.map_nhds_eq hca]
      exact Filter.image_mem_map (Filter.inter_mem hs (a.open_source.mem_nhds hca))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hN : b.symm ⁻¹' s ∈ 𝓝 (b (Q.F.proj c)) := by
      rw [hb0]
      refine Metric.mem_nhds_iff.mpr ⟨min (ε / 2) ((ε / 2) ^ 2),
        lt_min (by positivity) (by positivity), fun z hz => ?_⟩
      rw [mem_ball_zero_iff, lt_min_iff] at hz
      have h1 : ‖z.1‖ < (ε / 2) ^ 2 := lt_of_le_of_lt (norm_fst_le z) hz.2
      have h2 : ‖z.2‖ < ε / 2 := lt_of_le_of_lt (norm_snd_le z) hz.1
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (n := 2) (by norm_num)
      have hxn : ‖x‖ < ε / 2 := by
        have h : ‖x‖ ^ 2 < (ε / 2) ^ 2 := by
          rw [← norm_pow, hx]
          exact h1
        nlinarith [norm_nonneg x]
      have hmem : ((x, x, z.2) : ℂ × ℂ × (Fin k → ℂ)) ∈ Metric.ball 0 ε := by
        rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
        exact max_lt (show ‖x‖ < ε by linarith)
          (max_lt (show ‖x‖ < ε by linarith) (show ‖z.2‖ < ε by linarith))
      obtain ⟨y, ⟨hys, hya⟩, hay⟩ := hball hmem
      have hbz : b (Q.F.proj y) = z := by
        rw [heq y hya, hay]
        exact Prod.ext (show x * x = z.1 by rw [← hx, sq]) rfl
      change b.symm z ∈ s
      rw [← hbz, b.left_inv (hm hya)]
      exact hys
    have h := b.symm.map_nhds_eq (b.map_source hbp)
    rw [b.left_inv hbp] at h
    rw [← h]
    exact hN

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic
