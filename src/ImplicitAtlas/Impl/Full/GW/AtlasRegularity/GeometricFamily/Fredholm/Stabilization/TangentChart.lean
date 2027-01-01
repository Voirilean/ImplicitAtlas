import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.Iso

/-!
# Tangent-bundle `extChartAt` evaluation lemmas

Lightweight manifold chart helpers shared by `TargetLocal` and `VelChart`.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

/-- In any smooth manifold `X` modelled on `E`, `extChartAt` on `TX` at `⟨x₀, 0⟩` reads off
`(chartAt E x₀ x, mfderiv (chartAt E x₀) x v)`. -/
lemma extChartAt_tangent_val {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (x₀ : M) {x : M} (hx : x ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) x) :
    extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ⟨x, v⟩ =
      (chartAt E x₀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x v) := by
  haveI : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (mod_cast le_top)
  ext
  · rfl
  · change (tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E x) (achart E x₀) x v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x v
    have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x :=
      ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, E)) (H := E) (x := x₀)).mdifferentiableOn
        (mod_cast le_top)).mdifferentiableAt ((chartAt E x₀).open_source.mem_nhds hx)
    rw [mfderiv, if_pos hd]
    rfl

lemma extChartAt_tangent_symm_val_and_mem {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (x₀ : M) {q : E} (hq : q ∈ (chartAt E x₀).target) (v : E) :
    (q, v) ∈ (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).target ∧
    (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).symm (q, v) =
      ⟨(chartAt E x₀).symm q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm q v⟩ := by
  haveI : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c := chartAt E x₀
  set x := c.symm q
  have hx : x ∈ c.source := c.map_target hq
  have hmem : (⟨x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈
      (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).source := by
    rw [extChartAt_source]
    simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
      PartialHomeomorph.prod_source, PartialHomeomorph.refl_source, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true]
    refine ⟨hx, ?_⟩
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, _⟩).1 ∈ c.source
    rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).coe_fst
      (by rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).source_eq]; exact hx)]
    exact hx
  have hmap : extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)
      ⟨x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q v⟩ = (q, v) := by
    rw [extChartAt_tangent_val x₀ hx]
    ext
    · exact c.right_inv hq
    · have hev : c ∘ c.symm =ᶠ[𝓝 q] id :=
        Filter.eventually_of_mem (c.open_target.mem_nhds hq) fun y hy => c.right_inv hy
      have hd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x :=
        ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, E)) (H := E) (x := x₀)).mdifferentiableOn
          (mod_cast le_top)).mdifferentiableAt (c.open_source.mem_nhds hx)
      have hd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q :=
        ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, E)) (H := E) (x := x₀)).mdifferentiableOn
          (mod_cast le_top)).mdifferentiableAt (c.open_target.mem_nhds hq)
      have hcid : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm q) =
          ContinuousLinearMap.id ℝ E := by
        have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) q hd1 hd2
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c ∘ c.symm) q = _ at hcomp
        rw [hev.mfderiv_eq, mfderiv_id] at hcomp
        exact hcomp.symm
      exact congrArg (fun L => L v) hcid
  refine ⟨hmap ▸ (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).map_source hmem, ?_⟩
  rw [← hmap]
  exact (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).left_inv hmem

lemma extChartAt_tangent_symm_val {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (x₀ : M) {q : E} (hq : q ∈ (chartAt E x₀).target) (v : E) :
    (extChartAt 𝓘(ℝ, E).tangent (⟨x₀, 0⟩ : TangentBundle 𝓘(ℝ, E) M)).symm (q, v) =
      ⟨(chartAt E x₀).symm q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm q v⟩ :=
  (extChartAt_tangent_symm_val_and_mem x₀ hq v).2

lemma mfderiv_chart_symm_comp_chart {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (x₀ : M) {x : M} (hx : x ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm (chartAt E x₀ x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀) x v) = v := by
  haveI : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (mod_cast le_top)
  let c := chartAt E x₀
  have hev : c.symm ∘ c =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem (c.open_source.mem_nhds hx) fun y hy => c.left_inv hy
  have hd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x) :=
    ((contMDiffOn_chart_symm (n := ∞) (I := 𝓘(ℝ, E)) (H := E) (x := x₀)).mdifferentiableOn
      (mod_cast le_top)).mdifferentiableAt (c.open_target.mem_nhds (c.map_source hx))
  have hd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c x :=
    ((contMDiffOn_chart (n := ∞) (I := 𝓘(ℝ, E)) (H := E) (x := x₀)).mdifferentiableOn
      (mod_cast le_top)).mdifferentiableAt (c.open_source.mem_nhds hx)
  have hcid : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) := by
    rw [← mfderiv_comp x hd1 hd2, hev.mfderiv_eq, mfderiv_id]
  exact congrArg (fun L => L v) hcid

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
