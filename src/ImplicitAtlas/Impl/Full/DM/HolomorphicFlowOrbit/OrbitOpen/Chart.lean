import Mathlib

/-!
# Coordinate transfer along a holomorphic curve

Let `K` be a surface charted on `ℂ` (`[ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K]`, i.e. a Riemann
surface) and let `α : ℂ → K` be a holomorphic curve (`ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α`).
Mathlib has no inverse function / open mapping theorem on manifolds, so one has to work inside a
chart `chartAt ℂ y` and transport openness back to `K` afterwards. This file collects the
elementary "chart transfer" lemmas for `α`:

* `isOpen_preimage_source` : the preimage of a chart source is open;
* `differentiableOn_chartCoord`, `differentiableAt_chartCoord` : the coordinate representation
  `chartCoord α y = fun t => chartAt ℂ y (α t)` is differentiable on / at points of that preimage;
* `image_eq_symm_image`, `mapsTo_target` : the exact image identity
  `(chartAt ℂ y).symm '' (chartCoord α y '' s) = α '' s` for `s` inside the preimage;
* `differentiableAt_chart_comp`, `deriv_chart_comp` : the chain rule for a holomorphic self-map
  `h : K → K`, expressed in the charts centred at `y` and `h y`;
* `deriv_coordChange` : the coordinate-change formula between two charts.

Everything is a direct consequence of `contMDiffAt_iff_of_mem_source` and of the smoothness of
charts (`contMDiffOn_chart`, `contMDiffOn_chart_symm`).
-/

open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Chart

/-- The coordinate representation of a curve `α : ℂ → K` in the chart centred at `y : K`. -/
def chartCoord {K : Type} [TopologicalSpace K] [ChartedSpace ℂ K] (α : ℂ → K) (y : K) : ℂ → ℂ :=
  fun t => chartAt ℂ y (α t)

variable {K : Type} [TopologicalSpace K] [ChartedSpace ℂ K]

/-- (i) The preimage of a chart source under a holomorphic curve is open. -/
theorem isOpen_preimage_source {α : ℂ → K} (hα : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α) (y : K) :
    IsOpen (α ⁻¹' (chartAt ℂ y).source) :=
  hα.continuous.isOpen_preimage _ (chartAt ℂ y).open_source

/-- (ii') The coordinate representation of a holomorphic curve is differentiable at every point of
the preimage of the chart source. -/
theorem differentiableAt_chartCoord [IsManifold 𝓘(ℂ, ℂ) ω K] {α : ℂ → K}
    (hα : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α) (y : K) {t : ℂ} (ht : α t ∈ (chartAt ℂ y).source) :
    DifferentiableAt ℂ (chartCoord α y) t := by
  have h2 := ((contMDiffAt_iff_of_mem_source (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (x := t) (y := y)
    (mem_chart_source ℂ t) ht).mp hα.contMDiffAt).2
  rw [extChartAt_model_space_eq_id ℂ t] at h2
  simp only [PartialEquiv.refl_symm, Function.comp_id, id_eq, modelWithCornersSelf_coe,
    Set.range_id, mfld_simps, contDiffWithinAt_univ] at h2
  exact h2.differentiableAt le_top

/-- (ii) The coordinate representation of a holomorphic curve is differentiable on the preimage
of the chart source. -/
theorem differentiableOn_chartCoord [IsManifold 𝓘(ℂ, ℂ) ω K] {α : ℂ → K}
    (hα : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α) (y : K) :
    DifferentiableOn ℂ (chartCoord α y) (α ⁻¹' (chartAt ℂ y).source) :=
  fun _ ht => (differentiableAt_chartCoord hα y ht).differentiableWithinAt

/-- (iii) On a set inside the preimage of the chart source, applying the chart inverse restores
the original set: `(chartAt ℂ y).symm '' (chartCoord α y '' s) = α '' s`. -/
theorem image_eq_symm_image {α : ℂ → K} (y : K) {s : Set ℂ}
    (hs : s ⊆ α ⁻¹' (chartAt ℂ y).source) :
    (chartAt ℂ y).symm '' (chartCoord α y '' s) = α '' s := by
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, ((chartAt ℂ y).left_inv (hs ht)).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨chartCoord α y t, ⟨t, ht, rfl⟩, (chartAt ℂ y).left_inv (hs ht)⟩

/-- (iii') `chartCoord α y` maps a set inside the preimage of the chart source into the chart
target. -/
theorem mapsTo_target {α : ℂ → K} (y : K) {s : Set ℂ} (hs : s ⊆ α ⁻¹' (chartAt ℂ y).source) :
    Set.MapsTo (chartCoord α y) s (chartAt ℂ y).target :=
  fun _ ht => (chartAt ℂ y).map_source (hs ht)

/-- (iv-a) The local representative of a holomorphic self-map `h : K → K` in the charts centred at
`y` and `h y` is differentiable at the coordinate of `α t`. -/
-- `_hα` is not needed here (the point `α t` is placed in the chart source by `ht₁`), but it is kept
-- so that the signature matches the target verbatim.
theorem differentiableAt_chart_comp [IsManifold 𝓘(ℂ, ℂ) ω K] {α : ℂ → K}
    (_hα : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α) {h : K → K} (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (y : K)
    {t : ℂ} (ht₁ : α t ∈ (chartAt ℂ y).source) (ht₂ : h (α t) ∈ (chartAt ℂ (h y)).source) :
    DifferentiableAt ℂ (fun z => chartAt ℂ (h y) (h ((chartAt ℂ y).symm z))) (chartCoord α y t) := by
  have h2 := ((contMDiffAt_iff_of_mem_source (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (x := y) (x' := α t)
    (y := h y) ht₁ ht₂).mp hh.contMDiffAt).2
  simp only [mfld_simps, contDiffWithinAt_univ] at h2
  exact h2.differentiableAt le_top

/-- (iv-b) Chain rule: the derivative of the coordinate representation of `h ∘ α` in the chart
centred at `h y` factors through the chart centred at `y`. -/
theorem deriv_chart_comp [IsManifold 𝓘(ℂ, ℂ) ω K] {α : ℂ → K}
    (hα : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α) {h : K → K} (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (y : K)
    {t : ℂ} (ht₁ : α t ∈ (chartAt ℂ y).source) (ht₂ : h (α t) ∈ (chartAt ℂ (h y)).source) :
    deriv (chartCoord (h ∘ α) (h y)) t =
      deriv (fun z => chartAt ℂ (h y) (h ((chartAt ℂ y).symm z))) (chartCoord α y t) *
        deriv (chartCoord α y) t := by
  have heq : chartCoord (h ∘ α) (h y) =ᶠ[𝓝 t]
      (fun z => chartAt ℂ (h y) (h ((chartAt ℂ y).symm z))) ∘ chartCoord α y := by
    filter_upwards [(isOpen_preimage_source hα y).mem_nhds ht₁] with z hz
    show chartAt ℂ (h y) (h (α z)) =
      chartAt ℂ (h y) (h ((chartAt ℂ y).symm (chartAt ℂ y (α z))))
    rw [(chartAt ℂ y).left_inv hz]
  rw [heq.deriv_eq, deriv_comp t (differentiableAt_chart_comp hα hh y ht₁ ht₂)
     (differentiableAt_chartCoord hα y ht₁)]

/-- (v) Coordinate-change formula: the derivative of the coordinate representation of `α` in the
chart centred at `y` is obtained from the one in the chart centred at `y'` through the derivative
of the transition map `chartAt ℂ y ∘ (chartAt ℂ y').symm`. -/
theorem deriv_coordChange [IsManifold 𝓘(ℂ, ℂ) ω K] {α : ℂ → K}
    (hα : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω α) (y y' : K) {t : ℂ}
    (hty : α t ∈ (chartAt ℂ y).source) (hty' : α t ∈ (chartAt ℂ y').source) :
    deriv (chartCoord α y) t =
      deriv (fun z => chartAt ℂ y ((chartAt ℂ y').symm z)) (chartCoord α y' t) *
        deriv (chartCoord α y') t := by
  have hopen : IsOpen ((chartAt ℂ y').target ∩ (chartAt ℂ y').symm ⁻¹' (chartAt ℂ y).source) :=
    (chartAt ℂ y').continuousOn_symm.isOpen_inter_preimage (chartAt ℂ y').open_target
      (chartAt ℂ y).open_source
  have hmem : chartCoord α y' t ∈
      (chartAt ℂ y').target ∩ (chartAt ℂ y').symm ⁻¹' (chartAt ℂ y).source := by
    refine ⟨(chartAt ℂ y').map_source hty', ?_⟩
    show (chartAt ℂ y').symm (chartAt ℂ y' (α t)) ∈ (chartAt ℂ y).source
    rw [(chartAt ℂ y').left_inv hty']
    exact hty
  -- the transition map is `ω`-smooth on the overlap of the two charts
  have hcomp : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ((chartAt ℂ y) ∘ (chartAt ℂ y').symm : ℂ → ℂ)
      ((chartAt ℂ y').target ∩ (chartAt ℂ y').symm ⁻¹' (chartAt ℂ y).source) :=
    (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := y)).comp
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := y')).mono Set.inter_subset_left)
      (fun _ hz => hz.2)
  have hF : DifferentiableAt ℂ (fun z => chartAt ℂ y ((chartAt ℂ y').symm z)) (chartCoord α y' t) :=
    (contMDiffOn_iff_contDiffOn.mp hcomp).differentiableOn le_top |>.differentiableAt
      (hopen.mem_nhds hmem)
  have heq : chartCoord α y =ᶠ[𝓝 t]
      (fun z => chartAt ℂ y ((chartAt ℂ y').symm z)) ∘ chartCoord α y' := by
    filter_upwards [(isOpen_preimage_source hα y').mem_nhds hty'] with z hz
    show chartAt ℂ y (α z) = chartAt ℂ y ((chartAt ℂ y').symm (chartAt ℂ y' (α z)))
    rw [(chartAt ℂ y').left_inv hz]
  rw [heq.deriv_eq, deriv_comp t hF (differentiableAt_chartCoord hα y' hty')]

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.OrbitOpen.Chart
