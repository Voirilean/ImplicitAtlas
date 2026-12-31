import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages

/-!
# General facts used for the persistence of divisor points

Parity of the dimension of a space with a complex structure, smoothness into a finite power,
convergence of points of graphs converging in Hausdorff distance, and derivatives on a surface
computed in the preferred chart.
-/

noncomputable section
set_option autoImplicit false

open scoped Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Aux

/-- A finite dimensional real space with a complex structure has even dimension. -/
theorem even_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (h : ∀ v, A (A v) = -v) :
    ∃ n, Module.finrank ℝ E = 2 * n := by
  have h1 : A.comp A = (-1 : ℝ) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, h, LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul]
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at h2
  have h3 : Even (Module.finrank ℝ E) := by
    rcases Nat.even_or_odd (Module.finrank ℝ E) with he | ho
    · exact he
    · rw [ho.neg_one_pow] at h2
      have := mul_self_nonneg (LinearMap.det A)
      linarith
  obtain ⟨n, hn⟩ := h3
  exact ⟨n, by omega⟩

/-- A map out of a quotient of a compact space is continuous if its lift is. -/
theorem continuous_of_comp {S F Y : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace F] [T2Space F] [TopologicalSpace Y] (ν : S → F) (hν : Continuous ν)
    (honto : Function.Surjective ν) (u : F → Y) (hu : Continuous (u ∘ ν)) : Continuous u :=
  (IsClosedMap.isQuotientMap hν.isClosedMap hν honto).continuous_iff.2 hu

/-- Smoothness into a finite power is smoothness of all components. -/
theorem contMDiffOn_toPi {ι : Type*} [Fintype ι] {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M' → ι → M} {s : Set M'}
    (hf : ∀ i, ContMDiffOn I' I ∞ (fun x => f x i) s) :
    ContMDiffOn I' (ModelWithCorners.pi (fun _ : ι => I)) ∞ f s := by
  intro x hx
  rw [contMDiffWithinAt_iff]
  refine ⟨continuousWithinAt_pi.2 fun i => (hf i x hx).continuousWithinAt, ?_⟩
  refine contDiffWithinAt_pi.2 fun i => ?_
  exact ((contMDiffWithinAt_iff.1 (hf i x hx)).2)

/-- Points of sets converging in Hausdorff distance to a compact set converge to a point of it
along an ultrafilter. -/
theorem tendsto_of_hausdorff {Z : Type*} [MetricSpace Z] {K : Type*} (l : Ultrafilter K)
    (G : K → Set Z) (G0 : Set Z) (hG0 : IsCompact G0)
    (hG : Tendsto (fun k => EMetric.hausdorffEdist (G k) G0) (l : Filter K) (𝓝 0)) (g : K → Z)
    (hg : ∀ᶠ k in (l : Filter K), g k ∈ G k) : ∃ w ∈ G0, Tendsto g (l : Filter K) (𝓝 w) := by
  have hb : ∀ᶠ k in (l : Filter K),
      EMetric.infEdist (g k) G0 ≤ EMetric.hausdorffEdist (G k) G0 := by
    filter_upwards [hg] with k hk
    exact EMetric.infEdist_le_hausdorffEdist_of_mem hk
  have hne : G0.Nonempty := by
    have h1 : ∀ᶠ k in (l : Filter K), EMetric.hausdorffEdist (G k) G0 < 1 :=
      hG.eventually (Iio_mem_nhds zero_lt_one)
    obtain ⟨k, hk1, hk2⟩ := (h1.and hb).exists
    rcases G0.eq_empty_or_nonempty with h0 | h0
    · rw [h0, EMetric.infEdist_empty] at hk2
      rw [h0] at hk1
      exact absurd (lt_of_le_of_lt hk2 hk1) not_top_lt
    · exact h0
  have hc : ∀ k, ∃ y ∈ G0, EMetric.infEdist (g k) G0 = edist (g k) y := fun k =>
    hG0.exists_infEdist_eq_edist hne (g k)
  choose y hyG hy using hc
  obtain ⟨w, hwG, hw⟩ := hG0.ultrafilter_le_nhds' (l.map y) (by
    rw [Ultrafilter.mem_map]
    exact Filter.univ_mem' hyG)
  have hyw : Tendsto y (l : Filter K) (𝓝 w) := hw
  refine ⟨w, hwG, ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  have h1 : Tendsto (fun k => edist (g k) (y k)) (l : Filter K) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [hb] with k hk
    rwa [hy k] at hk
  have h2 : Tendsto (fun k => edist (y k) w) (l : Filter K) (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.1 hyw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h1.add h2) (Eventually.of_forall fun _ => zero_le _)
    (Eventually.of_forall fun k => edist_triangle _ _ _)

/-- If graphs converge in Hausdorff distance to a compact graph, the values at points whose
base points converge converge to the value of the limit graph. -/
theorem tendsto_snd_of_graph {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] [T2Space T]
    (gm : AN.GraphMetric T Y) {K : Type*} (l : Filter K) (G : K → Set (T × Y))
    (G0 : Set (T × Y)) (hG0 : IsCompact G0)
    (hG : Tendsto G l (@nhds _ gm.hausdorffTopology G0)) (g : K → T × Y)
    (hg : ∀ᶠ k in l, g k ∈ G k) {c : T} (hc : Tendsto (fun k => (g k).1) l (𝓝 c))
    {y : Y} (hy : ∀ w ∈ G0, w.1 = c → w.2 = y) : Tendsto (fun k => (g k).2) l (𝓝 y) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  have hd : Tendsto (fun k => gm.hausdorffEdist (G k) G0) (U : Filter K) (𝓝 0) := by
    letI := gm.setPseudoEMetric
    have h : Tendsto G (U : Filter K) (@nhds _ gm.hausdorffTopology G0) := hG.mono_left hU
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [EMetric.tendsto_nhds.1 h ε hε] with k hk
    exact le_of_lt hk
  obtain ⟨w, hwG, hw⟩ := @tendsto_of_hausdorff (T × Y) gm.metric K U G G0
    (by rw [gm.compatible]; exact hG0) hd g (hg.filter_mono hU)
  rw [gm.compatible] at hw
  have h1 : Tendsto (fun k => (g k).1) (U : Filter K) (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp hw
  have h2 : w.1 = c := tendsto_nhds_unique h1 (hc.mono_left hU)
  have h3 : Tendsto (fun k => (g k).2) (U : Filter K) (𝓝 w.2) :=
    (continuous_snd.tendsto w).comp hw
  rwa [hy w hwG h2] at h3

/-- The derivative of a map on a Riemann surface is the derivative of its reading in the
preferred chart. -/
theorem mfderiv_comp_chart_symm {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
    (f : S → M') (w : S) (hf : MDifferentiableAt 𝓘(ℝ, ℂ) I' f w)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) I' (f ∘ (chartAt ℂ w).symm) (chartAt ℂ w w)) (v : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) I' (f ∘ (chartAt ℂ w).symm) (chartAt ℂ w w) v : E') =
      mfderiv 𝓘(ℝ, ℂ) I' f w v := by
  have h : (f ∘ (chartAt ℂ w).symm) (chartAt ℂ w w) = f w := by
    rw [Function.comp_apply, (chartAt ℂ w).left_inv (mem_chart_source ℂ w)]
  rw [hf.mfderiv, hg.mfderiv]
  simp only [writtenInExtChartAt, h]
  rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Aux
