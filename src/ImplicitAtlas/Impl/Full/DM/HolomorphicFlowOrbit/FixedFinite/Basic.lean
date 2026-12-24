import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Fixed points of nontrivial holomorphic flows on compact Riemann surfaces

A non-identity holomorphic self-map of a compact connected Riemann surface has
only finitely many fixed points (identity theorem in coordinate charts).
Consequently a nontrivial holomorphic `ℂ`-flow has a finite fixed set.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit

variable {K : Type} [TopologicalSpace K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K]

/-- At a fixed point, a holomorphic self-map is either the identity on a neighbourhood
or has no other fixed point nearby. -/
theorem eventually_eq_or_eventually_ne_of_fixed {f : K → K}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) {p : K} (hp : f p = p) :
    (∀ᶠ q in 𝓝 p, f q = q) ∨ (∀ᶠ q in 𝓝[≠] p, f q ≠ q) := by
  set e := chartAt ℂ p with he
  set g : ℂ → ℂ := fun z => e (f (e.symm z)) with hg
  set V : Set ℂ := e.target ∩ e.symm ⁻¹' (f ⁻¹' e.source) with hV
  have hVo : IsOpen V :=
    e.isOpen_inter_preimage_symm (e.open_source.preimage hf.continuous)
  have hps : p ∈ e.source := mem_chart_source ℂ p
  have hzV : e p ∈ V := by
    refine ⟨e.map_source hps, ?_⟩
    change f (e.symm (e p)) ∈ e.source
    rw [e.left_inv hps, hp]
    exact hps
  have hcd : ContDiffOn ℂ ω g V := by
    have h := (contMDiff_iff.mp hf).2 p p
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, PartialHomeomorph.toFun_eq_coe,
      PartialHomeomorph.coe_coe_symm] at h
    exact h
  have han : AnalyticAt ℂ (fun z => g z - z) (e p) :=
    (((hcd.differentiableOn le_top).analyticOnNhd hVo) (e p) hzV).sub analyticAt_id
  -- transfer between points near `p` and coordinates near `e p`
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ e.source ∧ f q ∈ e.source := by
    refine (e.open_source.eventually_mem hps).and ?_
    exact hf.continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (by rw [hp]; exact hps))
  have htr : ∀ q, q ∈ e.source → f q ∈ e.source → (f q = q ↔ g (e q) - e q = 0) := by
    intro q hq hfq
    have hgq : g (e q) = e (f q) := by simp only [hg, e.left_inv hq]
    rw [hgq, sub_eq_zero]
    exact ⟨fun h => by rw [h], fun h => e.injOn hfq hq h⟩
  have hec : ContinuousAt e p := e.continuousAt hps
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    filter_upwards [hec.eventually h, hnear] with q hq hn
    exact (htr q hn.1 hn.2).mpr hq
  · right
    have hmap : Tendsto e (𝓝[≠] p) (𝓝[≠] (e p)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hec.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      have h1 : ∀ᶠ q in 𝓝[≠] p, q ∈ e.source :=
        nhdsWithin_le_nhds (e.open_source.eventually_mem hps)
      filter_upwards [h1, self_mem_nhdsWithin] with q hq hne
      exact fun hqe => hne (e.injOn hq hps hqe)
    filter_upwards [hmap.eventually h, nhdsWithin_le_nhds hnear] with q hq hn
    exact fun hfix => hq ((htr q hn.1 hn.2).mp hfix)

/-- A non-identity holomorphic self-map of a compact connected Riemann surface has
finitely many fixed points. -/
theorem fixedPoints_finite_of_ne_id [T2Space K] [CompactSpace K] [ConnectedSpace K]
    {f : K → K} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (hne : ∃ x, f x ≠ x) :
    {x : K | f x = x}.Finite := by
  have hFc : IsClosed {x : K | f x = x} := isClosed_eq hf.continuous continuous_id
  set U : Set K := {x | ∀ᶠ q in 𝓝 x, f q = q} with hU
  have hUo : IsOpen U := isOpen_setOf_eventually_nhds
  have hUF : U ⊆ {x : K | f x = x} := fun x hx => Filter.Eventually.self_of_nhds hx
  have hUc : IsClosed U := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hfx : f x = x := closure_minimal hUF hFc hx
    rcases eventually_eq_or_eventually_ne_of_fixed hf hfx with h | h
    · exact h
    · by_contra hxU
      rw [mem_closure_iff_nhds] at hx
      rw [eventually_nhdsWithin_iff] at h
      obtain ⟨y, hy, hyU⟩ := hx _ h
      have hyx : y ≠ x := fun e => hxU (e ▸ hyU)
      exact hy hyx (hUF hyU)
  have hUe : U = ∅ := by
    rcases isClopen_iff.mp ⟨hUc, hUo⟩ with h | h
    · exact h
    · obtain ⟨x, hx⟩ := hne
      exact absurd (hUF (h ▸ mem_univ x)) hx
  have hdisc : DiscreteTopology {x : K | f x = x} := by
    refine discreteTopology_subtype_iff.mpr fun x hx => ?_
    rcases eventually_eq_or_eventually_ne_of_fixed hf hx with h | h
    · have hxU : x ∈ U := h
      rw [hUe] at hxU
      exact hxU.elim
    · rw [inf_principal_eq_bot]
      exact h
  haveI : CompactSpace {x : K | f x = x} := isCompact_iff_compactSpace.mp hFc.isCompact
  haveI : Finite {x : K | f x = x} := finite_of_compact_of_discrete
  exact Set.toFinite _

/-- A holomorphic `ℂ`-flow which is not trivial has a finite fixed set. -/
theorem fixedSet_finite (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K]
    (Φ : ℂ → K → K) (_hc : Continuous (fun p : ℂ × K => Φ p.1 p.2))
    (hx : ∀ t, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Φ t))
    (_ht : ∀ x, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun t => Φ t x))
    (_h0 : ∀ x, Φ 0 x = x) (_hadd : ∀ a b x, Φ (a + b) x = Φ a (Φ b x))
    (hne : ∃ t x, Φ t x ≠ x) : {x : K | ∀ t, Φ t x = x}.Finite := by
  obtain ⟨t, x, htx⟩ := hne
  exact (fixedPoints_finite_of_ne_id (hx t) ⟨x, htx⟩).subset fun y hy => hy t

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit
