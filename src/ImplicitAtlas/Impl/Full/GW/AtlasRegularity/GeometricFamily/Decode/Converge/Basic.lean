import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.Graph

/-! Proof of `ImplicitAtlas.Full.GW.AtlasFamilyDecode.Converge`: small zeros of the chart
operator produce Gromov–Witten tuples converging to the slice centre in the moduli topology. -/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.Basic
open AN EL DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem proved : ImplicitAtlas.Full.GW.AtlasFamilyDecode.Converge := by
  intro I g w hg hw N hN
  -- Decompose the neighbourhood `N` in the infimum topology of `GWTuple g.D.S.input`.
  have hN' : N ∈
      Filter.comap GWTuple.base (𝓝 g.D.S.center.base) ⊓
      Filter.comap GWTuple.graph (@nhds _ g.D.S.input.graphMetric.hausdorffTopology g.D.S.center.graph) ⊓
      Filter.comap (fun t : GWTuple g.D.S.input => fun i => (t.pts i).1)
        (𝓝 (fun i => (g.D.S.center.pts i).1)) ⊓
      Filter.comap GWTuple.param (𝓝 g.D.S.center.param) := by
    have h1 := @nhds_inf _
      (TopologicalSpace.induced GWTuple.base inferInstance ⊓
       TopologicalSpace.induced GWTuple.graph g.D.S.input.graphMetric.hausdorffTopology ⊓
       TopologicalSpace.induced (fun t : GWTuple g.D.S.input => fun i => (t.pts i).1) inferInstance)
      (TopologicalSpace.induced GWTuple.param inferInstance) g.D.S.center
    have h2 := @nhds_inf _
      (TopologicalSpace.induced GWTuple.base inferInstance ⊓
       TopologicalSpace.induced GWTuple.graph g.D.S.input.graphMetric.hausdorffTopology)
      (TopologicalSpace.induced (fun t : GWTuple g.D.S.input => fun i => (t.pts i).1) inferInstance) g.D.S.center
    have h3 := @nhds_inf _
      (TopologicalSpace.induced GWTuple.base inferInstance)
      (TopologicalSpace.induced GWTuple.graph g.D.S.input.graphMetric.hausdorffTopology) g.D.S.center
    have hi1 := @nhds_induced _ _ inferInstance GWTuple.base g.D.S.center
    have hi2 := @nhds_induced _ _ g.D.S.input.graphMetric.hausdorffTopology GWTuple.graph g.D.S.center
    have hi3 := @nhds_induced _ _ inferInstance (fun t : GWTuple g.D.S.input => fun i => (t.pts i).1) g.D.S.center
    have hi4 := @nhds_induced _ _ inferInstance GWTuple.param g.D.S.center
    have hEq : (𝓝 g.D.S.center : Filter (GWTuple g.D.S.input)) =
        Filter.comap GWTuple.base (𝓝 g.D.S.center.base) ⊓
        Filter.comap GWTuple.graph (@nhds _ g.D.S.input.graphMetric.hausdorffTopology g.D.S.center.graph) ⊓
        Filter.comap (fun t : GWTuple g.D.S.input => fun i => (t.pts i).1)
          (𝓝 (fun i => (g.D.S.center.pts i).1)) ⊓
        Filter.comap GWTuple.param (𝓝 g.D.S.center.param) :=
      h1.trans (by rw [h2, h3, hi1, hi2, hi3, hi4])
    exact hEq ▸ hN
  rw [Filter.mem_inf_iff] at hN'
  obtain ⟨N123, hN123, N4, hN4, rfl⟩ := hN'
  rw [Filter.mem_inf_iff] at hN123
  obtain ⟨N12, hN12, N3, hN3, rfl⟩ := hN123
  rw [Filter.mem_inf_iff] at hN12
  obtain ⟨N1, hN1, N2, hN2, rfl⟩ := hN12
  obtain ⟨U1, hU1, hU1sub⟩ := hN1
  obtain ⟨U2, hU2, hU2sub⟩ := hN2
  obtain ⟨U3, hU3, hU3sub⟩ := hN3
  obtain ⟨U4, hU4, hU4sub⟩ := hN4
  -- 1. Base convergence: `g.D.base p → g.D.S.center.base`.
  have hBase : ∀ᶠ p in 𝓝 (0 : g.D.P), g.D.base p ∈ U1 := by
    have hc : Tendsto g.D.base (𝓝 0) (𝓝 g.D.S.center.base) := by
      rw [← base_zero_eq hg]
      exact continuousAt_base_zero hg
    exact hc.eventually hU1
  -- 2. Graph Hausdorff convergence.
  obtain ⟨r2, hr2, hGraph⟩ := graph_nhds hg hw hU2
  -- 3. Marked-point convergence.
  obtain ⟨r3, hr3, hPts⟩ := pts_nhds hg hw hU3
  -- 4. Perturbation-parameter convergence: `g.D.S.center.param + w.coeff p ξ → center.param`.
  obtain ⟨C, _, hC, _, hEmb⟩ := hw.2.2.2.2.1
  obtain ⟨ε4, hε4, hball4⟩ := Metric.mem_nhds_iff.1 hU4
  let r4 := ε4 / (2 * C)
  have hr4 : 0 < r4 := div_pos hε4 (by positivity)
  have hParam : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r4 →
      (w.tuple p ξ).param ∈ U4 := by
    filter_upwards [hEmb] with p hpEmb ξ hξ
    apply hball4
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub_eq : (w.tuple p ξ).param - g.D.S.center.param = w.coeff p ξ := by
      simp [W.tuple]
    rw [hsub_eq]
    have hle : ‖w.coeff p ξ‖ ≤ C * ‖ξ‖ := (hpEmb ξ).2.1
    have hmul : C * ‖ξ‖ ≤ C * r4 := mul_le_mul_of_nonneg_left hξ hC.le
    have hval : C * r4 = ε4 / 2 := by
      dsimp [r4]
      field_simp [hC.ne']
      ring
    linarith
  -- Combine all four components.
  refine ⟨min r2 (min r3 r4), lt_min hr2 (lt_min hr3 hr4), ?_⟩
  filter_upwards [hBase, hGraph, hPts, hParam] with p hpB hpG hpP hpE ξ hξ hdom hF
  refine ⟨⟨⟨hU1sub hpB, hU2sub (hpG ξ (hξ.trans (min_le_left _ _)))⟩,
    hU3sub (hpP ξ (hξ.trans ((min_le_right _ _).trans (min_le_left _ _))) hdom hF)⟩,
    hU4sub (hpE ξ (hξ.trans ((min_le_right _ _).trans (min_le_right _ _))))⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.Basic
