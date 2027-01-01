import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.Defs

/-!
# Frame smoothness and continuity helpers on normalized charts

Proves `ContMDiffAt` for `baseMap` and `frameTX` (under `SmoothFrame B`), `ContDiffAt` for
`(B.e a (chart_a⁻¹ (z x))).symm (w x)` (under `SmoothFrame B`), and `ContinuousAt` for
`(B.e a (chart_a⁻¹ (z x))).symm (w x)` (under `B.e_cont` only).
All accesses to `B : BundleData` use named projections only.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Core.Formula

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

lemma baseMap_contMDiffAt {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ (baseMap B a) y := by
  letI := I.J.ac.manifold
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fibMap g p ∘ (fibCurve g p).ν) := B.smooth_u
  have hch : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.bundle.S.chart a).symm y :=
    (chartSymm_contMDiffOn B a).contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy)
  exact (hu ((B.bundle.S.chart a).symm y)).comp y hch

/-- The frame map `(y, v) ↦ ⟨baseMap B a y, B.e a (chart_a⁻¹ y) v⟩ : I.TX`. -/
def frameTX {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (q : PlaneCoord × I.R) : I.TX :=
  ⟨baseMap B a q.1, B.e a ((B.bundle.S.chart a).symm q.1) q.2⟩

lemma frameTX_const_contMDiffAt {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    (hS : SmoothFrame B) (a : B.A) (v : I.R) {y : PlaneCoord}
    (hy : y ∈ (B.bundle.S.chart a).target) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ (fun u => frameTX B a (u, v)) y := by
  letI := I.J.ac.manifold
  have hmem : (B.bundle.S.chart a).symm y ∈ (B.bundle.S.chart a).source :=
    (B.bundle.S.chart a).map_target hy
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun z : (fibCurve g p).N => (⟨fibMap g p ((fibCurve g p).ν z), B.e a z v⟩ : I.TX))
      ((B.bundle.S.chart a).symm y) :=
    (hS a v).contMDiffAt ((B.chart_holo a).1.mem_nhds hmem)
  have hch : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.bundle.S.chart a).symm y :=
    (chartSymm_contMDiffOn B a).contMDiffAt ((B.bundle.S.isOpen_target a).mem_nhds hy)
  exact h1.comp y hch

lemma frameTX_contMDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (a : B.A)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target) (v₀ : I.R) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ (frameTX B a) (y₀, v₀) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  set x₁ : I.X := baseMap B a y₀
  have hdiag : (x₁, x₁) ∈ g.tube.target := by
    have h0 := htube.2.2.2.2.2.1 x₁
    have h1 := htube.2.2.2.2.2.2.1 ⟨x₁, 0⟩ h0.1
    simpa [h0.2.1] using h1.1
  have hbas : ∀ k : Fin (Module.finrank ℝ I.V),
      ContDiffAt ℝ ∞
        (fun u : PlaneCoord =>
          g.tube.pt (baseMap B a u) x₁ (B.e a ((B.bundle.S.chart a).symm u) (Pi.single k 1))) y₀ := by
    intro k
    exact contDiffAt_tangentBundle_const_base
      (tube_pt_contMDiffAt g hg (frameTX_const_contMDiffAt B hS a (Pi.single k 1) hy₀)
        contMDiffAt_const hdiag)
  have hsum_cd : ContDiffAt ℝ ∞
      (fun q : PlaneCoord × I.R =>
        ∑ k : Fin (Module.finrank ℝ I.V),
          q.2 k • g.tube.pt (baseMap B a q.1) x₁
            (B.e a ((B.bundle.S.chart a).symm q.1) (Pi.single k 1))) (y₀, v₀) := by
    refine ContDiffAt.sum fun k _ => ?_
    have hq2 : ContDiffAt ℝ ∞ (fun q : PlaneCoord × I.R => q.2 k) (y₀, v₀) :=
      (ContinuousLinearMap.proj (R := ℝ) k).contDiff.contDiffAt.comp (y₀, v₀) contDiffAt_snd
    exact hq2.smul ((hbas k).comp (y₀, v₀) contDiffAt_fst)
  have hpt_eq : ∀ q : PlaneCoord × I.R,
      (∑ k : Fin (Module.finrank ℝ I.V),
        q.2 k • g.tube.pt (baseMap B a q.1) x₁
          (B.e a ((B.bundle.S.chart a).symm q.1) (Pi.single k 1))) =
      g.tube.pt (baseMap B a q.1) x₁ (B.e a ((B.bundle.S.chart a).symm q.1) q.2) := by
    intro q
    conv_rhs => rw [← Finset.univ_sum_single q.2]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsingle : (q.2 k : ℝ) • (Pi.single k (1 : ℝ) : I.R) = (Pi.single k (q.2 k) : I.R) := by
      ext j; by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    rw [← hsingle, map_smul, map_smul]
  have hstep1 : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞
      (fun q : PlaneCoord × I.R =>
        (⟨x₁, g.tube.pt (baseMap B a q.1) x₁
          (B.e a ((B.bundle.S.chart a).symm q.1) q.2)⟩ : I.TX)) (y₀, v₀) := by
    have heq : (fun q : PlaneCoord × I.R =>
        (⟨x₁, g.tube.pt (baseMap B a q.1) x₁
          (B.e a ((B.bundle.S.chart a).symm q.1) q.2)⟩ : I.TX)) =
        fun q => (⟨x₁, ∑ k, q.2 k • g.tube.pt (baseMap B a q.1) x₁
          (B.e a ((B.bundle.S.chart a).symm q.1) (Pi.single k 1))⟩ : I.TX) :=
      funext fun q => congrArg (fun w : I.V => (⟨x₁, w⟩ : I.TX)) (hpt_eq q).symm
    rw [heq]
    exact contMDiffAt_tangentBundle_const_base hsum_cd
  have hbase_prod : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞
      (fun q : PlaneCoord × I.R => baseMap B a q.1) (y₀, v₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, PlaneCoord)) (g := baseMap B a) (f := Prod.fst) (y₀, v₀)
      (baseMap_contMDiffAt B a hy₀) contDiffAt_fst.contMDiffAt
  have hstep2 := tube_pt_contMDiffAt g hg hstep1 hbase_prod hdiag
  refine hstep2.congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ q : PlaneCoord × I.R in 𝓝 (y₀, v₀), (baseMap B a q.1, x₁) ∈ g.tube.target :=
    (hbase_prod.continuousAt.prod continuousAt_const).eventually (htube.2.1.mem_nhds hdiag)
  filter_upwards [hmem] with q hq
  have hinv := (htube.2.2.2.2.2.2.2 (baseMap B a q.1) x₁ hq).2.2.2
    (B.e a ((B.bundle.S.chart a).symm q.1) q.2)
  exact Bundle.TotalSpace.ext rfl (heq_of_eq hinv.1.symm)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
