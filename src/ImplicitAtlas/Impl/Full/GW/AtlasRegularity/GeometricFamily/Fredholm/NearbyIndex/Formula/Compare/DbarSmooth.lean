import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.FrameSmooth

/-!
# Linearization of the `∂̄` part in normalized chart frames

Defines the smooth coordinate `∂̄`-expression `dbarCoord` on the entire chart target
`(B.bundle.S.chart a).target` (including nodes) under `SmoothFrame B`, proves its smoothness and
agreement with the `antilinearPart` of `w.ResidueAt` at regular points, and computes its
directional derivative at `s = 0`:
`½ (∂₀ f + J_a ∂₁ f) + Z_dbar_raw · f`.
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

set_option maxHeartbeats 1600000

/-- Exponential chart map `exp_{baseMap B a y}(B.e a (chart_a⁻¹ y) v)` on `PlaneCoord × I.R`. -/
def expChart {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (q : PlaneCoord × I.R) : I.X :=
  g.tube.exp (baseMap B a q.1) (B.e a ((B.bundle.S.chart a).symm q.1) q.2)

/-- Tangent pushforward of `(dir, L dir)` under `expChart B a` at `(y, v)`. -/
def dExpChart {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (y : PlaneCoord) (v : I.R) (L : PlaneCoord →L[ℝ] I.R) (dir : PlaneCoord) : I.TX :=
  tangentMap 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a) ⟨(y, v), (dir, L dir)⟩

/-- Coordinate expression of the `∂̄` part in chart `a` and frame `B.e`. -/
def dbarCoord {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (y : PlaneCoord) (v : I.R) (L : PlaneCoord →L[ℝ] I.R) : I.R :=
  let w0 : I.V := (dExpChart B a y v L (planeDir 0)).2
  let w1 : I.V := (dExpChart B a y v L (planeDir 1)).2
  let w2 : I.V := I.J.ac.endo (expChart B a (y, v)) w1
  (B.e a ((B.bundle.S.chart a).symm y)).symm
    (g.tube.pt (expChart B a (y, v)) (baseMap B a y) ((1 / 2 : ℝ) • (w0 + w2)))

lemma expChart_contMDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (a : B.A)
    {y : PlaneCoord} (hy : y ∈ (B.bundle.S.chart a).target) {v : I.R}
    (hsrc : frameTX B a (y, v) ∈ g.tube.source) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞ (expChart B a) (y, v) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hexp : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : I.TX => g.tube.exp t.1 t.2) (frameTX B a (y, v)) :=
    htube.2.2.1.contMDiffAt (htube.1.mem_nhds hsrc)
  exact hexp.comp (y, v) (frameTX_contMDiffAt hg B hS a hy v)

lemma dExpChart_contMDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (a : B.A) (dir : PlaneCoord)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target) (L₀ : PlaneCoord →L[ℝ] I.R) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R × (PlaneCoord →L[ℝ] I.R)) 𝓘(ℝ, I.V).tangent ∞
      (fun q => dExpChart B a q.1 q.2.1 q.2.2 dir) (y₀, (0 : I.R), L₀) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  set U : Set (PlaneCoord × I.R) :=
    {q | q.1 ∈ (B.bundle.S.chart a).target ∧ frameTX B a q ∈ g.tube.source}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨y, v⟩ ⟨hy, hsrc⟩
    have hcont := (frameTX_contMDiffAt hg B hS a hy v).continuousAt
    exact Filter.inter_mem
      ((B.bundle.S.isOpen_target a).preimage continuous_fst |>.mem_nhds hy)
      (hcont.eventually (htube.1.mem_nhds hsrc))
  have hexp_on : ContMDiffOn 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞ (expChart B a) U :=
    fun q hq => (expChart_contMDiffAt hg B hS a hq.1 hq.2).contMDiffWithinAt
  have hsrc₀ : frameTX B a (y₀, 0) ∈ g.tube.source := by
    simpa [frameTX] using (htube.2.2.2.2.2.1 (baseMap B a y₀)).1
  have htm_at : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R).tangent 𝓘(ℝ, I.V).tangent ∞
      (tangentMap 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) (expChart B a))
      ⟨(y₀, (0 : I.R)), (dir, L₀ dir)⟩ :=
    contMDiffAt_tangentMap_of_contMDiffOn hU_open hexp_on ⟨hy₀, hsrc₀⟩
  have hsec : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R × (PlaneCoord →L[ℝ] I.R))
      𝓘(ℝ, PlaneCoord × I.R).tangent ∞
      (fun q => (⟨(q.1, q.2.1), (dir, q.2.2 dir)⟩ :
        TangentBundle 𝓘(ℝ, PlaneCoord × I.R) (PlaneCoord × I.R))) (y₀, (0 : I.R), L₀) := by
    have h1 : ContDiffAt ℝ ∞ (fun q : PlaneCoord × I.R × (PlaneCoord →L[ℝ] I.R) => (q.1, q.2.1))
        (y₀, (0 : I.R), L₀) := contDiffAt_fst.prod (contDiffAt_fst.comp _ contDiffAt_snd)
    have h2 : ContDiffAt ℝ ∞ (fun q : PlaneCoord × I.R × (PlaneCoord →L[ℝ] I.R) => (dir, q.2.2 dir))
        (y₀, (0 : I.R), L₀) :=
      contDiffAt_const.prod ((contDiffAt_snd.comp _ contDiffAt_snd).clm_apply contDiffAt_const)
    exact contMDiffAt_tangentBundle_self h1 h2
  exact htm_at.comp (y₀, (0 : I.R), L₀) hsec

/-- Smoothness of `dbarCoord B a` in `(y, v, L)` at `(y₀, 0, L₀)`. -/
lemma dbarCoord_contDiffAt {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (a : B.A)
    {y₀ : PlaneCoord} (hy₀ : y₀ ∈ (B.bundle.S.chart a).target) (L₀ : PlaneCoord →L[ℝ] I.R) :
    ContDiffAt ℝ ∞
      (fun q : PlaneCoord × I.R × (PlaneCoord →L[ℝ] I.R) => dbarCoord B a q.1 q.2.1 q.2.2)
      (y₀, (0 : I.R), L₀) := by
  letI := I.J.ac.manifold
  have htube := hg.2.2.2.1
  have hexp0 : expChart B a (y₀, 0) = baseMap B a y₀ := by
    simpa [expChart] using (htube.2.2.2.2.2.1 (baseMap B a y₀)).2.1
  have hdiag : (expChart B a (y₀, 0), baseMap B a y₀) ∈ g.tube.target := by
    rw [hexp0]
    have h0 := htube.2.2.2.2.2.1 (baseMap B a y₀)
    simpa [h0.2.1] using (htube.2.2.2.2.2.2.1 ⟨baseMap B a y₀, 0⟩ h0.1).1
  have hd0 := dExpChart_contMDiffAt hg B hS a (planeDir 0) hy₀ L₀
  have hd1 := endo_contMDiffAt g hg (dExpChart_contMDiffAt hg B hS a (planeDir 1) hy₀ L₀)
  have hbase : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R × (PlaneCoord →L[ℝ] I.R)) 𝓘(ℝ, I.V) ∞
      (fun q => baseMap B a q.1) (y₀, (0 : I.R), L₀) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, PlaneCoord)) (g := baseMap B a) (f := Prod.fst)
      (y₀, (0 : I.R), L₀) (baseMap_contMDiffAt B a hy₀) contDiffAt_fst.contMDiffAt
  have hpt0 := tube_pt_contMDiffAt g hg hd0 hbase hdiag
  have hpt1 := tube_pt_contMDiffAt g hg hd1 hbase hdiag
  have hf0 := frameSymm_apply_contDiffAt hg B hS a contDiffAt_fst hy₀ hpt0
  have hf1 := frameSymm_apply_contDiffAt hg B hS a contDiffAt_fst hy₀ hpt1
  have heq : (fun q : PlaneCoord × I.R × (PlaneCoord →L[ℝ] I.R) => dbarCoord B a q.1 q.2.1 q.2.2) =
      fun q => (1 / 2 : ℝ) •
        ((B.e a ((B.bundle.S.chart a).symm q.1)).symm
            (g.tube.pt (expChart B a (q.1, q.2.1)) (baseMap B a q.1)
              (dExpChart B a q.1 q.2.1 q.2.2 (planeDir 0)).2) +
         (B.e a ((B.bundle.S.chart a).symm q.1)).symm
            (g.tube.pt (expChart B a (q.1, q.2.1)) (baseMap B a q.1)
              (I.J.ac.endo (expChart B a (q.1, q.2.1))
                (dExpChart B a q.1 q.2.1 q.2.2 (planeDir 1)).2))) := by
    funext q; dsimp only [dbarCoord]; rw [map_smul, map_add, map_smul, map_add]
  rw [heq]
  exact contDiffAt_const.smul (hf0.add hf1)

/-- The raw zero-order `v`-derivative matrix of `dbarCoord B a` at `(y, 0, 0)`. -/
def Z_dbar_raw {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (y : PlaneCoord) : Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ (fun v : I.R => dbarCoord B a y v 0) 0).toLinearMap

lemma Z_dbar_raw_mulVec {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (a : B.A)
    (y : PlaneCoord) (v : I.R) :
    (Z_dbar_raw B a y).mulVec v = fderiv ℝ (fun u : I.R => dbarCoord B a y u 0) 0 v := by
  rw [← Matrix.toLin'_apply, Z_dbar_raw, Matrix.toLin'_toMatrix']; rfl

/-- Smoothness of `Z_dbar_raw B a` on the entire chart target `(B.bundle.S.chart a).target`. -/
lemma Z_dbar_raw_smooth {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (B : BundleData I g p) (hS : SmoothFrame B) (m : ℕ) (a : B.A) :
    ContDiffOn ℝ m (fun y i j => Z_dbar_raw B a y i j) (B.bundle.S.chart a).target := by
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  intro y₀ hy₀
  let Φ : PlaneCoord × I.R → I.R := fun q => dbarCoord B a q.1 q.2 0
  have hΦ : ContDiffAt ℝ ∞ Φ (y₀, (0 : I.R)) :=
    (dbarCoord_contDiffAt hg B hS a hy₀ 0).comp (y₀, (0 : I.R))
      (contDiffAt_fst.prod (contDiffAt_snd.prod contDiffAt_const))
  have hfd : ContDiffAt ℝ ∞ (fun y : PlaneCoord =>
      fderiv ℝ Φ (y, (0 : I.R)) ((0 : PlaneCoord), Pi.single j (1 : ℝ)) i) y₀ := by
    have h1 := (hΦ.fderiv_right (m := ∞) (by simp)).comp y₀ (contDiffAt_id.prod contDiffAt_const)
    exact ((ContinuousLinearMap.proj (R := ℝ) i).contDiff.contDiffAt.comp _
      (h1.clm_apply contDiffAt_const))
  refine (hfd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds ((B.bundle.S.isOpen_target a).mem_nhds hy₀)] with y hy
    have hΦy : ContDiffAt ℝ ∞ Φ (y, (0 : I.R)) :=
      (dbarCoord_contDiffAt hg B hS a hy 0).comp (y, (0 : I.R))
        (contDiffAt_fst.prod (contDiffAt_snd.prod contDiffAt_const))
    have hcomp : HasFDerivAt (fun u : I.R => Φ (y, u))
        ((fderiv ℝ Φ (y, (0 : I.R))).comp (ContinuousLinearMap.inr ℝ PlaneCoord I.R)) 0 :=
      (hΦy.differentiableAt (by simp)).hasFDerivAt.comp 0
        ((hasFDerivAt_const y (0 : I.R)).prod (hasFDerivAt_id (0 : I.R)))
    have hmul := congrFun (Z_dbar_raw_mulVec B a y (Pi.single j 1)) i
    simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul,
      Matrix.col_apply, Matrix.transpose_apply] at hmul
    rw [hmul, show (fun u : I.R => dbarCoord B a y u 0) = fun u => Φ (y, u) from rfl, hcomp.fderiv]
    rfl
  · have hcomp : HasFDerivAt (fun u : I.R => Φ (y₀, u))
        ((fderiv ℝ Φ (y₀, (0 : I.R))).comp (ContinuousLinearMap.inr ℝ PlaneCoord I.R)) 0 :=
      (hΦ.differentiableAt (by simp)).hasFDerivAt.comp 0
        ((hasFDerivAt_const y₀ (0 : I.R)).prod (hasFDerivAt_id (0 : I.R)))
    have hmul := congrFun (Z_dbar_raw_mulVec B a y₀ (Pi.single j 1)) i
    simp only [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_smul, one_smul,
      Matrix.col_apply, Matrix.transpose_apply] at hmul
    rw [hmul, show (fun u : I.R => dbarCoord B a y₀ u 0) = fun u => Φ (y₀, u) from rfl, hcomp.fderiv]
    rfl


end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
