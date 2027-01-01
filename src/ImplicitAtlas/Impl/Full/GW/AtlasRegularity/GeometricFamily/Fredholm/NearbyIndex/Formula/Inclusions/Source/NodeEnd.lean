import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.LocalChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.EndPullback
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Bundles

/-!
# Bubble-End Weighted Energy from Unweighted Nodal Sections

For an unsmoothed node (`p.1 j = 0`) and either branch `b : Bool`, pulls back `fieldOf ... ξ`
along the holomorphic node-disc chart `nodeDiscMap hg hp e : disk 1 → g.D.Riem p` into a core chart
of `B.bundle.S`, obtaining a `W^{k,2}` continuous representative `F` on `ball 0 r₂` with
`F 0 = g.nodeFrame j (fieldOf ... ξ (g.c.pair p j 0))` and `neckField = F ∘ endToDisc` on
`{y | 0 < y 1}`. Combining `integrableOn_bounded_strip` on `stripBox T` with
`integrableOn_weighted_tailBox` on `tailBox T` proves `bubbleEnd_openPiece`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.InclusionsParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source

open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model (NodeEnd)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
  (nodeDiscMap nodeDiscMap_contMDiffOn nodeDiscMap_bijective_mfderiv
    nodeDiscMap_zero_nu nodeDiscMap_endToDisc modelSrcTriv contMDiffOn_modelU contMDiffOn_srcTriv_symm)

set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

/-- Local smooth coordinate transition and frame-change matrix at the center `0 ∈ disk 1`
of a node-disc chart `nodeDiscMap hg hp e` into a core chart `c` of `B.bundle.S`. -/
lemma nodeDisc_pullback_bundle {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (e : NodeEnd g p) :
    ∃ (c : B.A) (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord)
      (M : PlaneCoord → Matrix (Component I) (Component I) ℝ),
      (0 : PlaneCoord) ∈ W ∧ W ⊆ disk 1 ∧ V ⊆ B.bundle.S.core c ∧ Transition W V Φ Ψ ∧
      ContDiffOn ℝ ∞ (fun y i j => M y i j) W ∧
      ∀ y ∈ W,
        nodeDiscMap hg hp e y = g.D.S.P.norm (g.D.base p) ((B.bundle.S.chart c).symm (Φ y)) ∧
        ∀ v : I.V,
          modelSrcTriv hg hp (.inr (.inl e)) (nodeDiscMap hg hp e y) v =
            (M y).mulVec ((B.e c ((B.bundle.S.chart c).symm (Φ y))).symm v) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  let norm := g.D.S.P.norm (g.D.base p)
  have hnorm_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ norm :=
    contMDiff_real_of_complex norm.contMDiff
  have hnorm_symm_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ norm.symm :=
    contMDiff_real_of_complex norm.symm.contMDiff
  let φ : PlaneCoord → g.D.Riem p := nodeDiscMap hg hp e
  let x₀ : (fibCurve g p).N := norm.symm (φ 0)
  obtain ⟨c, hx₀_src, hy₀_core⟩ := B.bundle.S.core_cover x₀
  set y₀ : PlaneCoord := B.bundle.S.chart c x₀ with hy₀_def
  have hcore_open : IsOpen (B.bundle.S.core c) := B.bundle.S.isOpen_core c
  have hcore_sub : B.bundle.S.core c ⊆ (B.bundle.S.chart c).target :=
    subset_closure.trans (B.bundle.S.relCompact_core c).2
  have h0_disk : (0 : PlaneCoord) ∈ disk 1 := mem_ball_self zero_lt_one
  have hfa_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ φ (disk 1) :=
    nodeDiscMap_contMDiffOn hg hp e
  have hbija : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ 0) :=
    nodeDiscMap_bijective_mfderiv hg hp e h0_disk
  let fb : PlaneCoord → g.D.Riem p := fun y => norm ((B.bundle.S.chart c).symm y)
  have hfb_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ fb (B.bundle.S.core c) :=
    hnorm_sm.comp_contMDiffOn ((bundle_chart_symm_smooth B c).mono hcore_sub)
  have hfb_eq : φ 0 = fb y₀ := by
    simp only [fb, hy₀_def, (B.bundle.S.chart c).left_inv hx₀_src, x₀, norm.apply_symm_apply]
  have hbijb : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb y₀) := by
    let gb : g.D.Riem p → PlaneCoord := fun x => B.bundle.S.chart c (norm.symm x)
    have hfb_at : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb y₀ :=
      (hfb_sm.contMDiffAt (hcore_open.mem_nhds hy₀_core)).mdifferentiableAt (by simp)
    have hgb_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) gb (fb y₀) := by
      have hsrc : norm.symm (fb y₀) ∈ (B.bundle.S.chart c).source := by
        simpa [fb, hy₀_def, (B.bundle.S.chart c).left_inv hx₀_src] using hx₀_src
      have hch_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.bundle.S.chart c) (norm.symm (fb y₀)) :=
        (bundle_chart_smooth B c).contMDiffAt ((B.chart_holo c).1.mem_nhds hsrc)
      exact (hch_at.comp (fb y₀) hnorm_symm_sm.contMDiffAt).mdifferentiableAt (by simp)
    have hleft : ∀ᶠ y in 𝓝 y₀, gb (fb y) = y := by
      filter_upwards [hcore_open.mem_nhds hy₀_core] with y hy
      simp only [gb, fb, norm.symm_apply_apply, (B.bundle.S.chart c).right_inv (hcore_sub hy)]
    have hright : ∀ᶠ x in 𝓝 (fb y₀), fb (gb x) = x := by
      have hopen : IsOpen (norm.symm ⁻¹' (B.bundle.S.chart c).source) :=
        (B.chart_holo c).1.preimage hnorm_symm_sm.continuous
      have hmem : fb y₀ ∈ norm.symm ⁻¹' (B.bundle.S.chart c).source := by
        simpa [fb, hy₀_def, (B.bundle.S.chart c).left_inv hx₀_src] using hx₀_src
      filter_upwards [hopen.mem_nhds hmem] with x hx
      simp only [fb, gb, (B.bundle.S.chart c).left_inv hx, norm.apply_symm_apply]
    have hgb_fb : gb (fb y₀) = y₀ := by
      simp only [gb, fb, norm.symm_apply_apply, (B.bundle.S.chart c).right_inv (hcore_sub hy₀_core)]
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) gb (fb y₀)).comp
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb y₀) = ContinuousLinearMap.id ℝ PlaneCoord := by
      rw [← mfderiv_comp y₀ hgb_at hfb_at]
      have hcongr : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) (gb ∘ fb) y₀ =
          mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) id y₀ :=
        Filter.EventuallyEq.mfderiv_eq hleft
      rw [hcongr, mfderiv_id]
      rfl
    have h2 : (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb y₀).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) gb (fb y₀)) = ContinuousLinearMap.id ℝ _ := by
      have hfb_at' : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) fb (gb (fb y₀)) := by
        rwa [hgb_fb]
      have hcomp := mfderiv_comp (fb y₀) hfb_at' hgb_at
      rw [hgb_fb] at hcomp
      rw [← hcomp]
      have hcongr : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fb ∘ gb) (fb y₀) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id (fb y₀) :=
        Filter.EventuallyEq.mfderiv_eq hright
      rw [hcongr, mfderiv_id]
    refine ⟨Function.LeftInverse.injective (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) gb (fb y₀))
      (fun v => by simpa using congrArg (fun L => L v) h1),
      Function.RightInverse.surjective (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) gb (fb y₀))
      (fun v => by simpa using congrArg (fun L => L v) h2)⟩
  obtain ⟨W, V, Φ, Ψ, h0W, hW_disk, hVsub, _, hT, hlift, _⟩ :=
    build_transition Metric.isOpen_ball h0_disk hfa_sm hbija hcore_open hy₀_core hfb_sm hbijb hfb_eq
  let ua : PlaneCoord → I.X := fun y => g.u p ((g.D.norm p).ν (φ y))
  let p₀ : I.X := ua 0
  let tr := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) p₀
  have hua_cont : ContinuousOn ua (disk 1) :=
    (contMDiffOn_modelU hg hp (.inr (.inl e))).continuousOn
  let W' : Set PlaneCoord := W ∩ ua ⁻¹' tr.baseSet
  have hW'_open : IsOpen W' := by
    have h2 : IsOpen (disk 1 ∩ ua ⁻¹' tr.baseSet) :=
      hua_cont.isOpen_inter_preimage Metric.isOpen_ball tr.open_baseSet
    convert hT.1.inter h2 using 1
    ext y; simp only [W', mem_inter_iff, mem_preimage]; exact ⟨fun ⟨hw, hu⟩ => ⟨hw, hW_disk hw, hu⟩, fun ⟨hw, _, hu⟩ => ⟨hw, hu⟩⟩
  have h0W' : (0 : PlaneCoord) ∈ W' := ⟨h0W, mem_chart_source I.V p₀⟩
  have hW'W : W' ⊆ W := inter_subset_left
  let e0 : I.V ≃ₗ[ℝ] I.R := stdFrame I
  have htr_smooth : ContMDiffOn 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : I.TX => (tr t).2) tr.source :=
    contMDiff_snd.comp_contMDiffOn (Trivialization.contMDiffOn (IB := 𝓘(ℝ, I.V)) (n := ∞) tr)
  let fr : PlaneCoord → I.V ≃ₗ[ℝ] I.R := fun y => modelSrcTriv hg hp (.inr (.inl e)) (φ y)
  let A : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y =>
    Matrix.of fun k j => e0 ((tr (⟨ua y, (fr y).symm (Pi.single j 1)⟩ : I.TX)).2) k
  let Bm : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y =>
    Matrix.of fun k j => e0 ((tr (⟨ua y, B.e c ((B.bundle.S.chart c).symm (Φ y)) (Pi.single j 1)⟩ : I.TX)).2) k
  have hA_smooth : ∀ k j, ContDiffOn ℝ ∞ (fun y => A y k j) W' := by
    intro k j
    have hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨ua y, (fr y).symm (Pi.single j 1)⟩ : I.TX)) W' :=
      (contMDiffOn_srcTriv_symm hg hp (.inr (.inl e)) (Pi.single j 1)).mono
        (hW'W.trans hW_disk)
    have hvec : ContDiffOn ℝ ∞
        (fun y => (tr (⟨ua y, (fr y).symm (Pi.single j 1)⟩ : I.TX)).2) W' :=
      (htr_smooth.comp hsec (fun y hy => hy.2)).contDiffOn
    exact (ContinuousLinearMap.proj k).contDiff.comp_contDiffOn
      (e0.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn hvec)
  have hBm_smooth : ∀ k j, ContDiffOn ℝ ∞ (fun y => Bm y k j) W' := by
    intro k j
    have hΦ_s : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ Φ W' :=
      (hT.2.2.2.2.2.2.1.mono hW'W).contMDiffOn
    have hch_symm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞
        (fun y => (B.bundle.S.chart c).symm (Φ y)) W' :=
      (bundle_chart_symm_smooth B c).comp hΦ_s (fun y hy => hcore_sub (hVsub (hT.2.2.1 (hW'W hy))))
    have hsec0 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart c).symm (Φ y))),
          B.e c ((B.bundle.S.chart c).symm (Φ y)) (Pi.single j 1)⟩ : I.TX)) W' :=
      (B.e_smooth c (Pi.single j 1)).comp hch_symm
        (fun y hy => (B.bundle.S.chart c).map_target (hcore_sub (hVsub (hT.2.2.1 (hW'W hy)))))
    have hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨ua y, B.e c ((B.bundle.S.chart c).symm (Φ y)) (Pi.single j 1)⟩ : I.TX)) W' := by
      refine hsec0.congr fun y hy => ?_
      have hu_eq : ua y = fibMap g p ((fibCurve g p).ν ((B.bundle.S.chart c).symm (Φ y))) := by
        simp only [ua, fibMap, hlift y (hW'W hy), fb, norm]
        exact congrArg (g.u p) (g.D.S.P.descent (g.D.base p) _).symm
      change (⟨ua y, _⟩ : I.TX) = _
      rw [hu_eq]
    have hvec : ContDiffOn ℝ ∞
        (fun y => (tr (⟨ua y, B.e c ((B.bundle.S.chart c).symm (Φ y)) (Pi.single j 1)⟩ : I.TX)).2) W' :=
      (htr_smooth.comp hsec (fun y hy => hy.2)).contDiffOn
    exact (ContinuousLinearMap.proj k).contDiff.comp_contDiffOn
      (e0.toLinearMap.toContinuousLinearMap.contDiff.comp_contDiffOn hvec)
  have hA_mulVec : ∀ (y : PlaneCoord) (hy : y ∈ W'), ∀ w : I.R,
      (A y).mulVec w = e0 ((tr.linearEquivAt ℝ (ua y) hy.2) ((fr y).symm w)) := by
    intro y hy w
    let L : I.R →ₗ[ℝ] I.R :=
      e0.toLinearMap.comp ((tr.linearEquivAt ℝ (ua y) hy.2).toLinearMap.comp (fr y).symm.toLinearMap)
    have hL : ∀ j, L (Pi.single j 1) = fun k => A y k j := fun _ => rfl
    ext k
    have hw : w = ∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    change _ = L (∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R)) k
    rw [map_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, _root_.map_smul, Pi.smul_apply, smul_eq_mul, hL, mul_comm]
  have hBm_mulVec : ∀ (y : PlaneCoord) (hy : y ∈ W'), ∀ w : I.R,
      (Bm y).mulVec w = e0 ((tr.linearEquivAt ℝ (ua y) hy.2)
        (B.e c ((B.bundle.S.chart c).symm (Φ y)) w)) := by
    intro y hy w
    let L : I.R →ₗ[ℝ] I.R :=
      e0.toLinearMap.comp ((tr.linearEquivAt ℝ (ua y) hy.2).toLinearMap.comp
        (B.e c ((B.bundle.S.chart c).symm (Φ y))).toLinearEquiv.toLinearMap)
    have hL : ∀ j, L (Pi.single j 1) = fun k => Bm y k j := fun _ => rfl
    ext k
    have hw : w = ∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    change _ = L (∑ j : Component I, w j • (Pi.single j (1 : ℝ) : I.R)) k
    rw [map_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, _root_.map_smul, Pi.smul_apply, smul_eq_mul, hL, mul_comm]
  have hA_det : ∀ y ∈ W', (A y).det ≠ 0 := by
    intro y hy h0
    have hns : ¬ Function.Injective (A y).mulVec := by
      intro hinj
      have hbi : Function.Bijective (A y).mulVecLin :=
        ⟨hinj, (LinearMap.injective_iff_surjective (f := (A y).mulVecLin)).mp hinj⟩
      have hunit : IsUnit (A y) := by
        let eA := LinearEquiv.ofBijective (A y).mulVecLin hbi
        let C : Matrix (Component I) (Component I) ℝ :=
          Matrix.of fun k j => eA.symm (Pi.single j 1) k
        have hAC : A y * C = 1 := by
          ext k j
          have hkj : (A y).mulVec (eA.symm (Pi.single j (1 : ℝ) : I.R)) k =
              (Pi.single j (1 : ℝ) : I.R) k :=
            congrFun (eA.apply_symm_apply (Pi.single j (1 : ℝ) : I.R)) k
          simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.mulVec, dotProduct, C,
            Pi.single_apply] using hkj
        have hCA : C * A y = 1 := Matrix.mul_eq_one_comm.mp hAC
        exact ⟨⟨A y, C, hAC, hCA⟩, rfl⟩
      exact (Matrix.isUnit_iff_isUnit_det (A y)).mp hunit |>.ne_zero h0
    apply hns
    intro w₁ w₂ hEq
    rw [hA_mulVec y hy, hA_mulVec y hy] at hEq
    exact (fr y).symm.injective
      ((tr.linearEquivAt ℝ (ua y) hy.2).injective (e0.injective hEq))
  let M : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y => (A y)⁻¹ * Bm y
  have hM_smooth : ContDiffOn ℝ ∞ (fun y i j => M y i j) W' := by
    rw [contDiffOn_pi]; intro i
    rw [contDiffOn_pi]; intro j
    have hsum : ContDiffOn ℝ ∞ (fun y => ∑ k : Component I, (A y)⁻¹ i k * Bm y k j) W' :=
      ContDiffOn.sum fun k _ => (matrix_inv_contDiffOn hA_smooth hA_det i k).mul (hBm_smooth k j)
    refine hsum.congr fun y _ => ?_
    simp [M, Matrix.mul_apply]
  refine ⟨c, W', V ∩ Ψ ⁻¹' W', Φ, Ψ, M, h0W', hW'W.trans hW_disk, inter_subset_left.trans hVsub,
    shrink_transition hT hW'_open hW'W, hM_smooth, fun y hy => ⟨hlift y (hW'W hy), fun v => ?_⟩⟩
  have hunit : IsUnit (A y).det := isUnit_iff_ne_zero.mpr (hA_det y hy)
  have hmul : (A y).mulVec ((M y).mulVec ((B.e c ((B.bundle.S.chart c).symm (Φ y))).symm v)) =
      (Bm y).mulVec ((B.e c ((B.bundle.S.chart c).symm (Φ y))).symm v) := by
    rw [Matrix.mulVec_mulVec, show A y * M y = Bm y by
      simp only [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]]
  rw [hA_mulVec y hy, hBm_mulVec y hy, ContinuousLinearEquiv.apply_symm_apply] at hmul
  have hinj : (fr y).symm ((M y).mulVec ((B.e c ((B.bundle.S.chart c).symm (Φ y))).symm v)) = v :=
    (tr.linearEquivAt ℝ (ua y) hy.2).injective (e0.injective hmul)
  have := congrArg (fr y) hinj
  simpa [LinearEquiv.apply_symm_apply] using this.symm

/-- Every unsmoothed node end (`p.1 j = 0`, branch `b : Bool`) satisfies
`OpenPiece true g.D.k g.D.δ .bubbleEnd` with constant mode equal to the node value. -/
lemma bubbleEnd_openPiece
    {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
    {Wsp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp]
    (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
    (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
    (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
    (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub))
    (j : Fin g.D.N) (h0 : p.1 j = 0) (b : Bool) :
    ∃ r : ℝ, OpenPiece true g.D.k g.D.δ .bubbleEnd
      (g.neckField p (fieldOf B RW evP evM evQ hg ξ) j b)
      (g.nodeFrame j (fieldOf B RW evP evM evQ hg ξ (g.c.pair p j 0))) r := by
  let e : NodeEnd g p := ⟨(j, b), h0⟩
  set v := fieldOf B RW evP evM evQ hg ξ with hv_def
  set f := g.neckField p v j b with hf_def
  set c₀ := g.nodeFrame j (v (g.c.pair p j 0)) with hc₀_def
  -- Pull back `v` along `nodeDiscMap hg hp e` around `0 ∈ disk 1`.
  let F : PlaneCoord → I.R := fun z =>
    modelSrcTriv hg hp (.inr (.inl e)) (nodeDiscMap hg hp e z)
      (v ((g.D.norm p).ν (nodeDiscMap hg hp e z)))
  obtain ⟨c, W, V, Φ, Ψ, M, h0W, _, hVsub, hT, hM, hgeom⟩ :=
    nodeDisc_pullback_bundle hg hp B e
  obtain ⟨hW, hV, hΦ, hΨ, hl, hr, hdΦ, hdΨ⟩ := hT
  have him : Φ '' W = V := Subset.antisymm hΦ.image_subset fun y hy => ⟨Ψ y, hΨ hy, hr hy⟩
  have hinv : HasSmoothChartInverse W Φ := by
    rw [HasSmoothChartInverse, him]
    exact ⟨hV, Ψ, fun n => (contDiffOn_infty.mp hdΨ) n, hl⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hW 0 h0W
  let r₂ : ℝ := r₁ / 2
  have hr₂_pos : 0 < r₂ := half_pos hr₁_pos
  have hr₂_lt : r₂ < r₁ := half_lt_self hr₁_pos
  have hball_rel : IsChartRelCompact (ball (0 : PlaneCoord) r₂) W :=
    ⟨(isCompact_closedBall 0 r₂).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans ((closedBall_subset_ball hr₂_lt).trans hr₁_sub)⟩
  have hball_sub : ball (0 : PlaneCoord) r₂ ⊆ W :=
    subset_closure.trans hball_rel.2
  have hcore_sub : B.bundle.S.core c ⊆ (B.bundle.S.chart c).target :=
    subset_closure.trans (B.bundle.S.relCompact_core c).2
  let u_cont : PlaneCoord → Component I → ℝ :=
    fun y => ptVal B RW hg ξ.val c ((B.bundle.S.chart c).symm y)
  obtain ⟨hu_cont, hu_ae⟩ := ptVal_continuousOn_and_ae_core B RW hg ξ.val c
  have hu_sob_V : IsChartSobolevVec V g.D.k 2 u_cont := by
    intro i
    have h1 : IsChartSobolev (B.bundle.S.core c) g.D.k 2 (fun y => u_cont y i) :=
      (aeInvariant (B.bundle.S.core c) (B.bundle.S.isOpen_core c) g.D.k 2 sobolev_exp_two
        _ _ (hu_ae.fun_comp fun u => u i) ((RW.mem ξ.val).2 c i)).1
    exact restrictChart (B.bundle.S.isOpen_core c) hV hVsub h1
  obtain ⟨_, _, Tset, hTset_open, hrelT, _, hpull⟩ := pullback (Component I) W V hW hV Φ
    (fun n => (contDiffOn_infty.mp hdΦ) n) hΦ hinv g.D.k 2 sobolev_exp_two
    (ball 0 r₂) isOpen_ball hball_rel
  obtain ⟨_, _, hmul⟩ := matrixMultiplier (Component I) W hW M
    (fun n => (contDiffOn_infty.mp hM) n) g.D.k 2 sobolev_exp_two
    (ball 0 r₂) isOpen_ball hball_rel
  have hu_sob_T : IsChartSobolevVec Tset g.D.k 2 u_cont :=
    fun i => restrictChart hV hTset_open (subset_closure.trans hrelT.2) (hu_sob_V i)
  have hprod : IsChartSobolevVec (ball 0 r₂) g.D.k 2 (fun y => (M y).mulVec (u_cont (Φ y))) :=
    (hmul _ (hpull u_cont hu_sob_T).1).1
  have hF_eq_prod : EqOn F (fun y => (M y).mulVec (u_cont (Φ y))) W := by
    intro y hy
    have hlift_y := (hgeom y hy).1
    have hframe_y := (hgeom y hy).2
    set z : (fibCurve g p).N := (B.bundle.S.chart c).symm (Φ y)
    have hz_src : z ∈ (B.bundle.S.chart c).source :=
      (B.bundle.S.chart c).map_target (hcore_sub (hVsub (hΦ hy)))
    dsimp only [F]
    rw [hframe_y, hlift_y, ← g.D.S.P.descent (g.D.base p) z]
    change (M y).mulVec ((B.e c z).symm (fieldOf B RW evP evM evQ hg ξ
      (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z)))) = _
    rw [fieldOf_apply B RW evP evM evQ hg hevP hevM ξ z,
      vecAt_eq B RW hg ξ.val c z hz_src, ContinuousLinearEquiv.symm_apply_apply]
  have hF_cont : ContinuousOn F (ball 0 r₂) := by
    have hMc : ContinuousOn (fun y i j => M y i j) W := hM.continuousOn
    have hcomp_c : ContinuousOn (fun y => u_cont (Φ y)) W :=
      (hu_cont.mono hVsub).comp hdΦ.continuousOn hΦ
    have hcont_prod : ContinuousOn (fun y => (M y).mulVec (u_cont (Φ y))) W := by
      rw [continuousOn_pi]; intro i
      change ContinuousOn (fun y => ∑ m, M y i m * u_cont (Φ y) m) W
      exact continuousOn_finset_sum _ fun m _ =>
        (continuousOn_pi.mp (continuousOn_pi.mp hMc i) m).mul (continuousOn_pi.mp hcomp_c m)
    exact (hcont_prod.mono hball_sub).congr (hF_eq_prod.mono hball_sub)
  have hF_sob : IsChartSobolevVec (ball 0 r₂) g.D.k 2 F := by
    intro i
    have hae_i : (fun y => (M y).mulVec (u_cont (Φ y)) i) =ᵐ[volume.restrict (ball 0 r₂)]
        fun y => F y i :=
      (ae_restrict_iff' isOpen_ball.measurableSet).mpr
        (ae_of_all _ fun y hy => congrFun (hF_eq_prod (hball_sub hy)).symm i)
    exact (aeInvariant (ball 0 r₂) isOpen_ball g.D.k 2 sobolev_exp_two _ _ hae_i (hprod i)).1
  -- Check `F 0 = c₀` and `f y = F (endToDisc y)` for `0 < y 1`.
  have hF0 : F 0 = c₀ := by
    dsimp only [F, modelSrcTriv, LinearEquiv.trans_apply]
    rw [nodeDiscMap_zero_nu hg hp e]
    have hu0 : g.u p (g.c.pair p j 0) = g.node j :=
      ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).1 h0
    rw [hu0, (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.2.2]
  have hf_end : ∀ y : PlaneCoord, (0 : ℝ) < y 1 → f y = F (endToDisc y) := by
    intro y hy
    dsimp only [f, F, G.neckField, G.anchored, modelSrcTriv, LinearEquiv.trans_apply]
    rw [nodeDiscMap_endToDisc hg hp e hy]
  -- Continuity, periodicity, constant mode, and global covariant jet on `bubbleEnd.region.strip`.
  have hstrip_sub : PieceKind.bubbleEnd.region.strip ⊆ buffer g p (.inr (j, b)) := fun y hy =>
    ⟨hy.le, Or.inl h0⟩
  have hcont : ContinuousOn f PieceKind.bubbleEnd.region.strip :=
    (viewed_continuousOn_buffer B RW evP evM evQ hg hp hevP hevM ξ (.inr (j, b))).mono hstrip_sub
  have hper : IsPeriodicIn PieceKind.bubbleEnd.region f :=
    neckField_isPeriodicIn hg hp v j b PieceKind.bubbleEnd.region
      (hstrip_sub.trans fun _ h => Fibres.Cover.valid_mem_wide h)
  have hconst : PieceKind.bubbleEnd.IsConstant f c₀ := by
    rw [← hF0]
    exact bubbleEnd_isConstant_of_endToDisc (T := 0) hr₂_pos hF_cont hf_end
  have hloc_strip : IsChartSobolevLocVec PieceKind.bubbleEnd.region.strip g.D.k 2 f := by
    apply localFromCover
    intro z hz
    obtain ⟨W', hzW', hW'_open, _, hsob⟩ :=
      viewed_local_sobolev B RW evP evM evQ hg hp hevP hevM ξ (.inr (j, b)) (hstrip_sub hz)
    exact ⟨W', hzW', hW'_open, hsob⟩
  obtain ⟨G, hG⟩ := glueOrdered PieceKind.bubbleEnd.region.isOpen_strip hloc_strip
  let H : List (Fin 2) → PlaneCoord → I.R := fun w y i => G w y i + constJ (-c₀) w y i
  have hH : HasCovJet PieceKind.bubbleEnd.region.strip 0 g.D.k (fun y => f y - c₀) H := by
    have h := hasCovJet_add PieceKind.bubbleEnd.region.isOpen_strip hG
      (hasCovJet_const PieceKind.bubbleEnd.region.isOpen_strip (-c₀) g.D.k)
    have heq : (fun (y : PlaneCoord) (i : Component I) => f y i + (-c₀) i) = fun y => f y - c₀ := by
      funext y i; simp [sub_eq_add_neg]
    rwa [heq] at h
  -- Split `bubbleEnd.region.period = stripBox T ∪ tailBox T` for a large `T > 0`.
  let r₃ : ℝ := r₂ / 2
  have hr₃_pos : 0 < r₃ := half_pos hr₂_pos
  have hr₂₃ : r₃ < r₂ := half_lt_self hr₂_pos
  let T : ℝ := max 1 (-Real.log r₃ + 1)
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hT_exp : Real.exp (-T) < r₃ := by
    have h1 : -Real.log r₃ + 1 ≤ T := le_max_right _ _
    have h2 : Real.exp (-T) < Real.exp (Real.log r₃) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log hr₃_pos] at h2
  have hperiod_eq : PieceKind.bubbleEnd.region.period = stripBox T ∪ tailBox T := by
    ext y
    change ((0 : ℝ) ≤ y 0 ∧ y 0 < 1 ∧ (0 : ℝ) ≤ y 1) ↔
      ((0 : ℝ) ≤ y 0 ∧ y 0 < 1 ∧ (0 : ℝ) ≤ y 1 ∧ y 1 ≤ T) ∨
      ((0 : ℝ) ≤ y 0 ∧ y 0 < 1 ∧ T ≤ y 1)
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total (y 1) T with hle | hge
      · exact Or.inl ⟨h1, h2, h3, hle⟩
      · exact Or.inr ⟨h1, h2, hge⟩
    · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, hge⟩)
      · exact ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, le_trans hT0.le hge⟩
  have hdist_eq : ∀ y : PlaneCoord, PieceKind.bubbleEnd.region.distance y = y 1 := fun y => by
    change y 1 - 0 = y 1; ring
  have hint_strip : IntegrableOn
      (fun y => jE g.D.k H y * Real.exp (2 * g.D.δ * y 1)) (stripBox T) volume := by
    have hsob_box := viewed_sobolev_box B RW evP evM evQ hg hp hevP hevM ξ j b (T := T)
      (fun y hy => ⟨hy.2.2.1, Or.inl h0⟩)
    have hint_jE : IntegrableOn (fun y => jE g.D.k H y) (stripBox T) volume :=
      integrableOn_bounded_strip (T := T) (reg := PieceKind.bubbleEnd.region)
        (fun y hy => hy.2.2.1) hsob_box hH
    have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
    have hstrip_meas : MeasurableSet (stripBox T) := by
      have h0c : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
      have h1c : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact (isClosed_le continuous_const h0c).measurableSet.inter
        ((isOpen_lt h0c continuous_const).measurableSet.inter
          ((isClosed_le continuous_const h1c).measurableSet.inter
            (isClosed_le h1c continuous_const).measurableSet))
    have hmeas_w : AEStronglyMeasurable
        (fun y => jE g.D.k H y * Real.exp (2 * g.D.δ * y 1)) (volume.restrict (stripBox T)) :=
      hint_jE.1.mul (Real.continuous_exp.comp
        (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).aestronglyMeasurable
    refine (hint_jE.mul_const (Real.exp (2 * g.D.δ * T))).mono' hmeas_w ?_
    filter_upwards [ae_restrict_mem hstrip_meas] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (jE_nonneg _ _ _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (jE_nonneg _ _ _)
    nlinarith [hy.2.2.2]
  have hint_tail : IntegrableOn
      (fun y => jE g.D.k H y * Real.exp (2 * g.D.δ * y 1)) (tailBox T) volume := by
    have hk3 : 3 ≤ g.D.k := by have := hg.1.2.2.2.2.2.2.2.2.1; omega
    have hδ1 : g.D.δ < 1 := hg.1.2.2.2.2.2.2.2.2.2.2.1
    have hH' : HasCovJet PieceKind.bubbleEnd.region.strip 0 g.D.k (fun y => f y - F 0) H := by
      rwa [hF0]
    exact integrableOn_weighted_tailBox hk3 hδ1 hr₃_pos hr₂₃ hT0 hT_exp hF_sob hF_cont
      (fun y hy => hf_end y (lt_trans hT0 hy)) hH'
  have hint_weighted : IntegrableOn
      (fun y => jE g.D.k H y * Real.exp (2 * g.D.δ * PieceKind.bubbleEnd.region.distance y))
      PieceKind.bubbleEnd.region.period volume := by
    simp_rw [hdist_eq]
    rw [hperiod_eq]
    exact hint_strip.union hint_tail
  exact ⟨_, hcont, hper, hconst, piece_intro hH hint_weighted⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source
