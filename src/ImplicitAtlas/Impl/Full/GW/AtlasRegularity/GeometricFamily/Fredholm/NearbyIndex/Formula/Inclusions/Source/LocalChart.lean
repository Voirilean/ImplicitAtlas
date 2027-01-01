import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.Field
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.BoundedStrip
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Cover.Frames
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Recover
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Source.Assemble.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Energy
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Assemble
import ImplicitAtlas.Specs.Full.GW.MarkedNodes

/-!
# Local Chart Pullback, Core Energy, Finite Necks, and Bounded Bubble-End Strips

Transfers Sobolev regularity and continuity from the compact normalized bundle `B : BundleData I g p`
to every `Patch g` chart of the geometric family `g`. Proves:
1. Smooth coordinate transition and frame-change matrix from any `z₀ ∈ buffer g p a` to a core chart
   of `B.bundle.S`.
2. Local `W^{k,2}` regularity and continuity of `viewed g p (fieldOf ... ξ) a` on `buffer g p a`.
3. `InnerSq g.D.k (g.coreField p v i) 0 r` on every core disk `i : Fin g.c.m`.
4. `OpenPiece true g.D.k g.D.δ (.bubbleNeck (length (p.1 j)))` on every finite neck `p.1 j ≠ 0`.
5. Integrability of the weighted jet energy on every bounded strip `0 ≤ y 1 ≤ T` of a bubble end.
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

set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

/-- Linear equivalence `PlaneCoord ≃L[ℝ] ℂ`, `y ↦ y 0 + y 1 * I`. -/
def planeToC : PlaneCoord ≃L[ℝ] ℂ where
  toFun y := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I
  invFun w := !₂[w.re, w.im]
  map_add' x y := by
    apply Complex.ext <;> simp
  map_smul' c x := by
    apply Complex.ext <;> simp
  left_inv y := by
    ext i; fin_cases i <;> simp
  right_inv w := by
    apply Complex.ext <;> simp
  continuous_toFun := by
    have h0 : Continuous (fun y : PlaneCoord => (y 0 : ℝ)) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun y : PlaneCoord => (y 1 : ℝ)) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (Complex.continuous_ofReal.comp h0).add ((Complex.continuous_ofReal.comp h1).mul continuous_const)
  continuous_invFun := by
    have hpi : Continuous (fun w : ℂ => (![w.re, w.im] : Fin 2 → ℝ)) := by
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · simpa using Complex.continuous_re
      · simpa using Complex.continuous_im
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

@[simp] lemma planeToC_apply (y : PlaneCoord) :
    planeToC y = (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := rfl

@[simp] lemma planeToC_symm_apply (w : ℂ) :
    planeToC.symm w = !₂[w.re, w.im] := rfl

lemma contMDiffOn_real_of_complex {N N' : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [TopologicalSpace N'] [ChartedSpace ℂ N'] {f : N → N'} {s : Set N}
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f s) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s := by
  intro x hx
  have h := hf x hx
  rw [contMDiffWithinAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  exact (h.2.restrict_scalars ℝ).of_le le_top

lemma bundle_chart_symm_smooth {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (c : B.A) :
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (B.bundle.S.chart c).symm (B.bundle.S.chart c).target := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun w : ℂ => (B.bundle.S.chart c).symm ![w.re, w.im])
      {w : ℂ | ![w.re, w.im] ∈ (B.bundle.S.chart c).target} :=
    contMDiffOn_real_of_complex (B.chart_holo c).2.2
  have h2 : ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (planeToC : PlaneCoord → ℂ) :=
    planeToC.contDiff.contMDiff
  have hmaps : MapsTo (planeToC : PlaneCoord → ℂ) (B.bundle.S.chart c).target
      {w : ℂ | ![w.re, w.im] ∈ (B.bundle.S.chart c).target} := by
    intro y hy
    have heq : ![(planeToC y).re, (planeToC y).im] = y := by
      ext i; fin_cases i <;> simp [planeToC_apply]
    change ![(planeToC y).re, (planeToC y).im] ∈ (B.bundle.S.chart c).target
    rw [heq]; exact hy
  refine (h1.comp h2.contMDiffOn hmaps).congr fun y _ => ?_
  have heq : ![(planeToC y).re, (planeToC y).im] = y := by
    ext i; fin_cases i <;> simp [planeToC_apply]
  change (B.bundle.S.chart c).symm y = (B.bundle.S.chart c).symm ![(planeToC y).re, (planeToC y).im]
  rw [heq]

lemma bundle_chart_smooth {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (c : B.A) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (B.bundle.S.chart c) (B.bundle.S.chart c).source := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : (fibCurve g p).N => ((B.bundle.S.chart c z 0 : ℝ) : ℂ) +
        ((B.bundle.S.chart c z 1 : ℝ) : ℂ) * Complex.I)
      (B.bundle.S.chart c).source :=
    contMDiffOn_real_of_complex (B.chart_holo c).2.1
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (planeToC.symm : ℂ → PlaneCoord) :=
    planeToC.symm.contDiff.contMDiff
  refine (h2.comp_contMDiffOn h1).congr fun z _ => ?_
  ext i; fin_cases i <;> simp [planeToC_symm_apply]

lemma patch_domain_data_local {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : Patch g) {z : PlaneCoord} (hz : InDom g p a z) :
    ∃ U : Set PlaneCoord, IsOpen U ∧ z ∈ U ∧
      ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (lift g p a) U ∧
      Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (lift g p a) z) := by
  cases a with
  | inl i =>
    have hcore := (hg.2.1.2 p hp).2.2.2.1 i
    exact ⟨disk 2, Metric.isOpen_ball, hz, hcore.1, (hcore.2 z hz).2⟩
  | inr jb =>
    rcases jb with ⟨j, side⟩
    have hnode := ((hg.2.2.1.2 p hp).2.2 j).2.2.2 side
    have hzw : z ∈ wide (p.1 j) := Fibres.Cover.valid_mem_wide hz
    exact ⟨wide (p.1 j), wide_isOpen (p.1 j), hzw, hnode.1, (hnode.2 z hzw).2.2.1⟩

/-- Local smooth coordinate transition and frame-change matrix from `z₀ ∈ buffer g p a`
into a core chart `c` of `B.bundle.S`. -/
lemma local_pullback_bundle {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (B : BundleData I g p) (a : Patch g) {z₀ : PlaneCoord} (hz₀ : z₀ ∈ buffer g p a) :
    ∃ (c : B.A) (W V : Set PlaneCoord) (Φ Ψ : PlaneCoord → PlaneCoord)
      (M : PlaneCoord → Matrix (Component I) (Component I) ℝ),
      z₀ ∈ W ∧ V ⊆ B.bundle.S.core c ∧ Transition W V Φ Ψ ∧
      ContDiffOn ℝ ∞ (fun y i j => M y i j) W ∧
      ∀ y ∈ W,
        lift g p a y = g.D.S.P.norm (g.D.base p) ((B.bundle.S.chart c).symm (Φ y)) ∧
        ∀ v : I.V, frame g p a y v =
          (M y).mulVec ((B.e c ((B.bundle.S.chart c).symm (Φ y))).symm v) := by
  letI := I.J.ac.manifold
  letI := I.J.ac.finite
  let norm := g.D.S.P.norm (g.D.base p)
  have hnorm_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ norm :=
    contMDiff_real_of_complex norm.contMDiff
  have hnorm_symm_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ norm.symm :=
    contMDiff_real_of_complex norm.symm.contMDiff
  let x₀ : (fibCurve g p).N := norm.symm (lift g p a z₀)
  obtain ⟨c, hx₀_src, hy₀_core⟩ := B.bundle.S.core_cover x₀
  set y₀ : PlaneCoord := B.bundle.S.chart c x₀ with hy₀_def
  have hcore_open : IsOpen (B.bundle.S.core c) := B.bundle.S.isOpen_core c
  have hcore_sub : B.bundle.S.core c ⊆ (B.bundle.S.chart c).target :=
    subset_closure.trans (B.bundle.S.relCompact_core c).2
  have ha_dom : InDom g p a z₀ := by cases a <;> exact hz₀
  obtain ⟨Ua, hUa_open, hza_Ua, hfa_sm, hbija⟩ := patch_domain_data_local hg hp a ha_dom
  let fb : PlaneCoord → g.D.Riem p := fun y => norm ((B.bundle.S.chart c).symm y)
  have hfb_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ fb (B.bundle.S.core c) :=
    hnorm_sm.comp_contMDiffOn ((bundle_chart_symm_smooth B c).mono hcore_sub)
  have hfb_eq : lift g p a z₀ = fb y₀ := by
    simp only [fb, hy₀_def, (B.bundle.S.chart c).left_inv hx₀_src, x₀, norm.apply_symm_apply]
  -- Bijectivity of `mfderiv fb y₀` via explicit smooth inverse `chart c ∘ norm.symm`.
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
  obtain ⟨W, V, Φ, Ψ, hz₀W, _, hVsub, hΦz₀, hT, hlift, _⟩ :=
    build_transition hUa_open hza_Ua hfa_sm hbija hcore_open hy₀_core hfb_sm hbijb hfb_eq
  -- Build smooth frame-change matrix `M` on a smaller open neighborhood `W' ⊆ W`.
  obtain ⟨Ua_f, hUa_f_open, hz₀_Ua_f, hFa⟩ := patch_bundle_smooth hg hp a ha_dom
  let ua : PlaneCoord → I.X := fun y => g.u p ((g.D.norm p).ν (lift g p a y))
  let p₀ : I.X := ua z₀
  let tr := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) p₀
  have hua_cont : ContinuousOn ua Ua_f := by
    have h0 : ContinuousOn (fun y : PlaneCoord =>
        (⟨ua y, (frame g p a y).symm 0⟩ : I.TX)) Ua_f :=
      hFa.continuousOn.comp
        (continuous_id.prod_mk (continuous_const (y := (0 : I.R)))).continuousOn
        (fun y hy => ⟨hy, mem_univ _⟩)
    exact (FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V))).comp_continuousOn h0
  let W' : Set PlaneCoord := W ∩ Ua_f ∩ ua ⁻¹' tr.baseSet
  have hW'_open : IsOpen W' := by
    have h1 : IsOpen (W ∩ Ua_f) := hT.1.inter hUa_f_open
    have h2 : IsOpen (Ua_f ∩ ua ⁻¹' tr.baseSet) :=
      hua_cont.isOpen_inter_preimage hUa_f_open tr.open_baseSet
    convert h1.inter h2 using 1
    ext y; simp only [W', mem_inter_iff, mem_preimage]; tauto
  have hz₀' : z₀ ∈ W' := ⟨⟨hz₀W, hz₀_Ua_f⟩, mem_chart_source I.V p₀⟩
  have hW'W : W' ⊆ W := fun _ hy => hy.1.1
  let e0 : I.V ≃ₗ[ℝ] I.R := stdFrame I
  have htr_smooth : ContMDiffOn 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : I.TX => (tr t).2) tr.source :=
    contMDiff_snd.comp_contMDiffOn (Trivialization.contMDiffOn (IB := 𝓘(ℝ, I.V)) (n := ∞) tr)
  let A : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y =>
    Matrix.of fun k j => e0 ((tr (⟨ua y, (frame g p a y).symm (Pi.single j 1)⟩ : I.TX)).2) k
  let Bm : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y =>
    Matrix.of fun k j => e0 ((tr (⟨ua y, B.e c ((B.bundle.S.chart c).symm (Φ y)) (Pi.single j 1)⟩ : I.TX)).2) k
  have hA_smooth : ∀ k j, ContDiffOn ℝ ∞ (fun y => A y k j) W' := by
    intro k j
    have hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
        (fun y => (⟨ua y, (frame g p a y).symm (Pi.single j 1)⟩ : I.TX)) W' :=
      hFa.comp (contDiff_id.prod contDiff_const).contMDiff.contMDiffOn
        (fun y hy => ⟨hy.1.2, mem_univ _⟩)
    have hvec : ContDiffOn ℝ ∞
        (fun y => (tr (⟨ua y, (frame g p a y).symm (Pi.single j 1)⟩ : I.TX)).2) W' :=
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
      (A y).mulVec w = e0 ((tr.linearEquivAt ℝ (ua y) hy.2) ((frame g p a y).symm w)) := by
    intro y hy w
    let L : I.R →ₗ[ℝ] I.R :=
      e0.toLinearMap.comp ((tr.linearEquivAt ℝ (ua y) hy.2).toLinearMap.comp
        (frame g p a y).symm.toLinearMap)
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
    exact (frame g p a y).symm.injective
      ((tr.linearEquivAt ℝ (ua y) hy.2).injective (e0.injective hEq))
  let M : PlaneCoord → Matrix (Component I) (Component I) ℝ := fun y => (A y)⁻¹ * Bm y
  have hM_smooth : ContDiffOn ℝ ∞ (fun y i j => M y i j) W' := by
    rw [contDiffOn_pi]; intro i
    rw [contDiffOn_pi]; intro j
    have hsum : ContDiffOn ℝ ∞ (fun y => ∑ k : Component I, (A y)⁻¹ i k * Bm y k j) W' :=
      ContDiffOn.sum fun k _ => (matrix_inv_contDiffOn hA_smooth hA_det i k).mul (hBm_smooth k j)
    refine hsum.congr fun y _ => ?_
    simp [M, Matrix.mul_apply]
  refine ⟨c, W', V ∩ Ψ ⁻¹' W', Φ, Ψ, M, hz₀', inter_subset_left.trans hVsub,
    shrink_transition hT hW'_open hW'W, hM_smooth, fun y hy => ⟨hlift y (hW'W hy), fun v => ?_⟩⟩
  have hunit : IsUnit (A y).det := isUnit_iff_ne_zero.mpr (hA_det y hy)
  have hmul : (A y).mulVec ((M y).mulVec ((B.e c ((B.bundle.S.chart c).symm (Φ y))).symm v)) =
      (Bm y).mulVec ((B.e c ((B.bundle.S.chart c).symm (Φ y))).symm v) := by
    rw [Matrix.mulVec_mulVec, show A y * M y = Bm y by
      simp only [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]]
  rw [hA_mulVec y hy, hBm_mulVec y hy, ContinuousLinearEquiv.apply_symm_apply] at hmul
  have hinj : (frame g p a y).symm ((M y).mulVec ((B.e c ((B.bundle.S.chart c).symm (Φ y))).symm v)) = v :=
    (tr.linearEquivAt ℝ (ua y) hy.2).injective (e0.injective hmul)
  have := congrArg (frame g p a y) hinj
  simpa [LinearEquiv.apply_symm_apply] using this.symm

section LocalRegularity

variable {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p)
variable {Wsp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp]
variable (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
variable (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
variable (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))

/-- At every point `z₀ ∈ buffer g p a`, `viewed g p (fieldOf ... ξ) a` is continuous and
`W^{k,2}` on an open neighborhood of `z₀`. -/
lemma viewed_local_sobolev (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub))
    (a : Patch g) {z₀ : PlaneCoord} (hz₀ : z₀ ∈ buffer g p a) :
    ∃ W' : Set PlaneCoord, z₀ ∈ W' ∧ IsOpen W' ∧
      ContinuousOn (viewed g p (fieldOf B RW evP evM evQ hg ξ) a) W' ∧
      IsChartSobolevVec W' g.D.k 2 (viewed g p (fieldOf B RW evP evM evQ hg ξ) a) := by
  obtain ⟨c, W, V, Φ, Ψ, M, hz₀W, hVsub, hT, hM, hgeom⟩ :=
    local_pullback_bundle hg hp B a hz₀
  obtain ⟨hW, hV, hΦ, hΨ, hl, hr, hdΦ, hdΨ⟩ := hT
  have him : Φ '' W = V := Subset.antisymm hΦ.image_subset fun y hy => ⟨Ψ y, hΨ hy, hr hy⟩
  have hinv : HasSmoothChartInverse W Φ := by
    rw [HasSmoothChartInverse, him]
    exact ⟨hV, Ψ, fun n => (contDiffOn_infty.mp hdΨ) n, hl⟩
  obtain ⟨W', hW'_open, hz₀W', hcl, hcomp⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := z₀)) hW (singleton_subset_iff.mpr hz₀W)
  have hrel : IsChartRelCompact W' W := ⟨hcomp, hcl⟩
  have hcore_sub : B.bundle.S.core c ⊆ (B.bundle.S.chart c).target :=
    subset_closure.trans (B.bundle.S.relCompact_core c).2
  let u_cont : PlaneCoord → Component I → ℝ :=
    fun y => ptVal B RW hg ξ.val c ((B.bundle.S.chart c).symm y)
  obtain ⟨hu_cont, hu_ae⟩ := ptVal_continuousOn_and_ae_core B RW hg ξ.val c
  -- `u_cont` is `W^{k,2}` on `V ⊆ core c`.
  have hu_sob_V : IsChartSobolevVec V g.D.k 2 u_cont := by
    intro i
    have h1 : IsChartSobolev (B.bundle.S.core c) g.D.k 2 (fun y => u_cont y i) :=
      (aeInvariant (B.bundle.S.core c) (B.bundle.S.isOpen_core c) g.D.k 2 sobolev_exp_two
        _ _ (hu_ae.fun_comp fun v => v i) ((RW.mem ξ.val).2 c i)).1
    exact restrictChart (B.bundle.S.isOpen_core c) hV hVsub h1
  -- Pullback `u_cont ∘ Φ` and multiply by `M` on `W'`.
  obtain ⟨_, _, T, hT_open, hrelT, _, hpull⟩ := pullback (Component I) W V hW hV Φ
    (fun n => (contDiffOn_infty.mp hdΦ) n) hΦ hinv g.D.k 2 sobolev_exp_two W' hW'_open hrel
  obtain ⟨_, _, hmul⟩ := matrixMultiplier (Component I) W hW M
    (fun n => (contDiffOn_infty.mp hM) n) g.D.k 2 sobolev_exp_two W' hW'_open hrel
  have hu_sob_T : IsChartSobolevVec T g.D.k 2 u_cont :=
    fun i => restrictChart hV hT_open (subset_closure.trans hrelT.2) (hu_sob_V i)
  have hprod : IsChartSobolevVec W' g.D.k 2 (fun y => (M y).mulVec (u_cont (Φ y))) :=
    (hmul _ (hpull u_cont hu_sob_T).1).1
  -- Pointwise equality on `W`: `viewed g p (fieldOf ... ξ) a y = (M y).mulVec (u_cont (Φ y))`.
  have heq : EqOn (viewed g p (fieldOf B RW evP evM evQ hg ξ) a)
      (fun y => (M y).mulVec (u_cont (Φ y))) W := by
    intro y hy
    have hlift_y := (hgeom y hy).1
    have hframe_y := (hgeom y hy).2
    set z : (fibCurve g p).N := (B.bundle.S.chart c).symm (Φ y)
    have hz_src : z ∈ (B.bundle.S.chart c).source :=
      (B.bundle.S.chart c).map_target (hcore_sub (hVsub (hΦ hy)))
    unfold viewed
    rw [hlift_y, ← g.D.S.P.descent (g.D.base p) z]
    change (frame g p a y) ((fieldOf B RW evP evM evQ hg ξ) (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z))) = _
    rw [fieldOf_apply B RW evP evM evQ hg hevP hevM ξ z,
      hframe_y, vecAt_eq B RW hg ξ.val c z hz_src, ContinuousLinearEquiv.symm_apply_apply]
  have hcont_prod : ContinuousOn (fun y => (M y).mulVec (u_cont (Φ y))) W := by
    have hMc : ContinuousOn (fun y i j => M y i j) W := hM.continuousOn
    have hcomp_c : ContinuousOn (fun y => u_cont (Φ y)) W :=
      (hu_cont.mono hVsub).comp hdΦ.continuousOn hΦ
    rw [continuousOn_pi]
    intro i
    change ContinuousOn (fun y => ∑ j, M y i j * u_cont (Φ y) j) W
    exact continuousOn_finset_sum _ fun j _ =>
      (continuousOn_pi.mp (continuousOn_pi.mp hMc i) j).mul (continuousOn_pi.mp hcomp_c j)
  have hW'sub : W' ⊆ W := subset_closure.trans hcl
  refine ⟨W', hz₀W' (mem_singleton z₀), hW'_open,
    (hcont_prod.mono hW'sub).congr (heq.mono hW'sub), fun i => ?_⟩
  have hae_i : (fun y => (M y).mulVec (u_cont (Φ y)) i) =ᵐ[volume.restrict W']
      (fun y => viewed g p (fieldOf B RW evP evM evQ hg ξ) a y i) :=
    (ae_restrict_iff' hW'_open.measurableSet).mpr
      (ae_of_all _ fun y hy => congrFun (heq (hW'sub hy)).symm i)
  exact (aeInvariant W' hW'_open g.D.k 2 sobolev_exp_two _ _ hae_i (hprod i)).1

lemma viewed_continuousOn_buffer (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub)) (a : Patch g) :
    ContinuousOn (viewed g p (fieldOf B RW evP evM evQ hg ξ) a) (buffer g p a) := by
  intro z hz
  obtain ⟨W', hzW', hW'_open, hcont, _⟩ := viewed_local_sobolev B RW evP evM evQ hg hp hevP hevM ξ a hz
  exact (hcont.continuousAt (hW'_open.mem_nhds hzW')).continuousWithinAt

/-- Finite cover gives global `IsChartSobolevVec U` on any open `U` with compact closure in `buffer`. -/
lemma viewed_sobolev_of_compact (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub))
    (a : Patch g) {U : Set PlaneCoord} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUsub : closure U ⊆ buffer g p a) :
    IsChartSobolevVec U g.D.k 2 (viewed g p (fieldOf B RW evP evM evQ hg ξ) a) := by
  classical
  have hloc : ∀ z : ↥(closure U), ∃ W' : Set PlaneCoord, z.val ∈ W' ∧ IsOpen W' ∧
      IsChartSobolevVec W' g.D.k 2 (viewed g p (fieldOf B RW evP evM evQ hg ξ) a) := fun z => by
    obtain ⟨W', hz, ho, _, hs⟩ := viewed_local_sobolev B RW evP evM evQ hg hp hevP hevM ξ a (hUsub z.2)
    exact ⟨W', hz, ho, hs⟩
  choose W' hmem hopen hsob using hloc
  have hcov : closure U ⊆ ⋃ z : ↥(closure U), W' z :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover W' hopen hcov
  have hUcov : U ⊆ ⋃ z : t, W' z.val := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (ht (subset_closure hx))
    obtain ⟨hyt, hy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y, hyt⟩, hy⟩
  intro i
  exact (finiteCover t U hU (fun z => W' z.val) (fun z => hopen z.val) hUcov
    g.D.k 2 sobolev_exp_two (fun _ y => viewed g p (fieldOf B RW evP evM evQ hg ξ) a y i)
    (fun z => hsob z.val i) _ (fun _ => EventuallyEq.rfl)).1

/-- Every core disk `i : Fin g.c.m` has finite `InnerSq` energy. -/
lemma core_innerSq (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub)) (i : Fin g.c.m) :
    ∃ r : ℝ, InnerSq g.D.k (g.coreField p (fieldOf B RW evP evM evQ hg ξ) i) 0 r := by
  have hsub : closure (disk 1) ⊆ buffer g p (.inl i) := by
    calc closure (disk 1) ⊆ Metric.closedBall (0 : PlaneCoord) 1 := Metric.closure_ball_subset_closedBall
      _ ⊆ disk 2 := Metric.closedBall_subset_ball (by norm_num)
  have hcomp : IsCompact (closure (disk 1)) :=
    (isCompact_closedBall (0 : PlaneCoord) 1).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hcont : ContinuousOn (g.coreField p (fieldOf B RW evP evM evQ hg ξ) i) (disk 1) :=
    (viewed_continuousOn_buffer B RW evP evM evQ hg hp hevP hevM ξ (.inl i)).mono
      (subset_closure.trans hsub)
  have hsob : IsChartSobolevVec (disk 1) g.D.k 2 (g.coreField p (fieldOf B RW evP evM evQ hg ξ) i) :=
    viewed_sobolev_of_compact B RW evP evM evQ hg hp hevP hevM ξ (.inl i)
      Metric.isOpen_ball hcomp hsub
  obtain ⟨J, hJ, hL2⟩ := (ordered_iff Metric.isOpen_ball).mpr hsob
  have hwf : weightedFinite (volume.restrict (disk 1)) g.D.k 0 (fun _ => 0)
      (pieceJets 0 (g.coreField p (fieldOf B RW evP evM evQ hg ξ) i) J) := by
    have hae0 : g.coreField p (fieldOf B RW evP evM evQ hg ξ) i =ᵐ[volume.restrict (disk 1)] J [] :=
      hJ [] (Nat.zero_le _)
    have hae : (fun y => (∑ j ∈ Finset.range (g.D.k + 1),
          (pieceJets 0 (g.coreField p (fieldOf B RW evP evM evQ hg ξ) i) J y j) ^ 2) *
          Real.exp (2 * 0 * 0)) =ᵐ[volume.restrict (disk 1)]
        fun y => ∑ w : Word g.D.k, frameNormSq (J w.1 y) := by
      filter_upwards [hae0] with y hy
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
      have := sum_pieceJets_eq_jE g.D.k (0 : I.R)
        (g.coreField p (fieldOf B RW evP evM evQ hg ξ) i) J J y
        (by simpa using hy.symm) (fun _ _ _ => rfl)
      simpa [jE] using this
    refine (integrable_congr hae).mpr ?_
    refine integrable_finset_sum _ fun w _ => ?_
    unfold frameNormSq
    refine integrable_finset_sum _ fun m _ => ?_
    exact (hL2 w.1 w.2 m).integrable_sq
  exact ⟨0 + weightedIntegral (volume.restrict (disk 1)) g.D.k 0 (fun _ => 0)
    (pieceJets 0 (g.coreField p (fieldOf B RW evP evM evQ hg ξ) i) J),
    rfl, hcont, J, hJ, hwf, rfl⟩

/-- Periodicity of `g.neckField p w j b` in `y 0` on any `CylinderRegion` inside `wide (p.1 j)`. -/
lemma neckField_isPeriodicIn (hg : g.Good) (hp : p ∈ g.D.Ω) (w : g.Field p)
    (j : Fin g.D.N) (b : Bool) (r : CylinderRegion) (hr : r.strip ⊆ wide (p.1 j)) :
    IsPeriodicIn r (g.neckField p w j b) := by
  filter_upwards [ae_restrict_mem r.isOpen_strip.measurableSet] with y hy
  exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.neckField_periodic
    hg hp w j b (hr hy)

/-- Helper: `viewed_sobolev_of_compact` on `openBox T` inside `buffer`. -/
lemma viewed_sobolev_box (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub))
    (j : Fin g.D.N) (b : Bool) {T : ℝ}
    (hK_sub : closedBox T ⊆ buffer g p (.inr (j, b))) :
    IsChartSobolevVec (openBox T) g.D.k 2 (g.neckField p (fieldOf B RW evP evM evQ hg ξ) j b) :=
  viewed_sobolev_of_compact B RW evP evM evQ hg hp hevP hevM ξ (.inr (j, b))
    (isOpen_openBox T)
    ((isCompact_closedBox T).of_isClosed_subset isClosed_closure (closure_openBox_subset T))
    ((closure_openBox_subset T).trans hK_sub)

/-- Every finite neck (`p.1 j ≠ 0`) satisfies `OpenPiece true g.D.k g.D.δ (.bubbleNeck L)`. -/
lemma finiteNeck_openPiece (hg : g.Good) (hp : p ∈ g.D.Ω)
    (hevP : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap)
    (hevM : ∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap)
    (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub))
    (j : Fin g.D.N) (hne : p.1 j ≠ 0) :
    ∃ c r, OpenPiece true g.D.k g.D.δ (.bubbleNeck (length (p.1 j)))
      (g.neckField p (fieldOf B RW evP evM evQ hg ξ) j true) c r := by
  set L := length (p.1 j) with hL_def
  set kind := PieceKind.bubbleNeck L
  set f := g.neckField p (fieldOf B RW evP evM evQ hg ξ) j true
  have hL_pos : 0 < L := lt_trans (by norm_num) (((hg.2.2.1.2 p hp).2.2 j).1 hne)
  have hstrip_sub : kind.region.strip ⊆ buffer g p (.inr (j, true)) := fun y hy =>
    ⟨hy.1.le, Or.inr hy.2.le⟩
  have hcont : ContinuousOn f kind.region.strip :=
    (viewed_continuousOn_buffer B RW evP evM evQ hg hp hevP hevM ξ (.inr (j, true))).mono hstrip_sub
  have hper : IsPeriodicIn kind.region f :=
    neckField_isPeriodicIn hg hp _ j true kind.region (hstrip_sub.trans fun _ h => Fibres.Cover.valid_mem_wide h)
  -- Constant mode `c = ∫ t in Ioc 0 1, f !₂[t, 3 * L]`.
  have hmid_cont : ContinuousOn (fun t : ℝ => f !₂[t, 3 * L]) (Icc 0 1) := by
    have hmap : Continuous (fun t : ℝ => (!₂[t, 3 * L] : PlaneCoord)) := by
      have hpi : Continuous (fun t : ℝ => (![t, 3 * L] : Fin 2 → ℝ)) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact continuous_id
        · exact continuous_const
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
    refine hcont.comp hmap.continuousOn fun t _ => ?_
    show (0 : ℝ) < (!₂[t, 3 * L] : PlaneCoord) 1 ∧ (!₂[t, 3 * L] : PlaneCoord) 1 < 6 * L
    simp; constructor <;> linarith
  have hint_mid : IntegrableOn (fun t : ℝ => f !₂[t, 3 * L]) (Ioc 0 1) :=
    (hmid_cont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  let c : I.R := ∫ t in Ioc (0 : ℝ) 1, f !₂[t, 3 * L]
  have hconst : kind.IsConstant f c := ⟨hL_pos, hint_mid, rfl⟩
  -- Global `HasCovJet` on `kind.region.strip` via `glueOrdered`.
  have hloc_strip : IsChartSobolevLocVec kind.region.strip g.D.k 2 f := by
    apply localFromCover
    intro z hz
    obtain ⟨W', hzW', hW'_open, _, hsob⟩ :=
      viewed_local_sobolev B RW evP evM evQ hg hp hevP hevM ξ (.inr (j, true)) (hstrip_sub hz)
    exact ⟨W', hzW', hW'_open, hsob⟩
  obtain ⟨G, hG⟩ := glueOrdered kind.region.isOpen_strip hloc_strip
  let H : List (Fin 2) → PlaneCoord → I.R := fun w y i => G w y i + constJ (-c) w y i
  have hH : HasCovJet kind.region.strip 0 g.D.k (fun y => f y - c) H := by
    have h := hasCovJet_add kind.region.isOpen_strip hG (hasCovJet_const kind.region.isOpen_strip (-c) g.D.k)
    have heq : (fun (y : PlaneCoord) (i : Component I) => f y i + (-c) i) = fun y => f y - c := by
      funext y i; simp [sub_eq_add_neg]
    rwa [heq] at h
  have hsob_box := viewed_sobolev_box B RW evP evM evQ hg hp hevP hevM ξ j true
    (T := 6 * L) (fun y hy => ⟨hy.2.2.1, Or.inr hy.2.2.2⟩)
  have hint_jE : IntegrableOn (fun y => jE g.D.k H y) kind.region.period volume :=
    integrableOn_bounded_strip (T := 6 * L) (reg := kind.region)
      (fun y hy => ⟨hy.2.2.1, hy.2.2.2⟩) hsob_box hH
  -- Weight `exp (2 * δ * distance y)` is bounded on `kind.region.period` by `exp (6 * δ * L)`.
  have hδ_pos : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hperiod_meas : MeasurableSet kind.region.period := by
    have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (isClosed_le continuous_const h0).measurableSet.inter
      ((isOpen_lt h0 continuous_const).measurableSet.inter
        ((isClosed_le continuous_const h1).measurableSet.inter
          (isClosed_le h1 continuous_const).measurableSet))
  have hint_weighted : IntegrableOn
      (fun y => jE g.D.k H y * Real.exp (2 * g.D.δ * kind.region.distance y))
      kind.region.period volume := by
    have hmeas_w : AEStronglyMeasurable
        (fun y => jE g.D.k H y * Real.exp (2 * g.D.δ * kind.region.distance y))
        (volume.restrict kind.region.period) := by
      have hdist_c : Continuous kind.region.distance := by
        show Continuous fun y : PlaneCoord => min (y 1 - 0) (6 * L - y 1)
        have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
        exact (h1.sub continuous_const).min (continuous_const.sub h1)
      exact hint_jE.1.mul (Real.continuous_exp.comp (continuous_const.mul hdist_c)).aestronglyMeasurable
    refine (hint_jE.mul_const (Real.exp (6 * g.D.δ * L))).mono' hmeas_w ?_
    filter_upwards [ae_restrict_mem hperiod_meas] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (jE_nonneg _ _ _) (Real.exp_pos _).le)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (jE_nonneg _ _ _)
    have hd : kind.region.distance y ≤ 3 * L := by
      show min (y 1 - 0) (6 * L - y 1) ≤ 3 * L
      have hle1 : min (y 1 - 0) (6 * L - y 1) ≤ y 1 - 0 := min_le_left _ _
      have hle2 : min (y 1 - 0) (6 * L - y 1) ≤ 6 * L - y 1 := min_le_right _ _
      linarith
    nlinarith
  exact ⟨c, _, hcont, hper, hconst, piece_intro hH hint_weighted⟩

end LocalRegularity

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source
