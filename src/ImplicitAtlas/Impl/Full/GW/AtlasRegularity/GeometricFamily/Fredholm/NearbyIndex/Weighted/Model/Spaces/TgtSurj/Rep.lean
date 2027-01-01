import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj.WeakBridge
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CylShift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.PullbackMeasure.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

/-!
# Continuous Representatives for `tgtSections` on the Weighted Model

Given `t ∈ tgtSections A.dummyData g.D.k g.D.δ (1 / 2)`, constructs continuous representatives
`coreRep a` on each `D.puncturedCore a`, proves a.e. agreement with `t`, and proves pointwise
transition compatibility on punctured core overlaps. Also exports `eqAt_of_smooth_inverse` for
pointwise collar compatibility.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal BigOperators
open MeasureTheory Set Metric Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj

set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

/-! ### 1. Openness of punctured cores and overlaps -/

lemma isClosed_excisedSurf {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    IsClosed (X := g.D.Riem p) (modelWeightedAtlasData hg hp).dummyData.excisedSurf := by
  let A := modelWeightedAtlasData hg hp
  change IsClosed (X := g.D.Riem p)
    (⋃ e : NodeEnd g p, (A.S.chart (A.endGeom e).chartIdx).symm '' (A.endGeom e).excised)
  refine isClosed_iUnion_of_finite fun e => ?_
  have hcont : ContinuousOn (A.S.chart (A.endGeom e).chartIdx).symm
      (A.S.chart (A.endGeom e).chartIdx).target :=
    (A.contMDiffOn_symm (A.endGeom e).chartIdx).continuousOn
  have hcpt : IsCompact ((A.S.chart (A.endGeom e).chartIdx).symm '' (A.endGeom e).excised) :=
    (A.endGeom e).isCompact_excised.image_of_continuousOn (hcont.mono (A.endGeom e).excised_sub)
  exact hcpt.isClosed

lemma isOpen_puncturedCore {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : (modelWeightedAtlasData hg hp).A) :
    IsOpen ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a) := by
  let A := modelWeightedAtlasData hg hp
  have hcore_open : IsOpen (A.S.core a) := modelCore_isOpen g p a
  have hcore_sub : A.S.core a ⊆ (A.S.chart a).target :=
    subset_closure.trans (modelCore_relCompact hg hp a).2
  have hcont : ContinuousOn (A.S.chart a).symm (A.S.core a) :=
    (A.contMDiffOn_symm a).continuousOn.mono hcore_sub
  exact hcont.isOpen_inter_preimage hcore_open (isClosed_excisedSurf hg hp).isOpen_compl

lemma isOpen_puncturedOverlap {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a b : (modelWeightedAtlasData hg hp).A) :
    IsOpen ((modelWeightedAtlasData hg hp).dummyData.puncturedOverlap a b) := by
  let A := modelWeightedAtlasData hg hp
  have hov_open : IsOpen (A.S.overlap a b) := A.openOverlaps a b
  have hov_sub : A.S.overlap a b ⊆ (A.S.chart a).target := fun _ hy => hy.1
  have hcont : ContinuousOn (A.S.chart a).symm (A.S.overlap a b) :=
    (A.contMDiffOn_symm a).continuousOn.mono hov_sub
  exact hcont.isOpen_inter_preimage hov_open (isClosed_excisedSurf hg hp).isOpen_compl

/-! ### 2. Pullback of a.e. equality along smooth chart diffeomorphisms -/

lemma ae_comp_of_smooth_inverse {U V W : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hW : IsOpen W) (hWU : IsChartRelCompact W U) {Φ : PlaneCoord → PlaneCoord}
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ U) (hinv : HasSmoothChartInverse U Φ)
    (hm : MapsTo Φ (closure W) V) {α : Type*} {f g : PlaneCoord → α}
    (hfg : f =ᵐ[volume.restrict V] g) :
    (fun y => f (Φ y)) =ᵐ[volume.restrict W] (fun y => g (Φ y)) := by
  obtain ⟨M, _, hle⟩ := map_restrict_le U hU Φ hΦ hinv W hW hWU V hV hm
  have haem : AEMeasurable Φ (volume.restrict W) :=
    ((hΦ 0).continuousOn.mono (subset_closure.trans hWU.2)).aemeasurable hW.measurableSet
  obtain ⟨s, hsub, hs_meas, hs_zero⟩ := exists_measurable_superset_of_null hfg
  have hpre_zero : (volume.restrict W) (Φ ⁻¹' s) = 0 := by
    have h1 := hle s
    rw [Measure.map_apply_of_aemeasurable haem hs_meas, Measure.smul_apply, hs_zero,
      smul_zero, nonpos_iff_eq_zero] at h1
    exact h1
  refine measure_mono_null (fun y (hy : f (Φ y) ≠ g (Φ y)) => ?_) hpre_zero
  exact hsub hy

lemma eqAt_of_smooth_inverse {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    {Φ : PlaneCoord → PlaneCoord} (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ U)
    (hinv : HasSmoothChartInverse U Φ) (hmaps : MapsTo Φ U V)
    {f F G : PlaneCoord → ℝ}
    (hF : ContinuousOn F V) (hG : ContinuousOn G U)
    (hfF : f =ᵐ[volume.restrict V] F) (hfG : (fun y => f (Φ y)) =ᵐ[volume.restrict U] G)
    {y : PlaneCoord} (hy : y ∈ U) :
    F (Φ y) = G y := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy
  let W := Metric.ball y (r / 2)
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hW_rc : IsChartRelCompact W U := by
    have hcl : closure W ⊆ Metric.closedBall y (r / 2) :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_ball
    refine ⟨(isCompact_closedBall y (r / 2)).of_isClosed_subset isClosed_closure hcl, ?_⟩
    exact hcl.trans ((Metric.closedBall_subset_ball (by linarith)).trans hball)
  have hm : MapsTo Φ (closure W) V := fun z hz => hmaps (hW_rc.2 hz)
  have h1 : (fun z => f (Φ z)) =ᵐ[volume.restrict W] (fun z => F (Φ z)) :=
    ae_comp_of_smooth_inverse hU hV hW_open hW_rc hΦ hinv hm hfF
  have hW_sub : W ⊆ U := subset_closure.trans hW_rc.2
  have h2 : (fun z => f (Φ z)) =ᵐ[volume.restrict W] G :=
    ae_restrict_of_ae_restrict_of_subset hW_sub hfG
  have h3 : (fun z => F (Φ z)) =ᵐ[volume.restrict W] G := h1.symm.trans h2
  have hcont1 : ContinuousOn (fun z => F (Φ z)) W :=
    hF.comp ((hΦ 0).continuousOn.mono hW_sub) (fun z hz => hmaps (hW_sub hz))
  by_contra hne
  have hdiff_cont : ContinuousAt (fun z => F (Φ z) - G z) y :=
    (hcont1.sub (hG.mono hW_sub)).continuousAt (hW_open.mem_nhds (Metric.mem_ball_self (by linarith)))
  have hpos : 0 < |F (Φ y) - G y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmem_nhds : {z | F (Φ z) ≠ G z} ∈ 𝓝 y := by
    have hlt : ∀ᶠ z in 𝓝 y, |(F (Φ z) - G z) - (F (Φ y) - G y)| < |F (Φ y) - G y| :=
      (Metric.tendsto_nhds.mp hdiff_cont.tendsto) |F (Φ y) - G y| hpos
    filter_upwards [hlt] with z hz
    intro heq
    rw [heq, sub_self, zero_sub, abs_neg] at hz
    exact lt_irrefl _ hz
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmem_nhds
    (hW_open.mem_nhds (Metric.mem_ball_self (by linarith))))
  have hball_pos : 0 < volume (Metric.ball y δ) := Metric.measure_ball_pos volume y hδ
  have hball_zero : volume (Metric.ball y δ) = 0 := by
    have hsubW : Metric.ball y δ ⊆ W := fun z hz => (hδ_sub hz).2
    have h1 : (volume.restrict W) (Metric.ball y δ) = 0 :=
      measure_mono_null (fun z hz => (hδ_sub hz).1) h3
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_eq_left.mpr hsubW] at h1
    exact h1
  exact hball_pos.ne' hball_zero

/-! ### 3. Continuous representatives on punctured cores -/

lemma chartSobolevPointwise_zero {k : ℕ} (hk : 6 ≤ k) :
    ChartSobolevPointwiseCondition (k - 1) 0 2 := by
  unfold ChartSobolevPointwiseCondition
  have h5 : (5 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ k - 1 by omega)
  simp only [Nat.cast_zero, sub_zero, ENNReal.toReal_ofNat]
  linarith

lemma isSobolevExponent_two : IsSobolevExponent (2 : ℝ≥0∞) :=
  ⟨by norm_num, ENNReal.ofNat_ne_top.lt_top⟩

lemma exists_coreRep {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2)) :
    let A := modelWeightedAtlasData hg hp
    let D := A.dummyData
    ∃ coreRep : A.A → PlaneCoord → I.R,
      (∀ a, ContinuousOn (coreRep a) (D.puncturedCore a)) ∧
      (∀ a, t.1 a =ᵐ[volume.restrict (D.puncturedCore a)] coreRep a) := by
  intro A D
  have hk : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  have hcond := chartSobolevPointwise_zero hk
  have hex : ∀ (a : A.A) (m : G.UnitFrame (I := I)),
      ∃ F : PlaneCoord → ℝ, ContinuousOn F (D.puncturedCore a) ∧
        (fun y => t.1 a y m) =ᵐ[volume.restrict (D.puncturedCore a)] F := by
    intro a m
    obtain ⟨F, hF, hae⟩ := representativeEmbedding (D.puncturedCore a)
      (isOpen_puncturedCore hg hp a) (g.D.k - 1) 0 2 isSobolevExponent_two hcond
      (fun y => t.1 a y m) (ht.1.2 a m)
    exact ⟨F, hF.continuousOn, hae⟩
  choose F hF_cont hF_ae using hex
  refine ⟨fun a y m => F a m y, fun a => continuousOn_pi.mpr (hF_cont a), fun a => ?_⟩
  filter_upwards [ae_all_iff.mpr (hF_ae a)] with y hy
  funext m; exact hy m

lemma coreRep_overlap_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {t : TgtTuple (modelWeightedAtlasData hg hp).dummyData}
    (ht : t ∈ tgtSections (modelWeightedAtlasData hg hp).dummyData g.D.k g.D.δ (1 / 2))
    {coreRep : (modelWeightedAtlasData hg hp).A → PlaneCoord → I.R}
    (hcont : ∀ a, ContinuousOn (coreRep a) ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a))
    (hae : ∀ a, t.1 a =ᵐ[volume.restrict ((modelWeightedAtlasData hg hp).dummyData.puncturedCore a)] coreRep a)
    (a b : (modelWeightedAtlasData hg hp).A) {y : PlaneCoord}
    (hya : y ∈ (modelWeightedAtlasData hg hp).dummyData.puncturedCore a)
    (hyb_src : ((modelWeightedAtlasData hg hp).S.chart a).symm y ∈ ((modelWeightedAtlasData hg hp).S.chart b).source)
    (hyb_core : (modelWeightedAtlasData hg hp).S.chart b (((modelWeightedAtlasData hg hp).S.chart a).symm y) ∈
      (modelWeightedAtlasData hg hp).dummyData.puncturedCore b) :
    coreRep b ((modelWeightedAtlasData hg hp).S.chart b (((modelWeightedAtlasData hg hp).S.chart a).symm y)) =
      ((modelWeightedAtlasData hg hp).tgt.trans a b (((modelWeightedAtlasData hg hp).S.chart a).symm y)).mulVec
        (coreRep a y) := by
  let A := modelWeightedAtlasData hg hp
  let D := A.dummyData
  let Φ : PlaneCoord → PlaneCoord := fun z => A.S.chart b ((A.S.chart a).symm z)
  let Ψ : PlaneCoord → PlaneCoord := fun z => A.S.chart a ((A.S.chart b).symm z)
  let U : Set PlaneCoord := D.puncturedCore a ∩ D.puncturedOverlap a b ∩ Φ ⁻¹' (D.puncturedCore b)
  let V' : Set PlaneCoord := D.puncturedCore b ∩ D.puncturedOverlap b a ∩ Ψ ⁻¹' (D.puncturedCore a)
  have hΦ_cd : ∀ m : ℕ, ContDiffOn ℝ m Φ (A.S.overlap a b) := fun m => A.smoothAtlas m a b
  have hΨ_cd : ∀ m : ℕ, ContDiffOn ℝ m Ψ (A.S.overlap b a) := fun m => A.smoothAtlas m b a
  have hU_open : IsOpen U := by
    have h1 : IsOpen (D.puncturedCore a ∩ D.puncturedOverlap a b) :=
      (isOpen_puncturedCore hg hp a).inter (isOpen_puncturedOverlap hg hp a b)
    exact ((hΦ_cd 0).continuousOn.mono fun _ hz => hz.2.1).isOpen_inter_preimage h1
      (isOpen_puncturedCore hg hp b)
  have hV'_open : IsOpen V' := by
    have h1 : IsOpen (D.puncturedCore b ∩ D.puncturedOverlap b a) :=
      (isOpen_puncturedCore hg hp b).inter (isOpen_puncturedOverlap hg hp b a)
    exact ((hΨ_cd 0).continuousOn.mono fun _ hz => hz.2.1).isOpen_inter_preimage h1
      (isOpen_puncturedCore hg hp a)
  have hleft : ∀ z ∈ A.S.overlap a b, Ψ (Φ z) = z := fun z hz => by
    have hb : (A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm z)) = (A.S.chart a).symm z :=
      (A.S.chart b).left_inv hz.2
    have ha : (A.S.chart a) ((A.S.chart a).symm z) = z := (A.S.chart a).right_inv hz.1
    change (A.S.chart a) ((A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm z))) = z
    rw [hb, ha]
  have hright : ∀ w ∈ A.S.overlap b a, Φ (Ψ w) = w := fun w hw => by
    have ha : (A.S.chart a).symm ((A.S.chart a) ((A.S.chart b).symm w)) = (A.S.chart b).symm w :=
      (A.S.chart a).left_inv hw.2
    have hb : (A.S.chart b) ((A.S.chart b).symm w) = w := (A.S.chart b).right_inv hw.1
    change (A.S.chart b) ((A.S.chart a).symm ((A.S.chart a) ((A.S.chart b).symm w))) = w
    rw [ha, hb]
  have himg : Φ '' U = V' := by
    ext w
    constructor
    · rintro ⟨z, ⟨⟨hza, hzov⟩, hzb⟩, rfl⟩
      have hbl : (A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm z)) = (A.S.chart a).symm z :=
        (A.S.chart b).left_inv hzov.1.2
      have hΦz_ov : Φ z ∈ A.S.overlap b a :=
        ⟨(A.S.chart b).map_source hzov.1.2, by
          change (A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm z)) ∈ (A.S.chart a).source
          rw [hbl]; exact (A.S.chart a).map_target hzov.1.1⟩
      have hΦz_exc : (A.S.chart b).symm (Φ z) ∉ D.excisedSurf := by
        change (A.S.chart b).symm ((A.S.chart b) ((A.S.chart a).symm z)) ∉ D.excisedSurf
        rw [hbl]; exact hzov.2
      exact ⟨⟨hzb, hΦz_ov, hΦz_exc⟩, by simpa [hleft z hzov.1] using hza⟩
    · rintro ⟨⟨hwb, hwov⟩, hwa⟩
      have hal : (A.S.chart a).symm ((A.S.chart a) ((A.S.chart b).symm w)) = (A.S.chart b).symm w :=
        (A.S.chart a).left_inv hwov.1.2
      have hΨw_ov : Ψ w ∈ A.S.overlap a b :=
        ⟨(A.S.chart a).map_source hwov.1.2, by
          change (A.S.chart a).symm ((A.S.chart a) ((A.S.chart b).symm w)) ∈ (A.S.chart b).source
          rw [hal]; exact (A.S.chart b).map_target hwov.1.1⟩
      have hΨw_exc : (A.S.chart a).symm (Ψ w) ∉ D.excisedSurf := by
        change (A.S.chart a).symm ((A.S.chart a) ((A.S.chart b).symm w)) ∉ D.excisedSurf
        rw [hal]; exact hwov.2
      exact ⟨Ψ w, ⟨⟨hwa, hΨw_ov, hΨw_exc⟩, by simpa [hright w hwov.1] using hwb⟩,
        hright w hwov.1⟩
  have hinv : HasSmoothChartInverse U Φ := by
    refine ⟨by rw [himg]; exact hV'_open, Ψ, fun r => ?_, fun z hz => hleft z hz.1.2.1⟩
    rw [himg]
    exact (hΨ_cd r).mono fun _ hw => hw.1.2.1
  have hy_ov : y ∈ D.puncturedOverlap a b :=
    ⟨⟨(subset_closure.trans (modelCore_relCompact hg hp a).2) hya.1, hyb_src⟩, hya.2⟩
  have hyU : y ∈ U := ⟨⟨hya, hy_ov⟩, hyb_core⟩
  let G : PlaneCoord → I.R := fun z => (A.tgt.trans a b ((A.S.chart a).symm z)).mulVec (coreRep a z)
  have hG_cont : ContinuousOn G U := by
    have hM : ContinuousOn (fun z => A.tgt.trans a b ((A.S.chart a).symm z)) U :=
      ((A.smoothTgt 0 a b).continuousOn).mono fun _ hz => hz.1.2.1
    refine continuousOn_pi.mpr fun i => ?_
    simp only [G, Matrix.mulVec, dotProduct]
    exact continuousOn_finset_sum _ fun j _ =>
      ((continuousOn_pi.mp (continuousOn_pi.mp hM i) j)).mul
        ((continuousOn_pi.mp (hcont a) j).mono fun _ hz => hz.1.1)
  have hcompat : (fun z => t.1 b (Φ z)) =ᵐ[volume.restrict U] G := by
    have h1 : (fun z => t.1 b (Φ z)) =ᵐ[volume.restrict U]
        (fun z => (A.tgt.trans a b ((A.S.chart a).symm z)).mulVec (t.1 a z)) :=
      ae_restrict_of_ae_restrict_of_subset (s := U) (fun _ hz => hz.1.2) (ht.1.1 a b)
    have h2 : t.1 a =ᵐ[volume.restrict U] coreRep a :=
      ae_restrict_of_ae_restrict_of_subset (s := U) (fun _ hz => hz.1.1) (hae a)
    filter_upwards [h1, h2] with z hz1 hz2
    simpa [Φ, G, hz2] using hz1
  funext m
  exact eqAt_of_smooth_inverse hU_open (isOpen_puncturedCore hg hp b)
    (fun r => (hΦ_cd r).mono fun _ hz => hz.1.2.1) hinv (fun _ hz => hz.2)
    (continuousOn_pi.mp (hcont b) m) (continuousOn_pi.mp hG_cont m)
    ((hae b).mono fun z hz => congrFun hz m)
    (hcompat.mono fun z hz => congrFun hz m) hyU

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtSurj
